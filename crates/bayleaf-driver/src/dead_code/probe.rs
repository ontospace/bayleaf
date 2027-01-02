//! Divides a Boogie implementation into Dafny's basic blocks and adds one probe to each block.
//!
//! A probe is a nondeterministic branch that ends in `assert false`. The solver refutes it if and
//! only if no execution reaches the end of the block.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use bayleaf_boogie::ast::{AssertMeta, CALL_PRECONDITION, InlineSite};
use bayleaf_boogie::{BoogieCmd, BoogieExpr, BoogieProc};
use bayleaf_core::Span;

/// A basic block that has at least one captured state.
pub(super) struct Block {
    pub(super) states: Vec<String>,
    /// The place in Dafny's program among the blocks with the same first state.
    pub(super) order: usize,
    /// The id of the assertion that probes the block. `None` if the block follows
    /// `assume false`, so that the solver has nothing to do.
    pub(super) probe: Option<usize>,
    /// The nearest block that each execution passes before this one.
    pub(super) dominator: Option<usize>,
    /// Boogie adds a command after the probe, so that Dafny removes that one and not the probe.
    pub(super) keeps_probe: bool,
    /// Is this the end of a loop body, where Boogie adds `assume false` in the first query?
    pub(super) is_loop_end: bool,
}

pub(super) struct ProbedProc {
    pub(super) proc: BoogieProc,
    pub(super) blocks: Vec<Block>,
}

/// The bodies to inline, by procedure name, each with its recursion limit.
pub(super) type InlineBodies<'a> = HashMap<&'a str, (&'a BoogieProc, usize)>;

pub(super) fn add_probes(proc: &BoogieProc, bodies: &InlineBodies<'_>) -> ProbedProc {
    let mut prober = Prober {
        bodies,
        blocks: Vec::new(),
        locals: proc.locals.clone(),
        active: Vec::new(),
        scopes: Vec::new(),
        next_inline: 0,
        next_version: 0,
        exits: Vec::new(),
        has_postcondition: false,
    };
    let entry = prober.new_block(None);
    let mut body = Vec::new();
    let end = prober.seq(&proc.body, Some(entry), &mut body);
    prober.finish(end, &mut body);
    prober.exits.extend(end);
    // Boogie adds the postconditions to the last block, or to a new block if there is more than one.
    if prober.has_postcondition
        && let [exit] = prober.exits[..]
    {
        prober.blocks[exit].keeps_probe = true;
    }
    let blocks = prober.into_blocks();
    let mut proc = proc.clone();
    proc.body = body;
    proc.locals = blocks.1;
    ProbedProc {
        proc,
        blocks: blocks.0,
    }
}

struct Draft {
    states: Vec<String>,
    order: usize,
    probe: Option<usize>,
    dominator: Option<usize>,
    /// Whether the block has passed `assume false`.
    is_cut: bool,
    keeps_probe: bool,
    is_loop_end: bool,
    /// The blocks that this one joins, while it has no command.
    joined: Vec<usize>,
    /// The number of the last assignment to each variable that tells if a result has a value.
    versions: BTreeMap<String, usize>,
}

struct Scope {
    label: Option<String>,
    is_loop: bool,
    /// The blocks that jump to the end of the scope.
    breaks: Vec<usize>,
    /// The blocks that jump to the continue target of the loop.
    continues: Vec<usize>,
}

struct Prober<'a> {
    bodies: &'a InlineBodies<'a>,
    blocks: Vec<Draft>,
    locals: Vec<(String, bayleaf_boogie::BoogieSort)>,
    /// The names of the procedures whose bodies are being inlined.
    active: Vec<String>,
    scopes: Vec<Scope>,
    next_inline: usize,
    next_version: usize,
    /// The blocks where the procedure returns.
    exits: Vec<usize>,
    has_postcondition: bool,
}

impl Prober<'_> {
    fn new_block(&mut self, dominator: Option<usize>) -> usize {
        self.blocks.push(Draft {
            states: Vec::new(),
            order: 0,
            probe: None,
            dominator,
            is_cut: dominator.is_some_and(|d| self.blocks[d].is_cut),
            keeps_probe: false,
            is_loop_end: false,
            joined: Vec::new(),
            versions: dominator.map_or_else(BTreeMap::new, |d| self.blocks[d].versions.clone()),
        });
        self.blocks.len() - 1
    }

    /// End `block`: probe it after its last command.
    fn finish(&mut self, block: Option<usize>, out: &mut Vec<BoogieCmd>) {
        let Some(id) = block else { return };
        let block = &mut self.blocks[id];
        if block.is_cut || block.states.is_empty() || block.probe.is_some() {
            return;
        }
        block.probe = Some(id);
        let meta = AssertMeta {
            id,
            span: Span::dummy(),
            related: None,
            related_message: None,
            error_message: None,
            nested: Vec::new(),
            message: String::new(),
            kind: "reachability",
            is_split_here: false,
            is_path_split: false,
            is_focus: false,
            is_forced: false,
            track_id: None,
        };
        out.push(BoogieCmd::If {
            cond: None,
            then_cmds: vec![
                BoogieCmd::Assert(meta, BoogieExpr::BoolLit(false)),
                BoogieCmd::Assume(BoogieExpr::BoolLit(false)),
            ],
            else_cmds: Vec::new(),
        });
    }

    fn common_dominator(&self, a: usize, b: usize) -> Option<usize> {
        let chain = |from| std::iter::successors(Some(from), |&i: &usize| self.blocks[i].dominator);
        let of_a: HashSet<usize> = chain(a).collect();
        chain(b).find(|i| of_a.contains(i))
    }

    /// The block where the executions of `from` meet. One live predecessor continues in its own
    /// block, because Boogie merges a block with its only successor.
    fn join(&mut self, from: &[usize]) -> Option<usize> {
        let (&first, rest) = from.split_first()?;
        if rest.is_empty() && self.blocks[first].probe.is_none() {
            return Some(first);
        }
        let dominator = rest
            .iter()
            .try_fold(first, |acc, &b| self.common_dominator(acc, b));
        let join = self.new_block(dominator);
        self.merge_versions(join, from);
        Some(join)
    }

    /// If the blocks before a join assigned a variable differently, Boogie gives it one name after
    /// the join, with a new command at the end of each block. This happens only for a variable that
    /// the program still uses. At the end of a member, these are the variables for its results.
    fn merge_versions(&mut self, join: usize, from: &[usize]) {
        let mut joined = Vec::new();
        for &block in from {
            // Boogie first removes the empty blocks.
            match self.blocks[block].joined.as_slice() {
                [] => joined.push(block),
                before => joined.extend_from_slice(before),
            }
        }
        let names: BTreeSet<String> = (joined.iter())
            .flat_map(|&b| self.blocks[b].versions.keys().cloned())
            .collect();
        for name in names {
            let mut versions = joined.iter().map(|&b| self.blocks[b].versions.get(&name));
            let first = versions.next().flatten();
            if versions.all(|version| version == first) {
                continue;
            }
            for &block in &joined {
                self.blocks[block].keeps_probe = true;
            }
            self.set_version(join, &name);
        }
        self.blocks[join].joined = joined;
    }

    fn set_version(&mut self, block: usize, name: &str) {
        if name.starts_with(RESULT_TRACKER) {
            self.next_version += 1;
            let version = self.next_version;
            (self.blocks[block].versions).insert(name.to_owned(), version);
        }
    }

    fn seq(
        &mut self,
        cmds: &[BoogieCmd],
        mut cur: Option<usize>,
        out: &mut Vec<BoogieCmd>,
    ) -> Option<usize> {
        for cmd in cmds {
            if matches!(cmd, BoogieCmd::ContinueTarget) {
                let from = self.scopes.iter_mut().rev().find(|s| s.is_loop);
                let mut from = from.map_or_else(Vec::new, |s| std::mem::take(&mut s.continues));
                if !from.is_empty() {
                    self.finish(cur, out);
                }
                from.extend(cur);
                cur = self.join(&from);
                out.push(BoogieCmd::ContinueTarget);
                continue;
            }
            cur = match cur {
                Some(block) => self.cmd(cmd, block, out),
                // Boogie removes code that no block jumps to, unless `continue` enters it later.
                None if contains_continue_target(cmd) => match cmd {
                    BoogieCmd::Block(inner) => self.seq(inner, None, out),
                    _ => None,
                },
                None => None,
            };
        }
        cur
    }

    fn nested(&mut self, cmds: &[BoogieCmd], block: usize) -> (Vec<BoogieCmd>, Option<usize>) {
        let mut out = Vec::new();
        let end = self.seq(cmds, Some(block), &mut out);
        (out, end)
    }

    #[allow(clippy::too_many_lines)]
    fn cmd(&mut self, cmd: &BoogieCmd, cur: usize, out: &mut Vec<BoogieCmd>) -> Option<usize> {
        let adds_command = matches!(
            cmd,
            BoogieCmd::Capture(_)
                | BoogieCmd::Assert(..)
                | BoogieCmd::Assume(_)
                | BoogieCmd::AssumeWhere(_)
                | BoogieCmd::Assign(_)
                | BoogieCmd::Havoc(_)
        );
        if adds_command {
            self.blocks[cur].joined.clear();
        }
        match cmd {
            BoogieCmd::Capture(state) => {
                let block = if state.starts_block {
                    self.finish(Some(cur), out);
                    self.new_block(Some(cur))
                } else {
                    cur
                };
                let draft = &mut self.blocks[block];
                if draft.states.is_empty() {
                    draft.order = state.order;
                }
                draft.states.push(state.name.clone());
                Some(block)
            }
            BoogieCmd::Inline(site) => self.inline(site, cur, out),
            BoogieCmd::Goal { parts, .. } => parts
                .iter()
                .try_fold(cur, |cur, part| self.cmd(part, cur, out)),
            // Dafny removes the checks of the program itself, but not those of a call that it does
            // not inline.
            BoogieCmd::Assert(meta, cond) => {
                match meta.kind {
                    CALL_PRECONDITION => {
                        let mut meta = meta.clone();
                        // Keep these ids apart from those of the probes.
                        meta.id += CALL_CHECK_IDS;
                        out.push(BoogieCmd::Assert(meta, cond.clone()));
                    }
                    "postcondition violation" => {
                        self.has_postcondition |= self.active.is_empty();
                    }
                    "invariant violation" | "termination violation" => {}
                    _ => {
                        self.blocks[cur].is_cut |= matches!(cond, BoogieExpr::BoolLit(false));
                        out.push(BoogieCmd::Assume(cond.clone()));
                    }
                }
                Some(cur)
            }
            BoogieCmd::Assume(cond)
            | BoogieCmd::AssumeWhere(cond)
            | BoogieCmd::TrackedAssume(_, cond) => {
                self.blocks[cur].is_cut |= matches!(cond, BoogieExpr::BoolLit(false));
                out.push(cmd.clone());
                Some(cur)
            }
            BoogieCmd::Reveal(_) => {
                out.push(cmd.clone());
                Some(cur)
            }
            BoogieCmd::Assign(pairs) => {
                for (name, _) in pairs {
                    self.set_version(cur, name);
                }
                out.push(cmd.clone());
                Some(cur)
            }
            BoogieCmd::Havoc(names) => {
                for name in names {
                    self.set_version(cur, name);
                }
                out.push(cmd.clone());
                Some(cur)
            }
            BoogieCmd::Block(inner) => {
                let (cmds, end) = self.nested(inner, cur);
                out.push(BoogieCmd::Block(cmds));
                end
            }
            BoogieCmd::If {
                cond,
                then_cmds,
                else_cmds,
            } => {
                self.finish(Some(cur), out);
                let then_start = self.new_block(Some(cur));
                let (mut then_out, then_end) = self.nested(then_cmds, then_start);
                let else_start = self.new_block(Some(cur));
                let (mut else_out, else_end) = self.nested(else_cmds, else_start);
                // A branch that only checks something ends in `assume false`. No execution
                // continues after it.
                let is_check = |b: &usize| self.blocks[*b].is_cut && !self.blocks[cur].is_cut;
                let ends: Vec<usize> = [then_end, else_end]
                    .into_iter()
                    .flatten()
                    .filter(|b| !(is_check(b) && self.blocks[*b].states.is_empty()))
                    .collect();
                if ends.len() == 2 {
                    self.finish(then_end, &mut then_out);
                    self.finish(else_end, &mut else_out);
                }
                out.push(BoogieCmd::If {
                    cond: cond.clone(),
                    then_cmds: then_out,
                    else_cmds: else_out,
                });
                self.join(&ends)
            }
            BoogieCmd::LoopScope { label, body } => {
                self.push_scope(label.clone(), true);
                let mut inner = Vec::new();
                let end = match body.as_slice() {
                    [
                        before @ ..,
                        BoogieCmd::If {
                            cond,
                            then_cmds,
                            else_cmds,
                        },
                    ] => self.seq(before, Some(cur), &mut inner).and_then(|cur| {
                        self.loop_body(cond.as_ref(), then_cmds, else_cmds, cur, &mut inner)
                    }),
                    cmds => self.seq(cmds, Some(cur), &mut inner),
                };
                self.pop_scope(end, &mut inner, |body| {
                    out.push(BoogieCmd::LoopScope {
                        label: label.clone(),
                        body,
                    });
                })
            }
            BoogieCmd::Label(label, inner) => {
                self.push_scope(Some(label.clone()), false);
                let mut body = Vec::new();
                let end = self.cmd(inner, cur, &mut body);
                self.pop_scope(end, &mut body, |body| {
                    out.push(BoogieCmd::Label(
                        label.clone(),
                        Box::new(BoogieCmd::Block(body)),
                    ));
                })
            }
            BoogieCmd::Break(label) | BoogieCmd::Continue(label) => {
                let is_break = matches!(cmd, BoogieCmd::Break(_));
                self.finish(Some(cur), out);
                let target =
                    self.scopes.iter_mut().rev().find(|s| {
                        (is_break || s.is_loop) && (label.is_none() || s.label == *label)
                    });
                if let Some(scope) = target {
                    if is_break {
                        scope.breaks.push(cur);
                    } else {
                        scope.continues.push(cur);
                    }
                }
                out.push(cmd.clone());
                None
            }
            BoogieCmd::Return => {
                self.finish(Some(cur), out);
                self.exits.push(cur);
                out.push(BoogieCmd::Return);
                None
            }
            BoogieCmd::ContinueTarget => Some(cur),
        }
    }

    /// The body of a loop ends in `assume false`, which stands for the jump back to the loop
    /// head. The end of the body is before it.
    fn loop_body(
        &mut self,
        cond: Option<&BoogieExpr>,
        then_cmds: &[BoogieCmd],
        else_cmds: &[BoogieCmd],
        cur: usize,
        out: &mut Vec<BoogieCmd>,
    ) -> Option<usize> {
        self.finish(Some(cur), out);
        let body = match then_cmds.split_last() {
            Some((BoogieCmd::Assume(BoogieExpr::BoolLit(false)), body)) => body,
            _ => then_cmds,
        };
        let then_start = self.new_block(Some(cur));
        let (mut then_out, then_end) = self.nested(body, then_start);
        self.finish(then_end, &mut then_out);
        // After the body, the program uses no variable of an execution that comes to its end.
        for block in &mut self.blocks[then_start..] {
            block.keeps_probe = block.is_loop_end;
        }
        if let Some(end) = then_end {
            self.blocks[end].is_loop_end = true;
            self.blocks[end].keeps_probe = true;
        }
        then_out.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
        let else_start = self.new_block(Some(cur));
        let (else_out, else_end) = self.nested(else_cmds, else_start);
        out.push(BoogieCmd::If {
            cond: cond.cloned(),
            then_cmds: then_out,
            else_cmds: else_out,
        });
        else_end
    }

    fn push_scope(&mut self, label: Option<String>, is_loop: bool) {
        self.scopes.push(Scope {
            label,
            is_loop,
            breaks: Vec::new(),
            continues: Vec::new(),
        });
    }

    fn pop_scope(
        &mut self,
        end: Option<usize>,
        body: &mut Vec<BoogieCmd>,
        emit: impl FnOnce(Vec<BoogieCmd>),
    ) -> Option<usize> {
        let mut from = self.scopes.pop().map_or_else(Vec::new, |s| s.breaks);
        if !from.is_empty() {
            self.finish(end, body);
        }
        from.splice(0..0, end);
        emit(std::mem::take(body));
        self.join(&from)
    }

    /// Execute the body of the callee. The effects of the call's specification are already
    /// assumed, so the body only restricts them.
    fn inline(&mut self, site: &InlineSite, cur: usize, out: &mut Vec<BoogieCmd>) -> Option<usize> {
        let Some(&(callee, limit)) = self.bodies.get(site.callee.as_str()) else {
            return Some(cur);
        };
        let depth = self.active.iter().filter(|n| **n == callee.name).count();
        if depth >= limit {
            self.blocks[cur].is_cut = true;
            out.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
            return Some(cur);
        }
        self.finish(Some(cur), out);
        self.next_inline += 1;
        let suffix = format!("#inline{}", self.next_inline);
        let vars = callee.params.iter().chain(&callee.locals);
        let renaming = Renaming {
            names: vars.clone().map(|(name, _)| name.as_str()).collect(),
            suffix: &suffix,
        };
        self.locals
            .extend(vars.map(|(name, sort)| (format!("{name}{suffix}"), sort.clone())));
        let bind = |(name, value): &(String, BoogieExpr)| {
            let var = BoogieExpr::var(format!("{name}{suffix}"));
            BoogieCmd::Assume(BoogieExpr::eq(var, value.clone()))
        };
        let heap = |value: &Option<BoogieExpr>| {
            let value = value.clone()?;
            renaming
                .names
                .contains(HEAP)
                .then(|| bind(&(HEAP.to_owned(), value)))
        };
        out.extend(site.params.iter().map(bind));
        out.extend(heap(&site.heap_before));

        self.active.push(callee.name.clone());
        let label = format!("return{suffix}");
        let body: Vec<BoogieCmd> = callee
            .body
            .iter()
            .map(|c| renaming.cmd(c, &label))
            .collect();
        let start = self.new_block(Some(cur));
        let body = BoogieCmd::Label(label, Box::new(BoogieCmd::Block(body)));
        let end = self.cmd(&body, start, out);
        self.active.pop();
        self.finish(end, out);

        out.extend(site.results.iter().map(bind));
        out.extend(heap(&site.heap_after));
        end.map(|end| self.new_block(Some(end)))
    }

    #[allow(clippy::type_complexity)]
    fn into_blocks(self) -> (Vec<Block>, Vec<(String, bayleaf_boogie::BoogieSort)>) {
        let has_states = |i: &usize| !self.blocks[*i].states.is_empty();
        // Number only the blocks with states.
        let kept: Vec<usize> = (0..self.blocks.len()).filter(has_states).collect();
        let index: HashMap<usize, usize> = kept.iter().enumerate().map(|(n, &i)| (i, n)).collect();
        let blocks = kept
            .iter()
            .map(|&i| {
                let mut above =
                    std::iter::successors(self.blocks[i].dominator, |&d| self.blocks[d].dominator);
                Block {
                    states: self.blocks[i].states.clone(),
                    order: self.blocks[i].order,
                    probe: self.blocks[i].probe,
                    keeps_probe: self.blocks[i].keeps_probe,
                    is_loop_end: self.blocks[i].is_loop_end,
                    dominator: above.find_map(|d| index.get(&d).copied()),
                }
            })
            .collect();
        (blocks, self.locals)
    }
}

pub(super) const HEAP: &str = "$Heap";
/// The start of the names of the variables that tell if a result has a value.
const RESULT_TRACKER: &str = "$defass_ret_";
/// Added to the ids of the checks that remain in a probed implementation.
pub(super) const CALL_CHECK_IDS: usize = 1 << 40;

fn contains_continue_target(cmd: &BoogieCmd) -> bool {
    match cmd {
        BoogieCmd::ContinueTarget => true,
        BoogieCmd::Block(cmds) => cmds.iter().any(contains_continue_target),
        _ => false,
    }
}

/// Gives the variables of an inlined procedure new names.
struct Renaming<'a> {
    names: HashSet<&'a str>,
    suffix: &'a str,
}

impl Renaming<'_> {
    fn name(&self, name: &str) -> String {
        if self.names.contains(name) {
            format!("{name}{}", self.suffix)
        } else {
            name.to_owned()
        }
    }

    fn cmds(&self, cmds: &[BoogieCmd], exit: &str) -> Vec<BoogieCmd> {
        cmds.iter().map(|c| self.cmd(c, exit)).collect()
    }

    fn cmd(&self, cmd: &BoogieCmd, exit: &str) -> BoogieCmd {
        let bindings = |pairs: &[(String, BoogieExpr)]| -> Vec<(String, BoogieExpr)> {
            let one = |(n, e): &(String, BoogieExpr)| (n.clone(), self.expr(e));
            pairs.iter().map(one).collect()
        };
        match cmd {
            BoogieCmd::Assert(meta, e) => BoogieCmd::Assert(meta.clone(), self.expr(e)),
            BoogieCmd::Assume(e) | BoogieCmd::AssumeWhere(e) => BoogieCmd::Assume(self.expr(e)),
            BoogieCmd::TrackedAssume(id, e) => BoogieCmd::TrackedAssume(id.clone(), self.expr(e)),
            BoogieCmd::Goal { whole, parts } => BoogieCmd::Goal {
                whole: self.expr(whole),
                parts: parts.iter().map(|part| self.cmd(part, exit)).collect(),
            },
            BoogieCmd::Assign(pairs) => BoogieCmd::Assign(
                pairs
                    .iter()
                    .map(|(n, e)| (self.name(n), self.expr(e)))
                    .collect(),
            ),
            BoogieCmd::Havoc(vars) => BoogieCmd::Havoc(vars.iter().map(|v| self.name(v)).collect()),
            BoogieCmd::If {
                cond,
                then_cmds,
                else_cmds,
            } => BoogieCmd::If {
                cond: cond.as_ref().map(|c| self.expr(c)),
                then_cmds: self.cmds(then_cmds, exit),
                else_cmds: self.cmds(else_cmds, exit),
            },
            BoogieCmd::Block(inner) => BoogieCmd::Block(self.cmds(inner, exit)),
            BoogieCmd::LoopScope { label, body } => BoogieCmd::LoopScope {
                label: label.clone(),
                body: self.cmds(body, exit),
            },
            BoogieCmd::Label(label, inner) => {
                BoogieCmd::Label(label.clone(), Box::new(self.cmd(inner, exit)))
            }
            BoogieCmd::Return => BoogieCmd::Break(Some(exit.to_owned())),
            // The names in `params` and `results` belong to the callee of the nested call.
            BoogieCmd::Inline(site) => BoogieCmd::Inline(Box::new(InlineSite {
                callee: site.callee.clone(),
                params: bindings(&site.params),
                results: bindings(&site.results),
                heap_before: site.heap_before.as_ref().map(|e| self.expr(e)),
                heap_after: site.heap_after.as_ref().map(|e| self.expr(e)),
            })),
            BoogieCmd::Capture(_)
            | BoogieCmd::Reveal(_)
            | BoogieCmd::Break(_)
            | BoogieCmd::Continue(_)
            | BoogieCmd::ContinueTarget => cmd.clone(),
        }
    }

    /// The names of bound variables are different from those of the procedure's variables.
    fn expr(&self, e: &BoogieExpr) -> BoogieExpr {
        let one = |e: &BoogieExpr| Box::new(self.expr(e));
        let many = |es: &[BoogieExpr]| es.iter().map(|e| self.expr(e)).collect::<Vec<_>>();
        match e {
            BoogieExpr::Var(name) => BoogieExpr::Var(self.name(name)),
            BoogieExpr::BoolLit(_)
            | BoogieExpr::IntLit(_)
            | BoogieExpr::RealLit(_)
            | BoogieExpr::Fp32Lit(_)
            | BoogieExpr::Fp64Lit(_)
            | BoogieExpr::BvLit(..) => e.clone(),
            BoogieExpr::BvZeroExtend(n, a) => BoogieExpr::BvZeroExtend(*n, one(a)),
            BoogieExpr::BvExtract(hi, lo, a) => BoogieExpr::BvExtract(*hi, *lo, one(a)),
            BoogieExpr::BvToInt(a) => BoogieExpr::BvToInt(one(a)),
            BoogieExpr::IntToBv(n, a) => BoogieExpr::IntToBv(*n, one(a)),
            BoogieExpr::App(f, args) => BoogieExpr::App(f.clone(), many(args)),
            BoogieExpr::Unary(op, a) => BoogieExpr::Unary(*op, one(a)),
            BoogieExpr::Binary(op, a, b) => BoogieExpr::Binary(*op, one(a), one(b)),
            BoogieExpr::Ite(a, b, c) => BoogieExpr::Ite(one(a), one(b), one(c)),
            BoogieExpr::Select(a, b) => BoogieExpr::Select(one(a), one(b)),
            BoogieExpr::Store(a, b, c) => BoogieExpr::Store(one(a), one(b), one(c)),
            BoogieExpr::ConstArray(k, v, a) => BoogieExpr::ConstArray(k.clone(), v.clone(), one(a)),
            BoogieExpr::Let(pairs, body) => BoogieExpr::Let(
                pairs
                    .iter()
                    .map(|(n, e)| (n.clone(), self.expr(e)))
                    .collect(),
                one(body),
            ),
            BoogieExpr::Quant {
                is_forall,
                vars,
                triggers,
                weight,
                body,
            } => BoogieExpr::Quant {
                is_forall: *is_forall,
                vars: vars.clone(),
                triggers: triggers.iter().map(|t| many(t)).collect(),
                weight: *weight,
                body: one(body),
            },
        }
    }
}
