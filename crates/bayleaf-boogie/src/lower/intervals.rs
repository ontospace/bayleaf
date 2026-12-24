//! The interval analysis that Boogie 3.5.5 runs before it makes verification conditions
//! (`NativeIntervalDomain`, `NativeAbstractInterpretation.Analyze`), for the loops of one procedure.
//!
//! The analysis finds constant bounds for each integer, real and Boolean variable at each loop
//! head. It starts from the assignments, checks and assumptions of the procedure and takes no
//! fact from the shape of the source text, so each bound is an invariant of the loop. The order of
//! the work list, the widening thresholds and the approximations are those of Boogie, because they
//! decide which bounds a program gets.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use crate::ir::ast::{BBinOp, BUnOp, BoogieCmd, BoogieExpr, BoogieProc, BoogieSort};

/// Bounds of a value. For an integer: `lo <= v < hi`. For a real: `lo <= v <= hi`. For a Boolean:
/// `lo` is 1 if the value is true, `hi` is 1 if it is false.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Bounds {
    lo: Option<i128>,
    hi: Option<i128>,
}

impl Bounds {
    const NONE: Self = Self { lo: None, hi: None };
    const TRUE: Self = Self {
        lo: Some(1),
        hi: None,
    };
    const FALSE: Self = Self {
        lo: None,
        hi: Some(1),
    };

    const fn is_none(self) -> bool {
        self.lo.is_none() && self.hi.is_none()
    }

    const fn swapped(self) -> Self {
        Self {
            lo: self.hi,
            hi: self.lo,
        }
    }

    fn meet(self, other: Self) -> Self {
        Self {
            lo: self.lo.max(other.lo),
            hi: match (self.hi, other.hi) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
        }
    }

    fn join(self, other: Self) -> Self {
        Self {
            lo: both(self.lo, other.lo, |a, b| Some(a.min(b))),
            hi: both(self.hi, other.hi, |a, b| Some(a.max(b))),
        }
    }

    /// All values of `self` are values of `other`.
    fn within(self, other: Self) -> bool {
        other.lo.is_none_or(|o| self.lo.is_some_and(|s| o <= s))
            && other.hi.is_none_or(|o| self.hi.is_some_and(|s| s <= o))
    }
}

fn both(
    a: Option<i128>,
    b: Option<i128>,
    f: impl FnOnce(i128, i128) -> Option<i128>,
) -> Option<i128> {
    f(a?, b?)
}

fn add(a: Option<i128>, b: Option<i128>) -> Option<i128> {
    both(a, b, i128::checked_add)
}

fn sub(a: Option<i128>, b: Option<i128>) -> Option<i128> {
    both(a, b, i128::checked_sub)
}

type VarId = usize;

/// What is known about the variables; `None` if the program point is not reachable.
type State = Option<BTreeMap<VarId, Bounds>>;

fn state_below(a: &State, b: &State) -> bool {
    match (a, b) {
        (None, _) => true,
        (_, None) => false,
        (Some(a), Some(b)) => b
            .iter()
            .all(|(v, want)| a.get(v).is_some_and(|have| have.within(*want))),
    }
}

fn combine(a: &State, b: State, f: impl Fn(Bounds, Bounds) -> Bounds) -> State {
    let (Some(a), Some(b)) = (a, &b) else {
        return if a.is_none() { b } else { a.clone() };
    };
    Some(
        a.iter()
            .filter_map(|(v, x)| {
                let joined = f(*x, *b.get(v)?);
                (!joined.is_none()).then_some((*v, joined))
            })
            .collect(),
    )
}

/// Constants of the program at which widening stops before it gives up a bound.
struct Thresholds {
    down: BTreeSet<i128>,
    up: BTreeSet<i128>,
}

impl Thresholds {
    fn widen(&self, old: Bounds, new: Bounds) -> Bounds {
        Bounds {
            lo: both(old.lo, new.lo, |o, n| {
                if o <= n {
                    Some(o)
                } else {
                    self.down.range(..=n).next_back().copied()
                }
            }),
            hi: both(old.hi, new.hi, |o, n| {
                if n <= o {
                    Some(o)
                } else {
                    self.up.range(n..).next().copied()
                }
            }),
        }
    }
}

enum Step<'a> {
    Cmd(&'a BoogieCmd),
    /// The condition of a branch, with its value.
    Guard(&'a BoogieExpr, bool),
    /// No execution goes past this point.
    Stop,
}

#[derive(Default)]
struct Block<'a> {
    steps: Vec<Step<'a>>,
    succs: Vec<usize>,
}

struct Scope {
    label: Option<String>,
    break_to: usize,
    continue_to: Option<usize>,
}

/// The control flow graph of a procedure. In contrast to the acyclic graph of the verification
/// condition, the end of a loop body goes back to the loop head.
#[derive(Default)]
struct Graph<'a> {
    blocks: Vec<Block<'a>>,
    scopes: Vec<Scope>,
    /// The head block of each loop, in textual order.
    loop_heads: Vec<usize>,
}

/// The body of a `LoopScope` as `lower_while` makes it.
struct LoopBody<'a> {
    /// The variables that an iteration can change.
    targets: &'a [String],
    /// Invariants that Boogie also reads in its analysis.
    facts: &'a [BoogieCmd],
    /// The commands before the guard.
    before: &'a [BoogieCmd],
    guard: Option<&'a BoogieExpr>,
    iteration: &'a [BoogieCmd],
    exit: &'a [BoogieCmd],
}

fn split_loop_body(body: &[BoogieCmd]) -> Option<LoopBody<'_>> {
    let [
        BoogieCmd::Havoc(targets),
        BoogieCmd::Block(_),
        BoogieCmd::Block(facts),
        BoogieCmd::Block(_),
        before @ ..,
        BoogieCmd::If {
            cond,
            then_cmds,
            else_cmds,
        },
    ] = body
    else {
        return None;
    };
    // The last command of an iteration stands for the edge back to the loop head.
    let [
        iteration @ ..,
        BoogieCmd::Assume(BoogieExpr::BoolLit(false)),
    ] = then_cmds.as_slice()
    else {
        return None;
    };
    Some(LoopBody {
        targets,
        facts,
        before,
        guard: cond.as_ref(),
        iteration,
        exit: else_cmds,
    })
}

impl<'a> Graph<'a> {
    fn block(&mut self) -> usize {
        self.blocks.push(Block::default());
        self.blocks.len() - 1
    }

    fn edge(&mut self, from: usize, to: usize) {
        self.blocks[from].succs.push(to);
    }

    fn seq(&mut self, cmds: &'a [BoogieCmd], mut cur: usize) -> usize {
        for cmd in cmds {
            cur = self.cmd(cmd, cur);
        }
        cur
    }

    fn cmd(&mut self, cmd: &'a BoogieCmd, cur: usize) -> usize {
        match cmd {
            BoogieCmd::Assert(..)
            | BoogieCmd::Assume(_)
            | BoogieCmd::Assign(_)
            | BoogieCmd::Havoc(_) => {
                self.blocks[cur].steps.push(Step::Cmd(cmd));
                cur
            }
            BoogieCmd::Block(cmds) => self.seq(cmds, cur),
            BoogieCmd::If {
                cond,
                then_cmds,
                else_cmds,
            } => {
                let (then_bb, else_bb) = self.branch(cond.as_ref());
                self.blocks[cur].succs = vec![then_bb, else_bb];
                let then_end = self.seq(then_cmds, then_bb);
                let else_end = self.seq(else_cmds, else_bb);
                let join = self.block();
                self.edge(then_end, join);
                self.edge(else_end, join);
                join
            }
            BoogieCmd::LoopScope { label, body } => self.loop_scope(label.as_ref(), body, cur),
            BoogieCmd::Label(label, inner) => {
                let exit = self.block();
                self.scopes.push(Scope {
                    label: Some(label.clone()),
                    break_to: exit,
                    continue_to: None,
                });
                let end = self.cmd(inner, cur);
                self.scopes.pop();
                self.edge(end, exit);
                exit
            }
            BoogieCmd::Return => self.block(),
            BoogieCmd::Break(label) => {
                let target = self.find_scope(label.as_ref(), |s| Some(s.break_to));
                self.jump(cur, target)
            }
            BoogieCmd::Continue(label) => {
                let target = self.find_scope(label.as_ref(), |s| s.continue_to);
                self.jump(cur, target)
            }
            BoogieCmd::ContinueTarget => {
                let Some(target) = self.find_scope(None, |s| s.continue_to) else {
                    return cur;
                };
                self.edge(cur, target);
                target
            }
        }
    }

    fn branch(&mut self, cond: Option<&'a BoogieExpr>) -> (usize, usize) {
        let (then_bb, else_bb) = (self.block(), self.block());
        if let Some(c) = cond {
            self.blocks[then_bb].steps.push(Step::Guard(c, true));
            self.blocks[else_bb].steps.push(Step::Guard(c, false));
        }
        (then_bb, else_bb)
    }

    fn find_scope(
        &self,
        label: Option<&String>,
        target: impl Fn(&Scope) -> Option<usize>,
    ) -> Option<usize> {
        self.scopes
            .iter()
            .rev()
            .filter(|s| label.is_none_or(|want| s.label.as_ref() == Some(want)))
            .find_map(target)
    }

    /// Goes from `cur` to `target` and returns a new block for the unreachable commands after it.
    fn jump(&mut self, cur: usize, target: Option<usize>) -> usize {
        if let Some(t) = target {
            self.edge(cur, t);
        }
        self.block()
    }

    fn loop_scope(&mut self, label: Option<&String>, body: &'a [BoogieCmd], cur: usize) -> usize {
        let head = self.block();
        self.edge(cur, head);
        self.loop_heads.push(head);
        let exit = self.block();
        let continue_to = self.block();
        self.scopes.push(Scope {
            label: label.cloned(),
            break_to: exit,
            continue_to: Some(continue_to),
        });
        // At the head, the variables have the values of the entry or of the end of an iteration.
        // The havoc and the assumptions there stand for this set of values, so they give nothing.
        let end = if let Some(parts) = split_loop_body(body) {
            let start = self.seq(parts.facts, head);
            // Dafny writes `while (true) { if (!$w) { ..; assume false; } if (!guard) { break; } ..`.
            // The blocks of the first two conditions have an effect on the order of the work list.
            let (done, body_bb) = (self.block(), self.block());
            self.blocks[done].steps.push(Step::Stop);
            self.blocks[start].succs = vec![done, body_bb];
            let (check, skip, last) = (self.block(), self.block(), self.block());
            self.blocks[check].steps.push(Step::Stop);
            self.blocks[body_bb].succs = vec![check, skip];
            self.edge(check, last);
            self.edge(skip, last);
            let last = self.seq(parts.before, last);
            let (iter_bb, done_bb) = self.branch(parts.guard);
            self.blocks[last].succs = vec![done_bb, iter_bb];
            let iter_end = self.seq(parts.iteration, iter_bb);
            self.edge(iter_end, head);
            self.seq(parts.exit, done_bb)
        } else {
            self.seq(body, head)
        };
        self.scopes.pop();
        self.edge(end, exit);
        exit
    }

    /// Joins each block with its only successor if it is the only predecessor of that block, as
    /// Boogie does before the analysis. The number of blocks on a path has an effect on the order
    /// of the work list.
    fn coalesce(&mut self) {
        let mut preds = vec![0_usize; self.blocks.len()];
        for b in &self.blocks {
            for s in &b.succs {
                preds[*s] += 1;
            }
        }
        let heads: HashSet<usize> = self.loop_heads.iter().copied().collect();
        for id in 0..self.blocks.len() {
            while let [next] = self.blocks[id].succs[..]
                && next != id
                && next != 0
                && preds[next] == 1
                && !heads.contains(&next)
            {
                let mut tail = std::mem::take(&mut self.blocks[next]);
                self.blocks[id].steps.append(&mut tail.steps);
                self.blocks[id].succs = tail.succs;
            }
        }
    }

    /// The blocks to which an edge goes back in a depth-first search from the entry.
    fn widen_points(&self) -> HashSet<usize> {
        #[derive(Clone, Copy, PartialEq)]
        enum Visit {
            New,
            Open,
            Done,
        }
        let mut status = vec![Visit::New; self.blocks.len()];
        let mut out = HashSet::new();
        let mut stack = vec![(0, 0)];
        status[0] = Visit::Open;
        while let Some((id, next)) = stack.pop() {
            let Some(succ) = self.blocks[id].succs.get(next).copied() else {
                status[id] = Visit::Done;
                continue;
            };
            stack.push((id, next + 1));
            match status[succ] {
                Visit::New => {
                    status[succ] = Visit::Open;
                    stack.push((succ, 0));
                }
                Visit::Open => {
                    out.insert(succ);
                }
                Visit::Done => {}
            }
        }
        out
    }
}

struct Analysis<'a> {
    vars: HashMap<&'a str, (VarId, &'a BoogieSort)>,
    /// With `--disable-nonlinear-arithmetic`, Dafny writes all integer arithmetic and order
    /// relations as functions, and the analysis does not look into a function.
    opaque_arithmetic: bool,
}

fn is_lit_wrapper(name: &str) -> bool {
    name.strip_prefix("Lit")
        .is_some_and(|rest| rest.chars().all(char::is_alphanumeric))
}

/// The value of an integer literal without a `Lit` wrapper.
fn raw_int(e: &BoogieExpr) -> Option<i128> {
    match e {
        BoogieExpr::IntLit(s) => s.parse().ok(),
        BoogieExpr::Unary(BUnOp::Neg, inner) => raw_int(inner)?.checked_neg(),
        _ => None,
    }
}

/// The value of an integer literal, with or without a `Lit` wrapper.
fn wrapped_int(e: &BoogieExpr) -> Option<i128> {
    match e {
        BoogieExpr::App(name, args) if is_lit_wrapper(name) && args.len() == 1 => raw_int(&args[0]),
        _ => raw_int(e),
    }
}

/// The operands of `l != r`, which lowering writes as `!(l == r)`.
fn not_equal_sides(e: &BoogieExpr) -> Option<(&BoogieExpr, &BoogieExpr)> {
    match e {
        BoogieExpr::Unary(BUnOp::Not, inner) => match inner.as_ref() {
            BoogieExpr::Binary(BBinOp::Eq, l, r) => Some((l, r)),
            _ => None,
        },
        _ => None,
    }
}

/// The integers around a real literal.
fn real_bounds(text: &str) -> Bounds {
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    let Ok(floor) = whole.parse::<i128>() else {
        return Bounds::NONE;
    };
    if !fraction.chars().all(|c| c.is_ascii_digit()) {
        return Bounds::NONE;
    }
    let is_whole = fraction.chars().all(|c| c == '0');
    Bounds {
        lo: Some(floor),
        hi: floor.checked_add(i128::from(!is_whole)),
    }
}

/// A check of a subset type or of a loop invariant. Boogie sees a type test or an implication
/// there, and the analysis takes nothing from them.
fn is_opaque_check(kind: &str, message: &str) -> bool {
    kind == "invariant violation"
        || message.contains("satisfy type")
        || message.contains("satisfy parameter type")
}

impl<'a> Analysis<'a> {
    fn var(&self, e: &BoogieExpr) -> Option<(VarId, &'a BoogieSort)> {
        match e {
            BoogieExpr::Var(name) => self.vars.get(name.as_str()).copied(),
            _ => None,
        }
    }

    fn has_sort(&self, e: &BoogieExpr, sort: &BoogieSort) -> bool {
        match e {
            BoogieExpr::Var(_) => self.var(e).is_some_and(|(_, s)| s == sort),
            BoogieExpr::BoolLit(_) | BoogieExpr::Unary(BUnOp::Not, _) => *sort == BoogieSort::Bool,
            BoogieExpr::RealLit(_) => *sort == BoogieSort::Real,
            BoogieExpr::Unary(BUnOp::Neg, inner) => self.has_sort(inner, sort),
            BoogieExpr::Binary(op, l, r) => match op {
                BBinOp::Add | BBinOp::Sub | BBinOp::Mul => {
                    self.has_sort(l, sort) || self.has_sort(r, sort)
                }
                BBinOp::RealDiv => *sort == BoogieSort::Real,
                BBinOp::Equiv
                | BBinOp::Implies
                | BBinOp::And
                | BBinOp::Or
                | BBinOp::Eq
                | BBinOp::Neq
                | BBinOp::Lt
                | BBinOp::Le
                | BBinOp::Gt
                | BBinOp::Ge => *sort == BoogieSort::Bool,
                _ => false,
            },
            BoogieExpr::Ite(_, l, r) => self.has_sort(l, sort) || self.has_sort(r, sort),
            BoogieExpr::App(name, args) if is_lit_wrapper(name) && args.len() == 1 => {
                self.has_sort(&args[0], sort)
            }
            _ => false,
        }
    }

    fn is_real(&self, l: &BoogieExpr, r: &BoogieExpr) -> bool {
        self.has_sort(l, &BoogieSort::Real) || self.has_sort(r, &BoogieSort::Real)
    }

    fn eval(&self, e: &BoogieExpr, state: &BTreeMap<VarId, Bounds>) -> Bounds {
        match e {
            BoogieExpr::BoolLit(true) => Bounds::TRUE,
            BoogieExpr::BoolLit(false) => Bounds::FALSE,
            BoogieExpr::IntLit(_) => {
                let n = raw_int(e);
                Bounds {
                    lo: n,
                    hi: add(n, Some(1)),
                }
            }
            BoogieExpr::RealLit(s) => real_bounds(s),
            BoogieExpr::Var(_) => self
                .var(e)
                .and_then(|(v, _)| state.get(&v).copied())
                .unwrap_or_default(),
            BoogieExpr::App(name, args) if is_lit_wrapper(name) && args.len() == 1 => {
                self.eval(&args[0], state)
            }
            BoogieExpr::Unary(BUnOp::Not, inner) => self.eval(inner, state).swapped(),
            BoogieExpr::Unary(BUnOp::Neg, inner) => {
                let b = self.eval(inner, state);
                let zero = Some(i128::from(!self.has_sort(inner, &BoogieSort::Real)));
                Bounds {
                    lo: sub(zero, b.hi),
                    hi: sub(zero, b.lo),
                }
            }
            BoogieExpr::Binary(op, l, r) => self.eval_binary(*op, l, r, state),
            BoogieExpr::Ite(c, l, r) => {
                let guard = self.eval(c, state);
                let (l, r) = (self.eval(l, state), self.eval(r, state));
                if guard.lo.is_some() {
                    l
                } else if guard.hi.is_some() {
                    r
                } else {
                    l.join(r)
                }
            }
            _ => Bounds::NONE,
        }
    }

    fn eval_binary(
        &self,
        op: BBinOp,
        left: &BoogieExpr,
        right: &BoogieExpr,
        state: &BTreeMap<VarId, Bounds>,
    ) -> Bounds {
        let (a, b) = (self.eval(left, state), self.eval(right, state));
        let is_real = self.is_real(left, right);
        if self.opaque_arithmetic && !is_real && !matches!(op, BBinOp::Eq | BBinOp::Neq) {
            let is_logic = matches!(
                op,
                BBinOp::Equiv | BBinOp::Implies | BBinOp::And | BBinOp::Or
            );
            if !is_logic {
                return Bounds::NONE;
            }
        }
        // The exclusive upper bound of an integer is one more than its largest value.
        let unit = i128::from(!is_real);
        let less = |x: Option<i128>, y: Option<i128>| both(x, y, |x, y| (x < y).then_some(1));
        let truth = |yes: bool, no: bool| {
            if yes {
                Bounds::TRUE
            } else if no {
                Bounds::FALSE
            } else {
                Bounds::NONE
            }
        };
        match op {
            BBinOp::And => truth(
                a.hi.is_none() && b.hi.is_none() && a.lo.is_some() && b.lo.is_some(),
                a.hi.is_some() || b.hi.is_some(),
            ),
            BBinOp::Or => truth(
                a.lo.is_some() || b.lo.is_some(),
                a.hi.is_some() && b.hi.is_some(),
            ),
            BBinOp::Implies => truth(
                a.hi.is_some() || b.lo.is_some(),
                a.lo.is_some() && b.hi.is_some(),
            ),
            BBinOp::Equiv => Self::eval_equal(true, is_real, a, b),
            BBinOp::Eq | BBinOp::Neq => {
                let is_bool = self.has_sort(left, &BoogieSort::Bool);
                let equal = Self::eval_equal(is_bool, is_real, a, b);
                if op == BBinOp::Eq {
                    equal
                } else {
                    equal.swapped()
                }
            }
            BBinOp::Gt => self.eval_binary(BBinOp::Lt, right, left, state),
            BBinOp::Ge => self.eval_binary(BBinOp::Le, right, left, state),
            // The largest value of `a` is `a.hi - unit`.
            BBinOp::Lt => truth(
                less(sub(a.hi, Some(unit)), b.lo).is_some(),
                both(b.hi, a.lo, |x, y| (x - unit <= y).then_some(1)).is_some(),
            ),
            BBinOp::Le => truth(
                both(a.hi, b.lo, |x, y| (x - unit <= y).then_some(1)).is_some(),
                less(sub(b.hi, Some(unit)), a.lo).is_some(),
            ),
            BBinOp::Add => Bounds {
                lo: add(a.lo, b.lo),
                hi: sub(add(a.hi, b.hi), Some(unit)),
            },
            BBinOp::Sub => Bounds {
                lo: add(sub(a.lo, b.hi), Some(unit)),
                hi: sub(a.hi, b.lo),
            },
            // Dafny writes integer `*`, `/` and `%` as functions. Boogie also has an upper bound
            // for the product of two reals with negative lower bounds. That bound is wrong (-2.0
            // is a lower bound of 100.0), so it is not here.
            BBinOp::Mul if is_real => match (a.lo, b.lo) {
                (Some(x), Some(y)) if 0 <= x && 0 <= y => Bounds {
                    lo: x.checked_mul(y),
                    hi: both(a.hi, b.hi, i128::checked_mul),
                },
                _ => Bounds::NONE,
            },
            BBinOp::RealDiv => match (a.lo, b.lo) {
                (Some(x), Some(y)) if 0 <= x && 0 < y => Bounds {
                    lo: Some(0),
                    hi: a.hi,
                },
                // The bound 0 also holds for a divisor from 0 on: division by zero is an error
                // that Dafny reports before this value is used.
                (Some(x), Some(0)) if 0 <= x => Bounds {
                    lo: Some(0),
                    hi: None,
                },
                _ => Bounds::NONE,
            },
            _ => Bounds::NONE,
        }
    }

    fn eval_equal(is_bool: bool, is_real: bool, a: Bounds, b: Bounds) -> Bounds {
        if is_bool {
            return if (a.lo.is_some() && b.lo.is_some()) || (a.hi.is_some() && b.hi.is_some()) {
                Bounds::TRUE
            } else if (a.lo.is_some() && b.hi.is_some()) || (a.hi.is_some() && b.lo.is_some()) {
                Bounds::FALSE
            } else {
                Bounds::NONE
            };
        }
        let apart = |x: Bounds, y: Bounds| {
            both(x.hi, y.lo, |h, l| {
                (if is_real { h < l } else { h <= l }).then_some(1)
            })
            .is_some()
        };
        if apart(a, b) || apart(b, a) {
            Bounds::FALSE
        } else if a == b && is_single(a, is_real) {
            Bounds::TRUE
        } else {
            Bounds::NONE
        }
    }

    /// Adds the constraint `bounds` for the variable `v`.
    fn restrict(state: State, v: VarId, sort: &BoogieSort, bounds: Bounds) -> State {
        let mut vars = state?;
        if bounds.is_none() {
            return Some(vars);
        }
        let met = vars.get(&v).copied().unwrap_or_default().meet(bounds);
        let is_real = *sort == BoogieSort::Real;
        if both(met.lo, met.hi, |lo, hi| {
            (if is_real { hi < lo } else { hi <= lo }).then_some(1)
        })
        .is_some()
        {
            return None;
        }
        vars.insert(v, met);
        Some(vars)
    }

    /// Adds what `e` says about single variables.
    fn constrain(&self, state: State, e: &BoogieExpr) -> State {
        let vars = state?;
        let (op, l, r) = match e {
            BoogieExpr::BoolLit(value) => return value.then_some(vars),
            BoogieExpr::App(name, args) if is_lit_wrapper(name) && args.len() == 1 => {
                return Some(vars);
            }
            BoogieExpr::Var(_) => {
                return match self.var(e) {
                    Some((v, sort)) => Self::restrict(Some(vars), v, sort, Bounds::TRUE),
                    None => Some(vars),
                };
            }
            BoogieExpr::Unary(BUnOp::Not, inner) => {
                if let Some((l, r)) = not_equal_sides(e) {
                    return self.constrain_relation(vars, BBinOp::Neq, l, r);
                }
                return match self.var(inner) {
                    Some((v, sort)) => Self::restrict(Some(vars), v, sort, Bounds::FALSE),
                    None => Some(vars),
                };
            }
            BoogieExpr::Binary(op, l, r) => (*op, l.as_ref(), r.as_ref()),
            _ => return Some(vars),
        };
        self.constrain_relation(vars, op, l, r)
    }

    fn constrain_relation(
        &self,
        vars: BTreeMap<VarId, Bounds>,
        op: BBinOp,
        l: &BoogieExpr,
        r: &BoogieExpr,
    ) -> State {
        let is_order = matches!(op, BBinOp::Lt | BBinOp::Le | BBinOp::Gt | BBinOp::Ge);
        if is_order && self.opaque_arithmetic && !self.is_real(l, r) {
            return Some(vars);
        }
        // Both sides use the state before this constraint.
        let (left, right) = (self.eval(l, &vars), self.eval(r, &vars));
        let (lvar, rvar) = (self.var(l), self.var(r));
        let unit = |sort: &BoogieSort| Some(i128::from(*sort != BoogieSort::Real));
        match op {
            // Boogie does not use the value of the left side for a variable on the right side.
            BBinOp::Eq | BBinOp::Equiv => match lvar {
                Some((v, sort)) => Self::restrict(Some(vars), v, sort, right),
                None => Some(vars),
            },
            BBinOp::Neq => {
                let not_equal = |vars: &BTreeMap<VarId, Bounds>,
                                 var: Option<(VarId, &BoogieSort)>,
                                 other: Bounds|
                 -> Bounds {
                    let Some((v, sort)) = var else {
                        return Bounds::NONE;
                    };
                    if *sort == BoogieSort::Real || !is_single(other, false) {
                        return Bounds::NONE;
                    }
                    let known = vars.get(&v).copied().unwrap_or_default();
                    if known.lo.is_some() && known.lo == other.lo {
                        Bounds {
                            lo: add(known.lo, Some(1)),
                            hi: None,
                        }
                    } else if known.hi.is_some() && known.hi == other.hi {
                        Bounds {
                            lo: None,
                            hi: other.lo,
                        }
                    } else {
                        Bounds::NONE
                    }
                };
                let for_left = not_equal(&vars, lvar, right);
                let for_right = not_equal(&vars, rvar, left);
                let mut state = Some(vars);
                for (var, bounds) in [(lvar, for_left), (rvar, for_right)] {
                    if let Some((v, sort)) = var {
                        state = Self::restrict(state, v, sort, bounds);
                    }
                }
                state
            }
            BBinOp::Gt => self.constrain_relation(vars, BBinOp::Lt, r, l),
            BBinOp::Ge => self.constrain_relation(vars, BBinOp::Le, r, l),
            BBinOp::Lt | BBinOp::Le => {
                let mut state = Some(vars);
                let strict = |sort| {
                    if op == BBinOp::Lt {
                        unit(sort)
                    } else {
                        Some(0)
                    }
                };
                if let Some((v, sort)) = rvar {
                    let lo = add(left.lo, strict(sort));
                    state = Self::restrict(state, v, sort, Bounds { lo, hi: None });
                }
                if let Some((v, sort)) = lvar {
                    let hi = sub(right.hi, strict(sort));
                    state = Self::restrict(state, v, sort, Bounds { lo: None, hi });
                }
                state
            }
            _ => Some(vars),
        }
    }

    fn assume(&self, state: State, e: &BoogieExpr) -> State {
        match e {
            BoogieExpr::Binary(BBinOp::And, l, r) => {
                let state = self.assume(state, l);
                self.assume(state, r)
            }
            _ => self.constrain(state, e),
        }
    }

    /// Assumes the negation of `e`. Only a relation or a negation has a simpler form.
    fn assume_not(&self, state: State, e: &BoogieExpr) -> State {
        let negated = match e {
            BoogieExpr::BoolLit(value) => return self.assume(state, &BoogieExpr::BoolLit(!value)),
            BoogieExpr::Unary(BUnOp::Not, inner) => return self.assume(state, inner),
            BoogieExpr::Binary(op, l, r) => match op {
                BBinOp::Eq => Some((BBinOp::Neq, l, r)),
                BBinOp::Neq => Some((BBinOp::Eq, l, r)),
                BBinOp::Lt => Some((BBinOp::Le, r, l)),
                BBinOp::Le => Some((BBinOp::Lt, r, l)),
                BBinOp::Ge => Some((BBinOp::Lt, l, r)),
                BBinOp::Gt => Some((BBinOp::Le, l, r)),
                _ => None,
            },
            BoogieExpr::Var(_) => {
                return match (self.var(e), state) {
                    (Some((v, sort)), state) => Self::restrict(state, v, sort, Bounds::FALSE),
                    (None, state) => state,
                };
            }
            _ => None,
        };
        match negated {
            Some((op, l, r)) => self.constrain_relation(state?, op, l, r),
            None => state,
        }
    }

    fn step(&self, state: State, step: &Step<'_>) -> State {
        match step {
            Step::Stop => None,
            Step::Guard(e, true) => self.assume(state, e),
            Step::Guard(e, false) => self.assume_not(state, e),
            Step::Cmd(BoogieCmd::Assert(meta, e)) => {
                if is_opaque_check(meta.kind, &meta.message) {
                    state
                } else {
                    self.assume(state, e)
                }
            }
            // This also reads the type of a variable, such as `0 <= n` for a `nat`. Boogie does
            // not: the type is a `where` clause there. But the resolver gives the type `int` to
            // `i` in `var i := n`, and in Dafny `i` is a `nat` too, so its bound must come from
            // here.
            Step::Cmd(BoogieCmd::Assume(e)) => self.assume(state, e),
            Step::Cmd(BoogieCmd::Assign(pairs)) => {
                let mut vars = state?;
                let values: Vec<Bounds> = pairs.iter().map(|(_, e)| self.eval(e, &vars)).collect();
                for ((name, _), bounds) in pairs.iter().zip(values) {
                    if let Some((v, _)) = self.vars.get(name.as_str()) {
                        if bounds.is_none() {
                            vars.remove(v);
                        } else {
                            vars.insert(*v, bounds);
                        }
                    }
                }
                Some(vars)
            }
            Step::Cmd(BoogieCmd::Havoc(names)) => {
                let mut vars = state?;
                for name in names {
                    if let Some((v, _)) = self.vars.get(name.as_str()) {
                        vars.remove(v);
                    }
                }
                Some(vars)
            }
            Step::Cmd(_) => state,
        }
    }

    /// The state at the start of each block.
    fn run(&self, graph: &Graph<'_>, thresholds: &Thresholds) -> Vec<State> {
        let widen_points = graph.widen_points();
        let mut pre: Vec<State> = vec![None; graph.blocks.len()];
        let mut work = VecDeque::from([(0, Some(BTreeMap::new()))]);
        while let Some((id, incoming)) = work.pop_front() {
            if state_below(&incoming, &pre[id]) {
                continue;
            }
            let start = if widen_points.contains(&id) {
                combine(&pre[id], incoming, |old, new| thresholds.widen(old, new))
            } else {
                combine(&pre[id], incoming, Bounds::join)
            };
            pre[id].clone_from(&start);
            let block = &graph.blocks[id];
            let end = block.steps.iter().fold(start, |s, step| self.step(s, step));
            for succ in &block.succs {
                work.push_back((*succ, end.clone()));
            }
        }
        pre
    }

    /// What `state` says about the variables `names`.
    fn describe(&self, state: &State, names: &[String]) -> BoogieExpr {
        let Some(vars) = state else {
            return BoogieExpr::BoolLit(false);
        };
        let mut out = BoogieExpr::BoolLit(true);
        for name in names {
            let Some((v, sort)) = self.vars.get(name.as_str()) else {
                continue;
            };
            let Some(bounds) = vars.get(v) else {
                continue;
            };
            let var = BoogieExpr::var(name);
            let facts = match sort {
                BoogieSort::Bool if bounds.lo.is_some() => var,
                BoogieSort::Bool => BoogieExpr::not(var),
                BoogieSort::Int | BoogieSort::Real => {
                    let is_real = **sort == BoogieSort::Real;
                    let number = |n| literal(n, is_real);
                    match (bounds.lo, bounds.hi) {
                        (Some(lo), _) if is_single(*bounds, is_real) => {
                            BoogieExpr::eq(var, number(lo))
                        }
                        (lo, hi) => {
                            let upper = if is_real { BBinOp::Le } else { BBinOp::Lt };
                            let lo =
                                lo.map(|n| BoogieExpr::bin(BBinOp::Le, number(n), var.clone()));
                            let hi = hi.map(|n| BoogieExpr::bin(upper, var.clone(), number(n)));
                            lo.into_iter()
                                .chain(hi)
                                .fold(BoogieExpr::BoolLit(true), BoogieExpr::and)
                        }
                    }
                }
                _ => continue,
            };
            out = BoogieExpr::and(out, facts);
        }
        out
    }
}

/// The bounds admit one value only.
fn is_single(b: Bounds, is_real: bool) -> bool {
    both(b.lo, b.hi, |lo, hi| {
        (add(Some(lo), Some(i128::from(!is_real))) == Some(hi)).then_some(1)
    })
    .is_some()
}

fn literal(n: i128, is_real: bool) -> BoogieExpr {
    let digits = n.unsigned_abs().to_string();
    let abs = if is_real {
        BoogieExpr::RealLit(format!("{digits}.0"))
    } else {
        BoogieExpr::IntLit(digits)
    };
    if n < 0 {
        BoogieExpr::Unary(BUnOp::Neg, Box::new(abs))
    } else {
        abs
    }
}

impl Thresholds {
    fn collect(cmds: &[BoogieCmd], opaque_arithmetic: bool) -> Self {
        let mut out = Self {
            down: BTreeSet::from([-1, 0, 1]),
            up: BTreeSet::from([0, 1]),
        };
        out.cmds(cmds, opaque_arithmetic);
        out
    }

    fn cmds(&mut self, cmds: &[BoogieCmd], opaque: bool) {
        for cmd in cmds {
            match cmd {
                BoogieCmd::Assert(_, e) | BoogieCmd::Assume(e) => self.expr(e, opaque),
                BoogieCmd::Assign(pairs) => pairs.iter().for_each(|(_, e)| self.expr(e, opaque)),
                BoogieCmd::If {
                    cond,
                    then_cmds,
                    else_cmds,
                } => {
                    if let Some(c) = cond {
                        self.expr(c, opaque);
                    }
                    self.cmds(then_cmds, opaque);
                    self.cmds(else_cmds, opaque);
                }
                BoogieCmd::Block(body) | BoogieCmd::LoopScope { body, .. } => {
                    self.cmds(body, opaque);
                }
                BoogieCmd::Label(_, inner) => self.cmds(std::slice::from_ref(inner), opaque),
                BoogieCmd::Havoc(_)
                | BoogieCmd::Return
                | BoogieCmd::Break(_)
                | BoogieCmd::Continue(_)
                | BoogieCmd::ContinueTarget => {}
            }
        }
    }

    /// Adds the literals next to a relation. Dafny removes the `Lit` wrapper of a literal for
    /// `<`, `>` and `!=` but keeps it for `<=`, `>=` and `==`, and Boogie sees only a literal
    /// without a wrapper here.
    fn expr(&mut self, e: &BoogieExpr, opaque: bool) {
        if let Some((l, r)) = not_equal_sides(e) {
            self.relation(BBinOp::Neq, l, r);
            self.expr(l, opaque);
            self.expr(r, opaque);
            return;
        }
        match e {
            BoogieExpr::Binary(op, l, r) => {
                let is_order = matches!(op, BBinOp::Lt | BBinOp::Le | BBinOp::Gt | BBinOp::Ge);
                if !(opaque && is_order) {
                    self.relation(*op, l, r);
                }
                self.expr(l, opaque);
                self.expr(r, opaque);
            }
            BoogieExpr::App(_, args) => args.iter().for_each(|a| self.expr(a, opaque)),
            BoogieExpr::Unary(_, a)
            | BoogieExpr::BvZeroExtend(_, a)
            | BoogieExpr::BvExtract(_, _, a)
            | BoogieExpr::BvToInt(a)
            | BoogieExpr::IntToBv(_, a)
            | BoogieExpr::ConstArray(_, _, a)
            | BoogieExpr::Quant { body: a, .. } => self.expr(a, opaque),
            BoogieExpr::Select(a, b) => {
                self.expr(a, opaque);
                self.expr(b, opaque);
            }
            BoogieExpr::Ite(a, b, c) | BoogieExpr::Store(a, b, c) => {
                self.expr(a, opaque);
                self.expr(b, opaque);
                self.expr(c, opaque);
            }
            BoogieExpr::Let(bindings, body) => {
                for (_, e) in bindings {
                    self.expr(e, opaque);
                }
                self.expr(body, opaque);
            }
            BoogieExpr::BoolLit(_)
            | BoogieExpr::IntLit(_)
            | BoogieExpr::RealLit(_)
            | BoogieExpr::BvLit(..)
            | BoogieExpr::Var(_) => {}
        }
    }

    fn relation(&mut self, op: BBinOp, l: &BoogieExpr, r: &BoogieExpr) {
        let mut add_all = |down: &[Option<i128>], up: &[Option<i128>]| {
            self.down.extend(down.iter().flatten());
            self.up.extend(up.iter().flatten());
        };
        let near = |k: i128, d: i128| k.checked_add(d);
        match op {
            BBinOp::Eq | BBinOp::Neq => {
                for side in [l, r] {
                    let k = if op == BBinOp::Eq {
                        raw_int(side)
                    } else {
                        wrapped_int(side)
                    };
                    if let Some(k) = k {
                        add_all(&[near(k, -1), Some(k)], &[near(k, 1), near(k, 2)]);
                    }
                }
            }
            BBinOp::Le => {
                if let Some(k) = raw_int(l) {
                    add_all(&[near(k, -1), Some(k)], &[]);
                }
                if let Some(k) = raw_int(r) {
                    add_all(&[], &[near(k, 1), near(k, 2)]);
                }
            }
            BBinOp::Lt => {
                if let Some(k) = wrapped_int(l) {
                    add_all(&[Some(k), near(k, 1)], &[]);
                }
                if let Some(k) = wrapped_int(r) {
                    add_all(&[], &[Some(k), near(k, 1)]);
                }
            }
            BBinOp::Ge => self.relation(BBinOp::Le, r, l),
            BBinOp::Gt => self.relation(BBinOp::Lt, r, l),
            _ => {}
        }
    }
}

fn has_loop(cmds: &[BoogieCmd]) -> bool {
    cmds.iter().any(|c| match c {
        BoogieCmd::LoopScope { .. } => true,
        BoogieCmd::Block(body) => has_loop(body),
        BoogieCmd::If {
            then_cmds,
            else_cmds,
            ..
        } => has_loop(then_cmds) || has_loop(else_cmds),
        BoogieCmd::Label(_, inner) => has_loop(std::slice::from_ref(inner)),
        _ => false,
    })
}

/// Puts the next of `facts` at the head of each loop, in textual order.
fn insert_facts(cmds: &mut [BoogieCmd], facts: &mut impl Iterator<Item = BoogieExpr>) {
    for cmd in cmds {
        match cmd {
            BoogieCmd::LoopScope { body, .. } => {
                let fact = facts.next();
                if let [_, BoogieCmd::Block(assumptions), ..] = body.as_mut_slice()
                    && let Some(fact) = fact
                    && fact != BoogieExpr::BoolLit(true)
                {
                    assumptions.insert(0, BoogieCmd::Assume(fact));
                }
                insert_facts(body, facts);
            }
            BoogieCmd::Block(body) => insert_facts(body, facts),
            BoogieCmd::If {
                then_cmds,
                else_cmds,
                ..
            } => {
                insert_facts(then_cmds, facts);
                insert_facts(else_cmds, facts);
            }
            BoogieCmd::Label(_, inner) => insert_facts(std::slice::from_mut(inner), facts),
            _ => {}
        }
    }
}

/// The assigned variables of each loop, in textual order.
fn loop_targets<'a>(cmds: &'a [BoogieCmd], out: &mut Vec<&'a [String]>) {
    for cmd in cmds {
        match cmd {
            BoogieCmd::LoopScope { body, .. } => {
                out.push(split_loop_body(body).map_or(&[], |parts| parts.targets));
                loop_targets(body, out);
            }
            BoogieCmd::Block(body) => loop_targets(body, out),
            BoogieCmd::If {
                then_cmds,
                else_cmds,
                ..
            } => {
                loop_targets(then_cmds, out);
                loop_targets(else_cmds, out);
            }
            BoogieCmd::Label(_, inner) => loop_targets(std::slice::from_ref(inner), out),
            _ => {}
        }
    }
}

/// Assumes, at the head of each loop of `proc`, the bounds that Boogie infers there.
pub(super) fn assume_loop_bounds(proc: &mut BoogieProc, opaque_arithmetic: bool) {
    if !has_loop(&proc.body) {
        return;
    }
    let analysis = Analysis {
        vars: proc
            .params
            .iter()
            .chain(&proc.locals)
            .enumerate()
            .map(|(id, (name, sort))| (name.as_str(), (id, sort)))
            .collect(),
        opaque_arithmetic,
    };
    let thresholds = Thresholds::collect(&proc.body, opaque_arithmetic);
    let mut graph = Graph::default();
    let entry = graph.block();
    graph.seq(&proc.body, entry);
    graph.coalesce();
    let pre = analysis.run(&graph, &thresholds);
    let mut targets = Vec::new();
    loop_targets(&proc.body, &mut targets);
    let mut facts = Vec::new();
    for (head, names) in graph.loop_heads.iter().zip(targets) {
        facts.push(analysis.describe(&pre[*head], names));
    }
    insert_facts(&mut proc.body, &mut facts.into_iter());
}

#[cfg(test)]
mod tests {
    use super::*;

    fn range(lo: Option<i128>, hi: Option<i128>) -> Bounds {
        Bounds { lo, hi }
    }

    #[test]
    fn widening_stops_at_the_next_constant() {
        let thresholds = Thresholds {
            down: BTreeSet::from([-1, 0, 1]),
            up: BTreeSet::from([0, 1, 10, 11]),
        };
        let old = range(Some(0), Some(1));
        assert!(thresholds.widen(old, range(Some(0), Some(2))) == range(Some(0), Some(10)));
        assert!(thresholds.widen(old, range(Some(0), Some(12))) == range(Some(0), None));
        assert!(thresholds.widen(old, range(Some(-5), Some(1))) == range(None, Some(1)));
    }

    #[test]
    fn a_literal_counts_for_a_threshold_as_in_the_text_that_dafny_writes() {
        let wrapped = || BoogieExpr::app("LitInt", vec![BoogieExpr::int(7)]);
        let collect = |op| {
            let e = BoogieExpr::bin(op, BoogieExpr::var("x"), wrapped());
            Thresholds::collect(&[BoogieCmd::Assume(e)], false).up
        };
        assert_eq!(collect(BBinOp::Lt), BTreeSet::from([0, 1, 7, 8]));
        assert_eq!(collect(BBinOp::Neq), BTreeSet::from([0, 1, 8, 9]));
        assert_eq!(collect(BBinOp::Le), BTreeSet::from([0, 1]));
    }

    #[test]
    fn no_bound_for_a_product_of_reals_that_can_be_negative() {
        let vars = HashMap::from([("x", (0, &BoogieSort::Real))]);
        let analysis = Analysis {
            vars,
            opaque_arithmetic: false,
        };
        let state = BTreeMap::from([(0, range(Some(-2), Some(1)))]);
        let x = || BoogieExpr::var("x");
        let square = analysis.eval(&BoogieExpr::bin(BBinOp::Mul, x(), x()), &state);
        assert!(square.is_none());
    }
}
