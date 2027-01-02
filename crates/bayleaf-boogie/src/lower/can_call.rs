//! `F#canCall` assumptions, as `CanCallAssumption` in Dafny.
//!
//! The axioms of a function apply only to arguments with `F#canCall`. A program text that Dafny
//! checked for well-formedness may use the axioms for each call in it. Thus each command that uses
//! an expression first assumes `#canCall` for the calls of this expression.
//!
//! The assumption comes from the lowered expression, in which each call is an application. So it
//! has the same arguments as the call, and it includes the calls of inlined predicates.

use std::collections::HashMap;
use std::ops::Range;

use crate::ir::ast::{BBinOp, BUnOp, BoogieCmd, BoogieDecl, BoogieExpr, BoogieProc, BoogieSort};
use crate::lower::expr::{boogie_expr_mentions_var, index_in_range};

/// How to write `#canCall` for a function symbol.
#[derive(Debug, Clone)]
pub struct CanCallSymbol {
    pub name: String,
    /// The number of first arguments that `#canCall` does not have: the layer, and the depth of a
    /// prefix predicate.
    pub skipped_args: usize,
}

/// The function whose own specification is checked. A call with the parameters of the function as
/// its arguments gives no assumption, because this would prove the specification with itself.
#[derive(Debug, Clone)]
pub struct SelfCall {
    pub boogie_name: String,
    /// The parameters, without the arguments that `#canCall` does not have.
    pub args: Vec<BoogieExpr>,
    /// The whole call.
    pub app: BoogieExpr,
}

#[derive(Debug, Clone, Default)]
pub struct CanCallSymbols {
    pub symbols: HashMap<String, CanCallSymbol>,
    pub self_call: Option<SelfCall>,
    /// Facts of the current procedure that give no assumption for their calls. Dafny has none for
    /// the predicate of a such-that statement.
    pub plain_facts: Vec<BoogieExpr>,
    /// The function whose procedure comes next, and the commands about its postcondition.
    pub own_contract: Option<(SelfCall, Vec<Range<usize>>)>,
    /// What [`CanCallSymbols::complete_procs`] must know about each procedure.
    pending: Vec<PendingProc>,
}

#[derive(Debug, Clone, Default)]
struct PendingProc {
    plain_facts: Vec<BoogieExpr>,
    own_contract: Option<(SelfCall, Vec<Range<usize>>)>,
}

impl CanCallSymbols {
    pub fn insert(&mut self, symbol: &str, can_call: String, skipped_args: usize) {
        let name = can_call;
        self.symbols
            .insert(symbol.to_owned(), CanCallSymbol { name, skipped_args });
    }

    /// Adds to each axiom about the type of a value the `#canCall` facts of the constraints in it,
    /// as the axiom of `$Is` in Dafny does.
    pub fn complete_type_axioms(&self, decls: &mut [BoogieDecl]) {
        let is_constraint = |name: &String| is_constraint_name(name);
        let symbols = (self.symbols.iter())
            .filter(|(name, _)| is_constraint(name))
            .map(|(name, symbol)| (name.clone(), symbol.clone()))
            .collect();
        let constraints = Self {
            symbols,
            ..Self::default()
        };
        if constraints.symbols.is_empty() {
            return;
        }
        for decl in decls {
            let (BoogieDecl::Axiom { expr, .. } | BoogieDecl::Definition { expr, .. }) = decl
            else {
                continue;
            };
            let fact = match expr {
                BoogieExpr::Quant {
                    is_forall: true,
                    body,
                    ..
                } => body.as_mut(),
                other => other,
            };
            if let Some(can_calls) = constraints.assumption(fact) {
                let rest = std::mem::replace(fact, BoogieExpr::BoolLit(true));
                *fact = BoogieExpr::and(can_calls, rest);
            }
        }
    }

    /// `expr` together with the assumption for its calls.
    #[must_use]
    pub fn with_assumption(&self, expr: BoogieExpr) -> BoogieExpr {
        match self.assumption(&expr) {
            Some(can_calls) => BoogieExpr::and(can_calls, expr),
            None => expr,
        }
    }

    /// `fact` together with the assumption for the calls in `source`, which is a part of it.
    #[must_use]
    pub fn with_assumption_of(&self, source: &BoogieExpr, fact: BoogieExpr) -> BoogieExpr {
        match self.assumption(source) {
            Some(can_calls) => BoogieExpr::and(can_calls, fact),
            None => fact,
        }
    }

    /// The assumption for the calls in `expr`, or `None` if it has no calls.
    #[must_use]
    pub fn assumption(&self, expr: &BoogieExpr) -> Option<BoogieExpr> {
        self.assumption_with(expr, false)
    }

    fn assumption_with(&self, expr: &BoogieExpr, in_assert: bool) -> Option<BoogieExpr> {
        let mut parts = Vec::new();
        self.collect_with(expr, in_assert, &mut parts);
        parts.into_iter().reduce(BoogieExpr::and)
    }

    fn collect(&self, expr: &BoogieExpr, out: &mut Vec<BoogieExpr>) {
        self.collect_with(expr, false, out);
    }

    fn collect_with(&self, expr: &BoogieExpr, in_assert: bool, out: &mut Vec<BoogieExpr>) {
        match expr {
            BoogieExpr::BoolLit(_)
            | BoogieExpr::IntLit(_)
            | BoogieExpr::RealLit(_)
            | BoogieExpr::Fp32Lit(_)
            | BoogieExpr::Fp64Lit(_)
            | BoogieExpr::BvLit(..) => {}
            BoogieExpr::Var(name) => {
                if let Some(symbol) = self.symbols.get(name) {
                    push_new(out, BoogieExpr::var(&symbol.name));
                }
            }
            BoogieExpr::App(name, args) => {
                for arg in args {
                    self.collect_with(arg, in_assert, out);
                }
                self.push_call(name, args, out);
            }
            BoogieExpr::Unary(_, inner)
            | BoogieExpr::BvZeroExtend(_, inner)
            | BoogieExpr::BvExtract(_, _, inner)
            | BoogieExpr::BvToInt(inner)
            | BoogieExpr::IntToBv(_, inner)
            | BoogieExpr::ConstArray(_, _, inner) => self.collect_with(inner, in_assert, out),
            BoogieExpr::Binary(BBinOp::And | BBinOp::Or | BBinOp::Implies, ..) => {
                self.collect_connective(expr, in_assert, out);
            }
            BoogieExpr::Binary(_, left, right) | BoogieExpr::Select(left, right) => {
                self.collect_with(left, in_assert, out);
                self.collect_with(right, in_assert, out);
            }
            BoogieExpr::Store(map, key, value) => {
                self.collect_with(map, in_assert, out);
                self.collect_with(key, in_assert, out);
                self.collect_with(value, in_assert, out);
            }
            BoogieExpr::Ite(cond, then_branch, else_branch) => {
                self.collect_with(cond, false, out);
                if let Some(part) = self.assumption_with(then_branch, false) {
                    push_new(out, BoogieExpr::implies((**cond).clone(), part));
                }
                if let Some(part) = self.assumption_with(else_branch, false) {
                    push_new(out, BoogieExpr::implies(negate(cond), part));
                }
            }
            BoogieExpr::Let(binds, body) => {
                for (_, value) in binds {
                    self.collect_with(value, false, out);
                }
                if let Some(part) = self.assumption_with(body, in_assert) {
                    let used: Vec<_> = binds
                        .iter()
                        .filter(|(name, _)| boogie_expr_mentions_var(&part, name))
                        .cloned()
                        .collect();
                    push_new(
                        out,
                        if used.is_empty() {
                            part
                        } else {
                            BoogieExpr::Let(used, Box::new(part))
                        },
                    );
                }
            }
            BoogieExpr::Quant {
                is_forall,
                vars,
                triggers,
                body,
                ..
            } => {
                if let Some(part) = self.assumption_with(body, false) {
                    let added;
                    let triggers = if triggers.is_empty() {
                        added = self.call_triggers(vars, body);
                        &added
                    } else {
                        triggers
                    };
                    // In `Assert`, `guarded_goal` already injects `#canCall` inside untriggered
                    // `forall` goals reachable via `And` / `Implies` RHS; emitting an untriggered
                    // positive assumption (e.g. from let-such-that uniqueness
                    // `forall wst, wst2 :: P(wst) && P(wst2) ==> ...`) causes Cartesian-product
                    // E-matching blowups.
                    if !(in_assert && *is_forall && triggers.is_empty()) {
                        push_new(out, close_over(vars, triggers, part));
                    }
                }
            }
        }
    }

    /// Goes through the operands from left to right. Each operand has the previous ones as guards,
    /// one time only: `a ==> (A && (b ==> B))`.
    fn collect_connective(&self, expr: &BoogieExpr, in_assert: bool, out: &mut Vec<BoogieExpr>) {
        // `guarded_goal` only enters `And` and the RHS of `Implies`, never `Or` or `Implies` LHS.
        let is_and_or_implies =
            matches!(expr, BoogieExpr::Binary(BBinOp::And | BBinOp::Implies, ..));
        let propagate = in_assert && is_and_or_implies;
        let is_implies = matches!(expr, BoogieExpr::Binary(BBinOp::Implies, ..));
        let mut operands = Vec::new();
        push_operands(expr, &mut operands);
        let last_idx = operands.len().saturating_sub(1);
        let mut rest: Option<BoogieExpr> = None;
        for (i, (operand, guard)) in operands.into_iter().enumerate().rev() {
            let op_in_assert = propagate && (!is_implies || i == last_idx);
            let own = self.assumption_with(operand, op_in_assert);
            let guarded = rest.map(|part| {
                BoogieExpr::implies(
                    match guard {
                        Guard::Holds => operand.clone(),
                        Guard::Fails => negate(operand),
                    },
                    part,
                )
            });
            rest = match (own, guarded) {
                (Some(own), Some(guarded)) => Some(BoogieExpr::and(own, guarded)),
                (own, guarded) => own.or(guarded),
            };
        }
        if let Some(part) = rest {
            push_new(out, part);
        }
    }

    /// `#canCall` for the call `call` itself, without its arguments.
    #[must_use]
    pub fn call_fact(&self, call: &BoogieExpr) -> Option<BoogieExpr> {
        let BoogieExpr::App(name, args) = call else {
            return None;
        };
        let symbol = self.symbols.get(name)?;
        let args = args.get(symbol.skipped_args..).unwrap_or_default();
        Some(BoogieExpr::app(&symbol.name, args.to_vec()))
    }

    fn push_call(&self, name: &str, args: &[BoogieExpr], out: &mut Vec<BoogieExpr>) {
        // A function value gives access to the axioms of its function through its precondition.
        if let Some(arity) = name.strip_prefix("Apply#") {
            push_new(
                out,
                BoogieExpr::app(format!("Requires#{arity}"), args.to_vec()),
            );
            return;
        }
        // `seq(n, f)` contains the call `f(i)` for each index `i`.
        if let ("Seq#FromHandle", [heap, len, init]) = (name, args) {
            let index = "$seqinit_i".to_owned();
            let boxed = BoogieExpr::app("Box_Int", vec![BoogieExpr::var(&index)]);
            let call = vec![heap.clone(), init.clone(), boxed];
            let fact = BoogieExpr::implies(
                index_in_range(BoogieExpr::var(&index), len.clone()),
                BoogieExpr::app("Requires#1", call.clone()),
            );
            push_new(
                out,
                BoogieExpr::forall(
                    vec![(index, BoogieSort::Int)],
                    vec![vec![BoogieExpr::app("Apply#1", call)]],
                    None,
                    fact,
                ),
            );
            return;
        }
        let Some(symbol) = self.symbols.get(name) else {
            return;
        };
        let args = args.get(symbol.skipped_args..).unwrap_or_default();
        let can_call = BoogieExpr::app(&symbol.name, args.to_vec());
        let own = self
            .self_call
            .as_ref()
            .filter(|own| own.boogie_name == name && own.args.len() == args.len());
        let Some(own) = own else {
            push_new(out, can_call);
            return;
        };
        let differing = own.args.iter().zip(args).filter(|(own, arg)| own != arg);
        let is_own_call = differing
            .map(|(own, arg)| BoogieExpr::eq(arg.clone(), own.clone()))
            .reduce(BoogieExpr::and);
        if let Some(is_own_call) = is_own_call {
            push_new(out, BoogieExpr::bin(BBinOp::Or, is_own_call, can_call));
        }
    }

    /// Keeps the data of the next procedure until all symbols are known.
    pub fn finish_proc(&mut self) {
        self.pending.push(PendingProc {
            plain_facts: std::mem::take(&mut self.plain_facts),
            own_contract: self.own_contract.take(),
        });
    }

    /// Adds the assumptions to all procedures.
    pub fn complete_procs(&mut self, procs: &mut [BoogieProc]) {
        for (proc, pending) in procs.iter_mut().zip(std::mem::take(&mut self.pending)) {
            self.plain_facts = pending.plain_facts;
            let body = std::mem::take(&mut proc.body);
            proc.body = match &pending.own_contract {
                Some((own_call, commands)) => self.assume_in_function(body, own_call, commands),
                None => self.assume_in(body),
            };
        }
        self.plain_facts.clear();
    }

    /// The assumption for the calls in the body of a lifted symbol. An axiom cannot name the
    /// parameters of the function that is checked, so its own calls give no fact.
    pub fn lifted_assumption(&mut self, body: &BoogieExpr) -> Option<BoogieExpr> {
        let own_call = self.self_call.take();
        let own_symbol =
            (own_call.as_ref()).and_then(|call| self.symbols.remove_entry(&call.boogie_name));
        let fact = self.assumption(body);
        self.symbols.extend(own_symbol);
        self.self_call = own_call;
        fact
    }

    /// Triggers for a quantifier about the calls in `body`: each call that has all of `vars`, or
    /// else calls that have them together.
    #[must_use]
    pub fn call_triggers(
        &self,
        vars: &[(String, BoogieSort)],
        body: &BoogieExpr,
    ) -> Vec<Vec<BoogieExpr>> {
        let mut calls = Vec::new();
        self.collect_calls(body, &mut Vec::new(), &mut calls);
        let has = |call: &BoogieExpr, name: &str| boogie_expr_mentions_var(call, name);
        let whole: Vec<_> = (calls.iter())
            .filter(|call| vars.iter().all(|(name, _)| has(call, name)))
            .map(|call| vec![(*call).clone()])
            .collect();
        if !whole.is_empty() {
            return whole;
        }
        let mut open: Vec<&str> = vars.iter().map(|(name, _)| name.as_str()).collect();
        let mut terms = Vec::new();
        for call in calls {
            let count = open.len();
            open.retain(|name| !has(call, name));
            if open.len() < count {
                terms.push(call.clone());
            }
        }
        if open.is_empty() && !terms.is_empty() {
            vec![terms]
        } else {
            Vec::new()
        }
    }

    /// The calls in `expr` that can be a trigger.
    fn collect_calls<'e>(
        &self,
        expr: &'e BoogieExpr,
        inner: &mut Vec<&'e str>,
        out: &mut Vec<&'e BoogieExpr>,
    ) {
        if let BoogieExpr::App(name, args) = expr
            && (self.symbols.contains_key(name) || name.starts_with("Apply#"))
            && !is_constraint_name(name)
            && !is_precondition_name(name)
            && args.iter().all(is_trigger_term)
            && !inner
                .iter()
                .any(|name| boogie_expr_mentions_var(expr, name))
            && !out.contains(&expr)
        {
            out.push(expr);
        }
        let scope = inner.len();
        match expr {
            BoogieExpr::Quant { vars, .. } => inner.extend(vars.iter().map(|(n, _)| n.as_str())),
            BoogieExpr::Let(binds, _) => inner.extend(binds.iter().map(|(n, _)| n.as_str())),
            _ => {}
        }
        for part in parts(expr) {
            self.collect_calls(part, inner, out);
        }
        inner.truncate(scope);
    }

    /// `goal` with the assumption inside each `forall` that has no trigger. The solver proves such
    /// a goal for one arbitrary value, and this gives it `#canCall` for that value.
    fn guarded_goal(&self, goal: BoogieExpr) -> BoogieExpr {
        match goal {
            BoogieExpr::Binary(op @ BBinOp::And, left, right) => BoogieExpr::Binary(
                op,
                Box::new(self.guarded_goal(*left)),
                Box::new(self.guarded_goal(*right)),
            ),
            BoogieExpr::Binary(op @ BBinOp::Implies, left, right) => {
                BoogieExpr::Binary(op, left, Box::new(self.guarded_goal(*right)))
            }
            // Do not descend into `Let`: injecting recursive `#canCall` hypotheses inside
            // let-such-that uniqueness `forall` goals triggers E-matching blowups (git-issue-867).
            BoogieExpr::Quant {
                is_forall: true,
                vars,
                triggers,
                weight,
                body,
            } if triggers.is_empty() => {
                let can_calls = self.assumption(&body);
                let body = self.guarded_goal(*body);
                BoogieExpr::Quant {
                    is_forall: true,
                    vars,
                    triggers,
                    weight,
                    body: Box::new(match can_calls {
                        Some(can_calls) => BoogieExpr::implies(can_calls, body),
                        None => body,
                    }),
                }
            }
            other => other,
        }
    }

    /// Like `assume_in` for the procedure that checks a function. Only the commands in
    /// `own_contract` give no fact for a call of the function itself.
    fn assume_in_function(
        &mut self,
        cmds: Vec<BoogieCmd>,
        own_call: &SelfCall,
        own_contract: &[Range<usize>],
    ) -> Vec<BoogieCmd> {
        let mut out = Vec::with_capacity(cmds.len());
        for (index, cmd) in cmds.into_iter().enumerate() {
            let is_own = own_contract.iter().any(|range| range.contains(&index));
            self.self_call = is_own.then(|| own_call.clone());
            out.extend(self.assume_in(vec![cmd]));
        }
        self.self_call = None;
        out
    }

    /// Puts the assumption for each command in front of this command.
    #[must_use]
    pub fn assume_in(&self, cmds: Vec<BoogieCmd>) -> Vec<BoogieCmd> {
        let mut out = Vec::with_capacity(cmds.len());
        for cmd in cmds {
            // The type predicate quantifies over hypothetical applications.
            // Granting #canCall here lets a recursive lambda use its own
            // unproved postcondition to satisfy the conversion.
            if matches!(&cmd, BoogieCmd::Assert(meta, _) if meta.kind == crate::ir::ast::AssertMeta::LAMBDA_TYPE_CHECK)
            {
                out.push(cmd);
                continue;
            }
            let mut parts = Vec::new();
            match &cmd {
                BoogieCmd::Assume(expr) | BoogieCmd::AssumeWhere(expr)
                    if self.plain_facts.contains(expr) => {}
                BoogieCmd::Assert(_, expr) | BoogieCmd::Goal { whole: expr, .. } => {
                    self.collect_with(expr, true, &mut parts);
                }
                BoogieCmd::Assume(expr) | BoogieCmd::AssumeWhere(expr) => {
                    self.collect_with(expr, false, &mut parts);
                }
                BoogieCmd::Assign(assigns) => {
                    for (_, value) in assigns {
                        self.collect(value, &mut parts);
                    }
                }
                BoogieCmd::If {
                    cond: Some(cond), ..
                } => self.collect(cond, &mut parts),
                _ => {}
            }
            out.extend(parts.into_iter().map(BoogieCmd::Assume));
            out.push(match cmd {
                BoogieCmd::Assert(meta, goal) => BoogieCmd::Assert(meta, self.guarded_goal(goal)),
                BoogieCmd::Goal { whole, parts } => BoogieCmd::Goal {
                    whole: self.guarded_goal(whole),
                    parts: self.assume_in(parts),
                },
                BoogieCmd::If {
                    cond,
                    then_cmds,
                    else_cmds,
                } => BoogieCmd::If {
                    cond,
                    then_cmds: self.assume_in(then_cmds),
                    else_cmds: self.assume_in(else_cmds),
                },
                BoogieCmd::Block(cmds) => BoogieCmd::Block(self.assume_in(cmds)),
                BoogieCmd::LoopScope { label, body } => BoogieCmd::LoopScope {
                    label,
                    body: self.assume_in(body),
                },
                BoogieCmd::Label(name, inner) => BoogieCmd::Label(
                    name,
                    Box::new(BoogieCmd::Block(self.assume_in(vec![*inner]))),
                ),
                other => other,
            });
        }
        out
    }
}

/// What an operand says when Dafny evaluates the operands after it.
#[derive(Clone, Copy)]
enum Guard {
    Holds,
    Fails,
}

/// The operands of nested connectives in the order of their evaluation. Only a chain that has the
/// same guards when it associates to the right is split.
fn push_operands<'e>(expr: &'e BoogieExpr, out: &mut Vec<(&'e BoogieExpr, Guard)>) {
    match expr {
        BoogieExpr::Binary(op @ (BBinOp::And | BBinOp::Implies | BBinOp::Or), left, right) => {
            push_left_operands(*op, left, out);
            push_operands(right, out);
        }
        _ => out.push((expr, Guard::Holds)),
    }
}

fn push_left_operands<'e>(
    op: BBinOp,
    left: &'e BoogieExpr,
    out: &mut Vec<(&'e BoogieExpr, Guard)>,
) {
    let (chain, guard) = match op {
        BBinOp::Or => (BBinOp::Or, Guard::Fails),
        _ => (BBinOp::And, Guard::Holds),
    };
    match left {
        BoogieExpr::Binary(inner, first, second) if *inner == chain => {
            push_left_operands(op, first, out);
            push_left_operands(op, second, out);
        }
        _ => out.push((left, guard)),
    }
}

fn negate(expr: &BoogieExpr) -> BoogieExpr {
    match expr {
        BoogieExpr::Unary(BUnOp::Not, inner) => (**inner).clone(),
        _ => BoogieExpr::not(expr.clone()),
    }
}

/// A `forall` over the variables that `part` or the triggers use. Without such a variable in `part`
/// there is no quantifier.
fn close_over(
    vars: &[(String, BoogieSort)],
    triggers: &[Vec<BoogieExpr>],
    part: BoogieExpr,
) -> BoogieExpr {
    if !vars
        .iter()
        .any(|(name, _)| boogie_expr_mentions_var(&part, name))
    {
        return part;
    }
    let used = vars
        .iter()
        .filter(|(name, _)| {
            boogie_expr_mentions_var(&part, name)
                || triggers
                    .iter()
                    .flatten()
                    .any(|term| boogie_expr_mentions_var(term, name))
        })
        .cloned()
        .collect();
    BoogieExpr::forall(used, triggers.to_vec(), None, part)
}

fn push_new(out: &mut Vec<BoogieExpr>, part: BoogieExpr) {
    if !out.contains(&part) {
        out.push(part);
    }
}

/// The name of the constraint of a subset type or newtype, as `define_constraint` makes it.
fn is_constraint_name(name: &str) -> bool {
    name.strip_suffix(".pred").is_some()
}

/// The name of the precondition of a function. The solver replaces it by its body, so it cannot be
/// a trigger.
fn is_precondition_name(name: &str) -> bool {
    name.strip_suffix("#pre").is_some()
}

/// Triggers cannot have logical or arithmetic operators.
fn is_trigger_term(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::App(_, args) => args.iter().all(is_trigger_term),
        BoogieExpr::Select(map, key) => is_trigger_term(map) && is_trigger_term(key),
        BoogieExpr::Var(_)
        | BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(..) => true,
        _ => false,
    }
}

/// The direct parts of an expression.
fn parts(expr: &BoogieExpr) -> Vec<&BoogieExpr> {
    match expr {
        BoogieExpr::Var(_)
        | BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(..) => Vec::new(),
        BoogieExpr::App(_, args) => args.iter().collect(),
        BoogieExpr::Unary(_, inner)
        | BoogieExpr::BvZeroExtend(_, inner)
        | BoogieExpr::BvExtract(_, _, inner)
        | BoogieExpr::BvToInt(inner)
        | BoogieExpr::IntToBv(_, inner)
        | BoogieExpr::ConstArray(_, _, inner) => vec![inner],
        BoogieExpr::Binary(_, left, right) | BoogieExpr::Select(left, right) => vec![left, right],
        BoogieExpr::Store(map, key, value) => vec![map, key, value],
        BoogieExpr::Ite(cond, then_branch, else_branch) => vec![cond, then_branch, else_branch],
        BoogieExpr::Let(binds, body) => {
            let values = binds.iter().map(|(_, value)| value);
            values.chain(std::iter::once(&**body)).collect()
        }
        BoogieExpr::Quant { body, .. } => vec![body],
    }
}

#[cfg(test)]
mod tests {
    use super::CanCallSymbols;
    use crate::ir::ast::{BBinOp, BoogieExpr, BoogieSort};

    #[test]
    fn assumption_in_assert_skips_untriggered_but_keeps_triggered_forall_in_implies_and_let() {
        let mut syms = CanCallSymbols::default();
        syms.insert("P", "P#canCall".to_owned(), 0);
        let x = BoogieExpr::var("x");
        // `P(x + 1)` has an arithmetic op, so `call_triggers` cannot form a valid trigger.
        let p_x_plus_1 = BoogieExpr::app(
            "P",
            vec![BoogieExpr::bin(BBinOp::Add, x.clone(), BoogieExpr::int(1))],
        );
        let untriggered = BoogieExpr::forall(
            vec![("x".to_owned(), BoogieSort::Int)],
            Vec::new(),
            None,
            BoogieExpr::bin(BBinOp::Eq, p_x_plus_1, BoogieExpr::int(0)),
        );
        let nested_untrig = BoogieExpr::implies(
            BoogieExpr::var("cond"),
            BoogieExpr::Let(
                vec![("y".to_owned(), BoogieExpr::int(1))],
                Box::new(untriggered),
            ),
        );
        assert!(syms.assumption_with(&nested_untrig, false).is_some());
        assert!(syms.assumption_with(&nested_untrig, true).is_none());

        let triggered = BoogieExpr::forall(
            vec![("x".to_owned(), BoogieSort::Int)],
            Vec::new(),
            None,
            BoogieExpr::bin(
                BBinOp::Eq,
                BoogieExpr::app("P", vec![x]),
                BoogieExpr::int(0),
            ),
        );
        let nested_trig = BoogieExpr::implies(
            BoogieExpr::var("cond"),
            BoogieExpr::Let(
                vec![("y".to_owned(), BoogieExpr::int(1))],
                Box::new(triggered),
            ),
        );
        assert!(syms.assumption_with(&nested_trig, true).is_some());
    }
}
