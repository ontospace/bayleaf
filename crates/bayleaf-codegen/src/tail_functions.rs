//! Dafny's automatic accumulators for recursive functions.
//!
//! Dafny compiles `F(n) = if n == 0 then 0 else 2 + F(n - 1)` to a loop with an accumulator, so
//! its depth has no limit. This pass gives such a function a tail recursive helper with one more
//! parameter, and the function calls the helper. The targets already make loops of tail calls.

use std::borrow::Cow;
use std::cell::Cell;
use std::collections::{HashMap, HashSet};

use bayleaf_resolve::hir::{FunctionHir, ResolvedProgram, TypedExpr, TypedExprKind, VarDeclHir};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::BinOp;

use crate::visit::for_each_child;

/// How a function combines the result of its recursive call with another value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Accumulator {
    Add,
    Sub,
    Mul,
    Union,
    Difference,
    /// `F(..) + x` on sequences.
    ConcatRight,
    /// `x + F(..)` on sequences.
    ConcatLeft,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Status {
    /// There is no recursive call.
    Trivial,
    Tail,
    Accumulates(Accumulator),
    NotTail,
}

impl Status {
    fn or(self, other: Self) -> Self {
        match (self, other) {
            (Self::Trivial, s) | (s, Self::Trivial) => s,
            (Self::NotTail, _) | (_, Self::NotTail) => Self::NotTail,
            (Self::Tail, s) | (s, Self::Tail) => s,
            (a, b) if a == b => a,
            _ => Self::NotTail,
        }
    }
}

/// The operand of a binary expression that contains the recursive call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Operand {
    Left,
    Right,
}

/// Gives each function that Dafny calls "auto-accumulator tail recursive" its helper.
pub fn add_accumulators(program: &ResolvedProgram) -> Cow<'_, ResolvedProgram> {
    let mut scc_sizes = HashMap::new();
    for scc in program.functions.iter().filter_map(|f| f.scc_id) {
        *scc_sizes.entry(scc).or_insert(0_usize) += 1;
    }
    let is_alone = |f: &FunctionHir| f.scc_id.is_none_or(|scc| scc_sizes.get(&scc) == Some(&1));
    let mut found: HashMap<usize, Status> = (program.functions.iter().enumerate())
        .filter(|(_, f)| !f.is_ghost && f.by_method.is_none() && is_alone(f))
        .filter_map(|(i, f)| {
            let body = f.body.as_ref()?;
            let status = Analysis { function: f }.status(body, true);
            let is_changed = matches!(status, Status::Accumulates(_))
                || (status == Status::Tail && has_statement_in_tail(body));
            is_changed.then_some((i, status))
        })
        .collect();
    if found.is_empty() {
        return Cow::Borrowed(program);
    }
    let mut program = program.clone();
    let mut names: HashSet<String> = (program.functions.iter().map(|f| f.name.clone()))
        .chain(program.methods.iter().map(|m| m.name.clone()))
        .chain(program.consts.iter().map(|c| c.name.clone()))
        .collect();
    let mut helpers: HashMap<DefId, Vec<DefId>> = HashMap::new();
    let old_functions = std::mem::take(&mut program.functions);
    let mut functions = Vec::with_capacity(old_functions.len() + found.len());
    for (i, mut function) in old_functions.into_iter().enumerate() {
        let found = found.remove(&i);
        let Some((status, body)) = found.and_then(|s| Some((s, function.body.take()?))) else {
            functions.push(function);
            continue;
        };
        let next_local_id = Cell::new(program.next_local_id);
        let Status::Accumulates(accumulator) = status else {
            let rewrite = Rewrite {
                function: &function,
                accumulator: None,
                helper: function.id,
                next_local_id: &next_local_id,
            };
            let body = rewrite.expr(&body, None);
            function.body = Some(body);
            functions.push(function);
            continue;
        };
        let helper_id = DefId(program.next_def_id);
        program.next_def_id += 1;
        let mut name = format!("{}__acc", function.name);
        while !names.insert(name.clone()) {
            name.push('_');
        }
        let ty = &function.return_ty;
        let param = accumulator_var("_accumulator", &next_local_id, ty, function.span);
        let rewrite = Rewrite {
            function: &function,
            accumulator: Some(accumulator),
            helper: helper_id,
            next_local_id: &next_local_id,
        };
        let helper_body = rewrite.expr(&body, Some(&local(&param)));

        let mut helper = function.clone();
        helper.id = helper_id;
        helper.full_name = format!("{}__acc", helper.full_name);
        helper.boogie_name = format!("{}__acc", helper.boogie_name);
        helper.name = name;
        helper.body = Some(helper_body);
        helper.params.push(param);

        // The helper has the parameters of the old body, so the function gets new ones.
        for p in &mut function.params {
            p.id = fresh_local(&next_local_id);
        }
        function.body = Some(first_call(&function, &helper, accumulator, body.span));

        if let Some(owner) = function.enclosing_datatype {
            helpers.entry(owner).or_default().push(helper_id);
        }
        functions.push(function);
        functions.push(helper);
        program.next_local_id = next_local_id.get();
    }
    program.functions = functions;
    add_members(&mut program, helpers);
    Cow::Owned(program)
}

fn fresh_local(next: &Cell<u32>) -> LocalId {
    let id = next.get();
    next.set(id + 1);
    LocalId(id)
}

/// Adds the helpers to the types of their functions.
fn add_members(program: &mut ResolvedProgram, mut helpers: HashMap<DefId, Vec<DefId>>) {
    let classes = program.classes.iter_mut().map(|c| (c.id, &mut c.functions));
    let datatypes = (program.datatypes.iter_mut()).map(|d| (d.id, &mut d.functions));
    let traits = program.traits.iter_mut().map(|t| (t.id, &mut t.functions));
    let newtypes = (program.newtypes.iter_mut()).map(|n| (n.id, &mut n.functions));
    for (owner, functions) in classes.chain(datatypes).chain(traits).chain(newtypes) {
        functions.extend(helpers.remove(&owner).into_iter().flatten());
    }
}

fn accumulator_var(
    name: &str,
    next_local_id: &Cell<u32>,
    ty: &Ty,
    span: bayleaf_core::Span,
) -> VarDeclHir {
    VarDeclHir {
        id: fresh_local(next_local_id),
        name: name.to_owned(),
        ty: ty.clone(),
        is_ghost: false,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span,
    }
}

fn local(v: &VarDeclHir) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::Local(v.id, v.name.clone()),
        ty: v.ty.clone(),
        span: v.span,
    }
}

/// The body of the function: it calls the helper with the neutral value of the accumulator.
fn first_call(
    function: &FunctionHir,
    helper: &FunctionHir,
    accumulator: Accumulator,
    span: bayleaf_core::Span,
) -> TypedExpr {
    let mut args: Vec<TypedExpr> = function.params.iter().map(local).collect();
    args.push(TypedExpr {
        kind: neutral_value(function.return_ty.unwrap_subset_base(), accumulator),
        ty: function.return_ty.clone(),
        span,
    });
    let receiver = function.this_param.as_ref().map(|this| {
        Box::new(TypedExpr {
            kind: TypedExprKind::This,
            ty: this.ty.clone(),
            span,
        })
    });
    let type_args = (function.type_params.iter())
        .map(|tp| Ty::TypeParam {
            id: tp.id,
            name: tp.name.clone(),
        })
        .collect();
    TypedExpr {
        kind: TypedExprKind::FunctionCall {
            at_label: None,
            func: helper.id,
            owner_args: Vec::new(),
            type_args,
            receiver,
            prefix_k: None,
            args,
        },
        ty: function.return_ty.clone(),
        span,
    }
}

fn numeric_base(ty: &Ty) -> &Ty {
    match ty {
        Ty::Subset { base, .. } | Ty::Newtype { base, .. } => numeric_base(base),
        other => other,
    }
}

fn neutral_value(ty: &Ty, accumulator: Accumulator) -> TypedExprKind {
    let number = if accumulator == Accumulator::Mul {
        "1"
    } else {
        "0"
    };
    match numeric_base(ty) {
        Ty::Real => TypedExprKind::RealLit(format!("{number}.0")),
        Ty::Seq(_) => TypedExprKind::SeqDisplay(Vec::new()),
        Ty::Set(_) => TypedExprKind::SetDisplay {
            is_iset: false,
            elems: Vec::new(),
        },
        Ty::ISet(_) => TypedExprKind::SetDisplay {
            is_iset: true,
            elems: Vec::new(),
        },
        Ty::MultiSet(_) => TypedExprKind::MultiSetDisplay(Vec::new()),
        _ => TypedExprKind::IntLit(number.to_owned()),
    }
}

/// Whether a statement such as `assert` stands before a tail call. The targets do not look there.
fn has_statement_in_tail(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::StmtExpr { .. } => true,
        TypedExprKind::Let { body, .. } => has_statement_in_tail(body),
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => has_statement_in_tail(then_branch) || has_statement_in_tail(else_branch),
        TypedExprKind::Match { cases, .. } => cases.iter().any(|c| has_statement_in_tail(&c.body)),
        _ => false,
    }
}

/// Dafny's `CheckTailRecursiveExpr`.
struct Analysis<'a> {
    function: &'a FunctionHir,
}

impl Analysis<'_> {
    fn is_self_call(&self, expr: &TypedExpr) -> bool {
        matches!(&expr.kind, TypedExprKind::FunctionCall { func, .. } if *func == self.function.id)
    }

    fn no_call(&self, expr: &TypedExpr) -> Status {
        if self.has_call(expr) {
            Status::NotTail
        } else {
            Status::Trivial
        }
    }

    fn has_call(&self, expr: &TypedExpr) -> bool {
        if self.is_self_call(expr) {
            return true;
        }
        let mut found = false;
        for_each_child(expr, &mut |child| found |= self.has_call(child));
        found
    }

    fn status(&self, expr: &TypedExpr, may_accumulate: bool) -> Status {
        match &expr.kind {
            TypedExprKind::FunctionCall { receiver, args, .. } if self.is_self_call(expr) => {
                let params = self.function.params.iter();
                let compiled = args.iter().zip(params).filter(|(_, p)| !p.is_ghost);
                compiled
                    .map(|(a, _)| a)
                    .chain(receiver.as_deref())
                    .fold(Status::Tail, |s, a| s.or(self.no_call(a)))
            }
            TypedExprKind::StmtExpr { expr, .. } => self.status(expr, may_accumulate),
            TypedExprKind::Let {
                is_ghost,
                vars,
                rhs,
                body,
                ..
            } => {
                let is_compiled = !is_ghost && vars.iter().any(|v| !v.is_ghost);
                let rhs = rhs.iter().filter(|_| is_compiled);
                rhs.fold(self.status(body, may_accumulate), |s, e| {
                    s.or(self.no_call(e))
                })
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => self
                .no_call(cond)
                .or(self.status(then_branch, may_accumulate))
                .or(self.status(else_branch, may_accumulate)),
            TypedExprKind::Match { scrutinee, cases } => {
                cases.iter().fold(self.no_call(scrutinee), |s, c| {
                    s.or(self.status(&c.body, may_accumulate))
                })
            }
            TypedExprKind::Binary { op, left, right } if may_accumulate => {
                match self.accumulation(*op, left, right) {
                    Some((accumulator, _)) => Status::Accumulates(accumulator),
                    None => self.no_call(expr),
                }
            }
            _ => self.no_call(expr),
        }
    }

    /// The accumulator for `left op right`, and the operand with the recursive call.
    fn accumulation(
        &self,
        op: BinOp,
        left: &TypedExpr,
        right: &TypedExpr,
    ) -> Option<(Accumulator, Operand)> {
        let result = numeric_base(&self.function.return_ty);
        if matches!(result, Ty::BitVec(_) | Ty::Char) {
            return None;
        }
        let operand = match self.status(left, false) {
            Status::Trivial if self.status(right, false) == Status::Tail => Operand::Right,
            Status::Tail if !self.has_call(right) => Operand::Left,
            _ => return None,
        };
        let is_set = |ty: &Ty| matches!(ty, Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_));
        let is_number = |ty: &Ty| matches!(ty, Ty::Int | Ty::Nat | Ty::Real | Ty::Ordinal);
        let accumulator = match (op, numeric_base(&left.ty)) {
            (BinOp::Add, ty) if is_number(ty) => Accumulator::Add,
            (BinOp::Add, ty) if is_set(ty) => Accumulator::Union,
            (BinOp::Add, Ty::Seq(_)) if operand == Operand::Left => Accumulator::ConcatRight,
            (BinOp::Add, Ty::Seq(_)) => Accumulator::ConcatLeft,
            (BinOp::Mul, Ty::Int | Ty::Nat | Ty::Real) => Accumulator::Mul,
            (BinOp::Sub, ty) if is_number(ty) && operand == Operand::Left => Accumulator::Sub,
            (BinOp::Sub, ty) if is_set(ty) && operand == Operand::Left => Accumulator::Difference,
            _ => return None,
        };
        Some((accumulator, operand))
    }
}

struct Rewrite<'a> {
    function: &'a FunctionHir,
    accumulator: Option<Accumulator>,
    /// The function that the tail calls name.
    helper: DefId,
    next_local_id: &'a Cell<u32>,
}

impl Rewrite<'_> {
    /// Changes an expression in tail position. `acc` is the value of the accumulator there.
    fn expr(&self, expr: &TypedExpr, acc: Option<&TypedExpr>) -> TypedExpr {
        let analysis = Analysis {
            function: self.function,
        };
        let kind = match &expr.kind {
            TypedExprKind::FunctionCall {
                type_args,
                receiver,
                prefix_k,
                args,
                ..
            } if analysis.is_self_call(expr) => {
                let call = |acc: Option<&TypedExpr>| TypedExprKind::FunctionCall {
                    at_label: None,
                    func: self.helper,
                    owner_args: Vec::new(),
                    type_args: type_args.clone(),
                    receiver: receiver.clone(),
                    prefix_k: prefix_k.clone(),
                    args: args.iter().chain(acc).cloned().collect(),
                };
                match acc {
                    // Dafny calculates the new accumulator before the receiver and the arguments.
                    Some(acc) if !matches!(acc.kind, TypedExprKind::Local(..)) => {
                        let var = accumulator_var("_next", self.next_local_id, &acc.ty, acc.span);
                        let body = TypedExpr {
                            kind: call(Some(&local(&var))),
                            ty: expr.ty.clone(),
                            span: expr.span,
                        };
                        TypedExprKind::Let {
                            is_ghost: false,
                            vars: vec![var],
                            is_such_that: false,
                            rhs: vec![acc.clone()],
                            body: Box::new(body),
                        }
                    }
                    _ => call(acc),
                }
            }
            TypedExprKind::StmtExpr { expr, .. } => return self.expr(expr, acc),
            TypedExprKind::Let {
                is_ghost,
                vars,
                is_such_that,
                rhs,
                body,
            } => TypedExprKind::Let {
                is_ghost: *is_ghost,
                vars: vars.clone(),
                is_such_that: *is_such_that,
                rhs: rhs.clone(),
                body: Box::new(self.expr(body, acc)),
            },
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => TypedExprKind::If {
                cond: cond.clone(),
                then_branch: Box::new(self.expr(then_branch, acc)),
                else_branch: Box::new(self.expr(else_branch, acc)),
            },
            TypedExprKind::Match { scrutinee, cases } => {
                let mut cases = cases.clone();
                for case in &mut cases {
                    case.body = self.expr(&case.body, acc);
                }
                TypedExprKind::Match {
                    scrutinee: scrutinee.clone(),
                    cases,
                }
            }
            kind => return self.other(expr, kind, acc),
        };
        TypedExpr {
            kind,
            ty: expr.ty.clone(),
            span: expr.span,
        }
    }

    fn other(&self, expr: &TypedExpr, kind: &TypedExprKind, acc: Option<&TypedExpr>) -> TypedExpr {
        let (Some(accumulator), Some(acc)) = (self.accumulator, acc) else {
            return expr.clone();
        };
        let analysis = Analysis {
            function: self.function,
        };
        let binary = |op, left: &TypedExpr, right: &TypedExpr| TypedExpr {
            kind: TypedExprKind::Binary {
                op,
                left: Box::new(left.clone()),
                right: Box::new(right.clone()),
            },
            ty: self.function.return_ty.clone(),
            span: expr.span,
        };
        if let TypedExprKind::Binary { op, left, right } = kind {
            let join = if accumulator == Accumulator::Mul {
                BinOp::Mul
            } else {
                BinOp::Add
            };
            match analysis.accumulation(*op, left, right) {
                Some((_, Operand::Right)) => {
                    return self.expr(right, Some(&binary(join, acc, left)));
                }
                Some((_, Operand::Left)) => {
                    return self.expr(left, Some(&binary(join, right, acc)));
                }
                None => {}
            }
        }
        match accumulator {
            Accumulator::ConcatLeft => binary(BinOp::Add, acc, expr),
            Accumulator::Add | Accumulator::Union | Accumulator::ConcatRight => {
                binary(BinOp::Add, expr, acc)
            }
            Accumulator::Sub | Accumulator::Difference => binary(BinOp::Sub, expr, acc),
            Accumulator::Mul => binary(BinOp::Mul, expr, acc),
        }
    }
}
