//! Types that Dafny infers from all uses of a variable or type parameter.
//!
//! The other passes give a local variable the type of its first value. Dafny collects constraints
//! first: in the old type system the variable gets a type for all values, and each use must agree
//! with it. In the new one a member selection or a use as a class fixes the type before that.

use std::collections::{HashMap, HashSet};

use bayleaf_core::{Diagnostic, Span};
use bayleaf_syntax::{ArrowKind, BinOp, BlockStmt, Expr, MethodKind, TypeVariance, UnOp};

use crate::model::datatypes::without_constraints;
use crate::model::hir::{
    ResolvedProgram, TypeParamHir, TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind,
    TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use crate::model::scope::{FinalLocal, LocalBinding, LocalScope, ResolverCtx};
pub use crate::model::types::deep_base_type;
use crate::model::types::{DefId, LocalId, Ty};
use crate::model::unify::UnifierCheckpoint;
use crate::model::visitor::{HirVisitor, walk_assign_lhs, walk_expr, walk_stmt};
use crate::passes::expr_resolve::{
    apply_mod_opaque_substs, is_assignable_subtype, is_assignable_subtype_opts, is_value_trait,
    join_types, more_general_arrow, needs_expected_context, owner_type_param_ids, resolve_expr,
    resolve_failed_ty,
};
use crate::passes::first_operands::FirstOperands;
use crate::passes::mismatch::{Callee, has_other_arguments, report_value, resolve_value, retarget};
use crate::passes::pretype::{implements_trait, type_param_mapping};
use crate::passes::stmt_resolve::resolve_block;

/// How often a body is resolved again before the last result is taken.
const MAX_ROUNDS: usize = 4;

/// The state that the resolution of an expression or a body changes.
pub struct Snapshot {
    unifier: UnifierCheckpoint,
    pub diagnostics: usize,
    mismatches: usize,
    warnings: usize,
    clause_warnings: usize,
    induction_warnings: usize,
    pattern_errors: usize,
    deferred_members: usize,
    deferred_in_bounds: usize,
    deferred_operands: usize,
    casts: usize,
    next_local_id: u32,
}

impl Snapshot {
    pub fn take(ctx: &mut ResolverCtx) -> Self {
        Self {
            unifier: ctx.unifier.checkpoint(),
            diagnostics: ctx.diagnostics.len(),
            mismatches: ctx.mismatches.len(),
            warnings: ctx.warnings.len(),
            clause_warnings: ctx.clause_warnings.len(),
            induction_warnings: ctx.induction_warnings.len(),
            pattern_errors: ctx.pattern_errors.len(),
            deferred_members: ctx.deferred_members.len(),
            deferred_in_bounds: ctx.deferred_in_bounds.len(),
            deferred_operands: ctx.deferred_operands.len(),
            casts: ctx.casts.len(),
            next_local_id: ctx.next_local_id(),
        }
    }

    pub fn restore(self, ctx: &mut ResolverCtx) {
        ctx.unifier.rollback(self.unifier);
        ctx.diagnostics.truncate(self.diagnostics);
        ctx.mismatches.truncate(self.mismatches);
        ctx.warnings.truncate(self.warnings);
        ctx.clause_warnings.truncate(self.clause_warnings);
        ctx.induction_warnings.truncate(self.induction_warnings);
        ctx.pattern_errors.truncate(self.pattern_errors);
        // The next attempt uses the numbers of these variables again.
        let cur_next = ctx.next_local_id();
        if self.next_local_id < cur_next {
            let mut used_open = ctx.used_open_vars.borrow_mut();
            for i in self.next_local_id..cur_next {
                let id = LocalId(i);
                ctx.inferred_locals.remove(&id);
                ctx.open_vars.remove(&id);
                used_open.remove(&id);
                ctx.typed_locals.remove(&id);
                ctx.kept_vars.remove(&id);
                ctx.array_elements.remove(&id);
            }
        }
        ctx.deferred_members.truncate(self.deferred_members);
        ctx.deferred_in_bounds.truncate(self.deferred_in_bounds);
        ctx.deferred_operands.truncate(self.deferred_operands);
        ctx.casts.truncate(self.casts);
        ctx.set_next_local_id(self.next_local_id);
    }

    pub fn keep(self, ctx: &mut ResolverCtx) {
        ctx.unifier.commit(self.unifier);
    }
}

/// Resolves a method body. When a local variable gets a wider type than that of its first value,
/// the body is resolved again with the final type at the declaration.
pub fn resolve_body(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    block: &BlockStmt,
) -> Vec<TypedStmt> {
    let start = scope.clone();
    let mut final_locals = HashMap::new();
    let mut subset_vars = HashSet::new();
    let mut object_types = HashMap::new();
    for round in 0.. {
        let snapshot = Snapshot::take(ctx);
        let body = resolve_block(ctx, scope, block);
        let mut next = final_types(ctx, scope, &body, &final_locals);
        let next_vars = find_subset_vars(ctx, scope, &body, &subset_vars, &mut next);
        if round == MAX_ROUNDS || next == final_locals && next_vars == subset_vars {
            snapshot.keep(ctx);
            return body;
        }
        snapshot.restore(ctx);
        for first in (scope.open_objects.iter()).filter_map(|id| scope.first_types.get(id)) {
            if let Some(known) = next.get(&first.name) {
                object_types.insert(first.name, known.ty.clone());
            }
        }
        final_locals = next;
        subset_vars = next_vars;
        *scope = start.clone();
        scope.final_locals.clone_from(&final_locals);
        scope.object_types.clone_from(&object_types);
        scope.subset_vars.clone_from(&subset_vars);
    }
    Vec::new()
}

/// Records a bound variable without a declared type.
pub fn declare_open_var(ctx: &mut ResolverCtx, scope: &LocalScope, id: LocalId, name: Span) {
    if !scope.subset_vars.contains(&name) {
        ctx.open_vars.insert(id, name);
    }
}

/// Finds the types that the uses of bound variables give them in the old type system.
///
/// - A variable that is a value for one declared subset type, such as an argument for `n: nat`, has
///   that type. The result has the names of these variables.
/// - Any other variable has the base type. It goes to `locals` if the body assigns to it.
///
/// A local variable that starts with a number gets a subset type only from its values, and not from
/// its uses, except as an element of a display. Without such a value, it goes to `locals` with the
/// base type.
fn find_subset_vars(
    ctx: &ResolverCtx,
    scope: &LocalScope,
    body: &[TypedStmt],
    known: &HashSet<Span>,
    locals: &mut HashMap<Span, FinalLocal>,
) -> HashSet<Span> {
    let mut result = known.clone();
    let numbers: Vec<_> = (scope.first_types.iter())
        .filter(|(_, first)| first.is_number && !ctx.type_system_refresh)
        .collect();
    if ctx.open_vars.is_empty() && numbers.is_empty() && ctx.inferred_locals.is_empty() {
        return result;
    }
    let mut finder = SubsetUses {
        ctx,
        returns: &scope.return_vars,
        used: HashMap::new(),
        assigned: HashSet::new(),
        in_display: HashSet::new(),
        given: HashMap::new(),
        such_that_vars: HashSet::new(),
        guard_vars: HashSet::new(),
    };
    for stmt in body {
        finder.visit_stmt(stmt);
    }
    let is_subset = |id: &LocalId| {
        !ctx.type_system_refresh && finder.used.get(id).is_some_and(|types| types.len() == 1)
    };
    let used = ctx.used_open_vars.borrow();
    result.extend(
        (used.iter().filter(|id| is_subset(id))).filter_map(|id| ctx.open_vars.get(id).copied()),
    );
    for id in &finder.assigned {
        if let (Some(name), Some(first)) = (ctx.open_vars.get(id), scope.first_types.get(id))
            && !is_subset(id)
            && !locals.contains_key(name)
        {
            let ty = ctx.unifier.resolve(&first.ty);
            if matches!(ty, Ty::Nat | Ty::Subset { .. }) {
                let ty = base_type(&ty);
                let is_fixed = false;
                locals.insert(*name, FinalLocal { ty, is_fixed });
            }
        }
    }
    for (id, first) in numbers {
        let ty = ctx.unifier.resolve(&first.ty);
        let is_subset = |ty: &Ty| matches!(ty, Ty::Nat | Ty::Subset { .. });
        let given: Vec<&Ty> = finder.given.get(id).into_iter().flatten().collect();
        let ty = match given[..] {
            [only] if is_subset(only) && matches!(ty, Ty::Int | Ty::Real) => only.clone(),
            _ if is_subset(&ty)
                && !finder.in_display.contains(id)
                && !given.iter().any(|ty| is_subset(ty)) =>
            {
                base_type(&ty)
            }
            _ => continue,
        };
        let is_fixed = false;
        (locals.entry(first.name)).or_insert(FinalLocal { ty, is_fixed });
    }
    if ctx.type_system_refresh {
        return result;
    }
    let mut operands = FirstOperands::new(ctx, scope);
    for stmt in body {
        operands.visit_stmt(stmt);
    }
    for (id, ty) in operands.types {
        let first = scope.first_types.get(&id);
        if first.is_some_and(|first| ctx.unifier.resolve(&first.ty) == ty) {
            continue;
        }
        let name = first.map(|first| first.name);
        if let Some(name) = name.or_else(|| ctx.open_vars.get(&id).copied()) {
            result.remove(&name);
            let is_fixed = false;
            locals.insert(name, FinalLocal { ty, is_fixed });
        }
    }
    result
}

struct SubsetUses<'a> {
    ctx: &'a ResolverCtx,
    returns: &'a [LocalBinding],
    /// The declared subset types for which a variable is a value.
    used: HashMap<LocalId, HashSet<Ty>>,
    assigned: HashSet<LocalId>,
    /// The variables that are an element of a display for a declared type.
    in_display: HashSet<LocalId>,
    /// The types of the values that are not a number, for each variable.
    given: HashMap<LocalId, HashSet<Ty>>,
    /// The variables introduced by `var x :| ...`.
    such_that_vars: HashSet<LocalId>,
    /// The guard variables lowered from `if x :| ...` or `if case x :| ...`.
    guard_vars: HashSet<LocalId>,
}

impl SubsetUses<'_> {
    fn value(&mut self, value: &TypedExpr, want: &Ty) {
        let want = self.ctx.unifier.resolve(want);
        match (&value.kind, &want) {
            (TypedExprKind::Local(id, _), Ty::Nat | Ty::Subset { .. }) => {
                self.used.entry(*id).or_default().insert(want);
            }
            (TypedExprKind::SeqDisplay(elems), Ty::Seq(elem))
            | (TypedExprKind::SetDisplay { elems, .. }, Ty::Set(elem) | Ty::ISet(elem))
            | (TypedExprKind::MultiSetDisplay(elems), Ty::MultiSet(elem)) => {
                for value in elems {
                    self.element(value, elem);
                }
            }
            (
                TypedExprKind::MapDisplay { entries, .. },
                Ty::Map(key, elem) | Ty::IMap(key, elem),
            ) => {
                for (from, to) in entries {
                    self.element(from, key);
                    self.element(to, elem);
                }
            }
            (TypedExprKind::Tuple(parts), Ty::Tuple(types)) => {
                for (value, ty) in parts.iter().zip(types) {
                    self.value(value, ty);
                }
            }
            (TypedExprKind::DatatypeCtor { args, .. }, Ty::Datatype { args: types, .. }) => {
                self.constructor(value, args, types);
            }
            _ => {}
        }
    }

    /// An element of a display for the element type `want`.
    fn element(&mut self, value: &TypedExpr, want: &Ty) {
        if let TypedExprKind::Local(id, _) = &value.kind {
            self.in_display.insert(*id);
        }
        self.value(value, want);
    }

    /// An operand of `+`, `-` or `*` for collections gives the element type of the other operand.
    fn operand(&mut self, value: &TypedExpr, other: &TypedExpr) {
        let is_display = |value: &TypedExpr| {
            matches!(
                value.kind,
                TypedExprKind::SeqDisplay(_)
                    | TypedExprKind::SetDisplay { .. }
                    | TypedExprKind::MultiSetDisplay(_)
                    | TypedExprKind::MapDisplay { .. }
            )
        };
        if is_display(value) && !is_display(other) {
            self.value(value, &other.ty);
        }
    }

    /// The arguments `args` of a datatype constructor for a type with the type arguments `types`.
    fn constructor(&mut self, value: &TypedExpr, args: &[TypedExpr], types: &[Ty]) {
        let TypedExprKind::DatatypeCtor {
            datatype, ctor_idx, ..
        } = &value.kind
        else {
            return;
        };
        let datatype = self.ctx.datatype(*datatype);
        if let Some((datatype, ctor)) = datatype.and_then(|d| Some((d, d.ctors.get(*ctor_idx)?))) {
            let mapping = type_param_mapping(&datatype.type_params, types);
            for (value, field) in args.iter().zip(&ctor.params) {
                self.value(value, &field.ty.substitute_params(&mapping));
            }
        }
    }

    fn values(&mut self, values: &[TypedExpr], params: &[VarDeclHir], mapping: &[(u32, Ty)]) {
        for (value, param) in values.iter().zip(params) {
            self.value(value, &param.ty.substitute_params(mapping));
        }
    }

    /// The type arguments at `span`, if they are in the text.
    fn written<'t>(&self, span: Span, types: &'t [Ty]) -> &'t [Ty] {
        if self.ctx.explicit_type_args.contains(&span) {
            types
        } else {
            &[]
        }
    }

    fn assigned(&mut self, lhs: &TypedAssignLhs, rhs: &TypedAssignRhs) {
        if let TypedAssignLhs::Local(id, ..) = lhs {
            self.assigned.insert(*id);
            if let TypedAssignRhs::Expr(value) = rhs
                && !uses_only(*id, value, &mut false)
            {
                let ty = settle(&part_type(self.ctx, value));
                if self.ctx.open_vars.contains_key(id) && matches!(ty, Ty::Nat | Ty::Subset { .. })
                {
                    self.used.entry(*id).or_default().insert(ty.clone());
                }
                self.given.entry(*id).or_default().insert(ty);
            }
        }
        let is_inferred =
            matches!(lhs, TypedAssignLhs::Local(id, ..) if self.ctx.inferred_locals.contains(id));
        if let TypedAssignRhs::Expr(value) = rhs
            && (!is_inferred
                || matches!(
                    value.kind,
                    TypedExprKind::SeqDisplay(_)
                        | TypedExprKind::SetDisplay { .. }
                        | TypedExprKind::MultiSetDisplay(_)
                        | TypedExprKind::MapDisplay { .. }
                ))
        {
            self.value(value, lhs.ty());
        }
    }
}

impl HirVisitor for SubsetUses<'_> {
    #[allow(clippy::too_many_lines)]
    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::FunctionCall {
                func,
                args,
                type_args,
                ..
            } => {
                if let Some(function) = self.ctx.function(*func) {
                    let types = self.written(expr.span, type_args);
                    let mapping = type_param_mapping(&function.type_params, types);
                    self.values(args, &function.params, &mapping);
                }
            }
            TypedExprKind::NewObject {
                class_id: Some(class),
                ctor_id: Some(ctor),
                args,
                type_args,
            } => {
                let ctx = self.ctx;
                let class = ctx.program.classes.iter().find(|c| c.id == *class);
                if let (Some(class), Some(ctor)) = (class, ctx.method(*ctor)) {
                    let count = class.type_params.len();
                    let types = match self.written(expr.span, type_args) {
                        [] => type_args.get(..count).unwrap_or_default(),
                        all => all,
                    };
                    let params = class.type_params.iter().chain(&ctor.type_params);
                    let mapping: Vec<_> = params.map(|p| p.id).zip(types.iter().cloned()).collect();
                    self.values(args, &ctor.params, &mapping);
                }
            }
            TypedExprKind::Apply { callee, args }
            | TypedExprKind::ArrowRequires { callee, args }
            | TypedExprKind::ArrowReads { callee, args } => {
                if let Ty::Arrow { params, .. } = self.ctx.unifier.resolve(&callee.ty) {
                    for (value, param) in args.iter().zip(&params) {
                        self.value(value, param);
                    }
                }
            }
            TypedExprKind::IndexUpdate {
                receiver,
                index,
                value,
            } => match self.ctx.unifier.resolve(&receiver.ty) {
                Ty::Seq(elem) => self.element(value, &elem),
                Ty::Map(key, elem) | Ty::IMap(key, elem) => {
                    self.element(index, &key);
                    self.element(value, &elem);
                }
                _ => {}
            },
            TypedExprKind::Index { receiver, indices } => {
                if let (Ty::Map(key, _) | Ty::IMap(key, _) | Ty::MultiSet(key), [index]) =
                    (self.ctx.unifier.resolve(&receiver.ty), indices.as_slice())
                {
                    if let TypedExprKind::Local(id, _) = &index.kind {
                        self.in_display.insert(*id);
                        if !self.ctx.open_vars.contains_key(id) || self.such_that_vars.contains(id)
                        {
                            self.value(index, &key);
                        }
                    } else {
                        self.element(index, &key);
                    }
                }
            }
            TypedExprKind::DatatypeUpdate {
                receiver,
                datatype,
                updates,
            } => {
                if let (Some(datatype), Ty::Datatype { args, .. }) = (
                    self.ctx.datatype(*datatype),
                    self.ctx.unifier.resolve(&receiver.ty),
                ) {
                    let mapping = type_param_mapping(&datatype.type_params, &args);
                    let fields = || datatype.ctors.iter().flat_map(|ctor| &ctor.params);
                    for (name, value) in updates {
                        if let Some(field) = fields().find(|f| f.name == *name) {
                            self.value(value, &field.ty.substitute_params(&mapping));
                        }
                    }
                }
            }
            TypedExprKind::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul,
                left,
                right,
            } => {
                self.operand(right, left);
                self.operand(left, right);
            }
            TypedExprKind::DatatypeCtor {
                args, type_args, ..
            } => {
                let types = self.written(expr.span, type_args);
                self.constructor(expr, args, types);
            }
            _ => {}
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::MethodCall {
                method,
                args,
                type_args,
                ..
            } => {
                if let Some(method) = self.ctx.method(*method) {
                    let types = self.written(stmt.span, type_args);
                    let mapping = type_param_mapping(&method.type_params, types);
                    self.values(args, &method.params, &mapping);
                }
            }
            TypedStmtKind::Return { values } => {
                for (value, var) in values.iter().zip(self.returns) {
                    self.value(value, &var.ty);
                }
            }
            TypedStmtKind::Assign { lhs, rhs } => {
                for (lhs, rhs) in lhs.iter().zip(rhs) {
                    self.assigned(lhs, rhs);
                }
            }
            TypedStmtKind::If {
                cond:
                    Some(TypedExpr {
                        kind: TypedExprKind::Quantifier { binders, .. },
                        ..
                    }),
                ..
            } => {
                for b in binders {
                    self.guard_vars.insert(b.id);
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (guard, _, _) in cases {
                    if let TypedExprKind::Quantifier { binders, .. } = &guard.kind {
                        for b in binders {
                            self.guard_vars.insert(b.id);
                        }
                    }
                }
            }
            TypedStmtKind::VarDecl {
                vars,
                init: Some(TypedVarInit::SuchThat { .. }),
            } => {
                for var in vars {
                    if !self.guard_vars.contains(&var.id) {
                        self.such_that_vars.insert(var.id);
                    }
                }
            }
            TypedStmtKind::VarDecl {
                vars,
                init: Some(TypedVarInit::Assign(values)),
            } => {
                for (var, value) in vars.iter().zip(values) {
                    if let TypedAssignRhs::Expr(value) = value
                        && self.ctx.typed_locals.contains(&var.id)
                    {
                        self.value(value, &var.ty);
                    }
                }
            }
            _ => {}
        }
        walk_stmt(self, stmt);
    }
}

/// The type that a variable without a declared type gets from a value.
///
/// This follows the constraints of the old type system of Dafny on type variables:
///
/// - The type of a number is flexible: it is the type of the other values of the same type variable,
///   or else `int`. The same is true for a bound variable without a declared type.
/// - Arithmetic, `if`, `match`, the results of a lambda for `seq` and `new`, and the parts of a map
///   display have the base type, unless all their parts are numbers or have an inferred type: see
///   [`Origin`].
/// - The element type of another display, and a type argument that the arguments of a call give,
///   have all values of their parts.
#[must_use]
pub fn inferred_type(ctx: &ResolverCtx, value: &TypedExpr) -> Ty {
    settle(&part_type(ctx, value))
}

/// A numeric literal supplies a lower bound on an inferred type parameter.
/// A destination subset constrains the returned value, not each argument.
/// Newtypes and bitvectors still supply the representation of a literal.
pub(super) fn call_result_hint(ctx: &ResolverCtx, result: &Ty, target: &Ty) -> Ty {
    if let Ty::Proxy(id) = ctx.unifier.resolve(result)
        && let Some(number @ (Ty::Int | Ty::Real)) = ctx.unifier.default_number(id)
        && number == base_type(target)
    {
        number
    } else {
        target.clone()
    }
}

/// The flexible type of a number, before another value or [`settle`] decides it.
const FLEXIBLE_INT: Ty = Ty::Proxy(u32::MAX);
const FLEXIBLE_REAL: Ty = Ty::Proxy(u32::MAX - 1);

fn settle(ty: &Ty) -> Ty {
    match ty {
        ty if *ty == FLEXIBLE_INT => Ty::Int,
        ty if *ty == FLEXIBLE_REAL => Ty::Real,
        _ => ty.map_children(&mut settle),
    }
}

/// Where the old type system of Dafny gets the type of a value from.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    /// Only numbers. Their type is flexible.
    Number,
    /// A type variable that keeps a subset type: the element of a collection, a type argument that
    /// the arguments give, or a variable without a declared type.
    Kept,
    /// A declaration. Another type variable gets only the base type of it.
    Declared,
}

impl Origin {
    fn all<'e>(ctx: &ResolverCtx, values: impl IntoIterator<Item = &'e TypedExpr>) -> Self {
        let mut all = Self::Number;
        for value in values {
            match Self::of(ctx, value) {
                Self::Number => {}
                Self::Kept => all = Self::Kept,
                Self::Declared => return Self::Declared,
            }
        }
        all
    }

    fn of(ctx: &ResolverCtx, value: &TypedExpr) -> Self {
        let kept_if = |is_kept: bool| if is_kept { Self::Kept } else { Self::Declared };
        match &value.kind {
            TypedExprKind::IntLit(_) | TypedExprKind::RealLit(_) => Self::Number,
            TypedExprKind::Local(id, _) if ctx.open_vars.contains_key(id) => Self::Number,
            TypedExprKind::Local(id, _) => {
                kept_if(ctx.inferred_locals.contains(id) || ctx.kept_vars.contains(id))
            }
            TypedExprKind::Index { indices, .. } => kept_if(indices.len() == 1),
            TypedExprKind::FunctionCall { func, .. } => kept_if(
                !ctx.explicit_type_args.contains(&value.span)
                    && (ctx.function(*func))
                        .is_some_and(|f| is_own_type_param(&f.type_params, &f.return_ty)),
            ),
            TypedExprKind::TupleIndex { receiver, .. } => {
                kept_if(has_inferred_type_args(ctx, receiver))
            }
            TypedExprKind::DatatypeDestructor {
                receiver,
                datatype,
                field_name,
            } => {
                let is_type_param = ctx.datatype(*datatype).is_some_and(|datatype| {
                    let mut fields = datatype.ctors.iter().flat_map(|ctor| &ctor.params);
                    let field = fields.find(|field| field.name == *field_name);
                    field.is_some_and(|f| matches!(f.ty, Ty::TypeParam { .. }))
                });
                kept_if(is_type_param && has_inferred_type_args(ctx, receiver))
            }
            TypedExprKind::Unary {
                op: UnOp::Neg,
                expr,
            }
            | TypedExprKind::Let { body: expr, .. }
            | TypedExprKind::StmtExpr { expr, .. } => Self::of(ctx, expr),
            TypedExprKind::Binary { left, right, .. } if is_arithmetic(value) => {
                Self::all(ctx, [&**left, &**right])
            }
            TypedExprKind::If {
                then_branch,
                else_branch,
                ..
            } => Self::all(ctx, [&**then_branch, &**else_branch]),
            TypedExprKind::Match { cases, .. } => Self::all(ctx, cases.iter().map(|c| &c.body)),
            TypedExprKind::Apply { callee, .. } => match &callee.kind {
                TypedExprKind::Lambda { body, .. } => Self::of(ctx, body),
                _ => Self::Declared,
            },
            _ => Self::Declared,
        }
    }
}

const fn is_arithmetic(value: &TypedExpr) -> bool {
    matches!(
        value.kind,
        TypedExprKind::Unary { op: UnOp::Neg, .. }
            | TypedExprKind::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
                ..
            }
    )
}

/// Marks the variables of `pattern` whose type is an inferred type argument of the scrutinee
/// `value`, such as `v` in `match S0(n) case S0(v) => v`.
pub fn keep_pattern_types(ctx: &mut ResolverCtx, value: &TypedExpr, pattern: &TypedPattern) {
    if ctx.type_system_refresh || !has_inferred_type_args(ctx, value) {
        return;
    }
    let variables: Vec<LocalId> = match pattern {
        TypedPattern::Tuple { elems, .. } => elems.iter().filter_map(pattern_variable).collect(),
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let ctor = (ctx.datatype(*datatype)).and_then(|datatype| datatype.ctors.get(*ctor_idx));
            let params = ctor.map_or(&[][..], |ctor| &ctor.params);
            (params.iter().zip(args))
                .filter(|(param, _)| matches!(param.ty, Ty::TypeParam { .. }))
                .filter_map(|(_, arg)| pattern_variable(arg))
                .collect()
        }
        _ => return,
    };
    ctx.kept_vars.extend(variables);
}

const fn pattern_variable(pattern: &TypedPattern) -> Option<LocalId> {
    match pattern {
        TypedPattern::Var(variable) => Some(variable.id),
        _ => None,
    }
}

/// Whether `value` has a type whose type arguments come from other values.
fn has_inferred_type_args(ctx: &ResolverCtx, value: &TypedExpr) -> bool {
    match &value.kind {
        TypedExprKind::Tuple(_) => true,
        TypedExprKind::DatatypeCtor { .. } => !ctx.explicit_type_args.contains(&value.span),
        TypedExprKind::FunctionCall { func, .. } => {
            !ctx.explicit_type_args.contains(&value.span)
                && ctx
                    .function(*func)
                    .is_some_and(|f| !f.type_params.is_empty())
        }
        TypedExprKind::Let { body, .. } | TypedExprKind::StmtExpr { expr: body, .. } => {
            has_inferred_type_args(ctx, body)
        }
        _ => false,
    }
}

/// Whether the type of `value` keeps its subset type in another type variable.
#[must_use]
pub fn has_kept_type(ctx: &ResolverCtx, value: &TypedExpr) -> bool {
    Origin::of(ctx, value) == Origin::Kept
}

/// The type of an expression whose value is one of the functions `values`.
///
/// This is an `if`, a `match`, or an element of `seq(n, _ => f)`. In the old type system, the constraints of
/// the functions do not stay, so this type is `~>`. There is no type if the values are not functions.
pub fn function_type<'e>(
    ctx: &ResolverCtx,
    values: impl IntoIterator<Item = &'e TypedExpr>,
) -> Option<Ty> {
    let mut chosen: Option<(Origin, ArrowKind, Vec<Ty>, Ty)> = None;
    for value in values {
        let Ty::Arrow { kind, params, ret } = ctx.unifier.resolve(&value.ty) else {
            return None;
        };
        let origin = Origin::of(ctx, value);
        chosen = Some(match chosen {
            None => (origin, kind, params, *ret),
            Some((first, first_kind, first_params, first_ret)) => {
                if first_params.len() != params.len() {
                    return None;
                }
                let kind = more_general_arrow(first_kind, kind);
                let joined = join_references(&ctx.program, false, &first_ret, &ret);
                if first == Origin::Kept && origin != Origin::Kept {
                    (origin, kind, params, joined.unwrap_or(*ret))
                } else {
                    (first, kind, first_params, joined.unwrap_or(first_ret))
                }
            }
        });
    }
    let (origin, kind, params, ret) = chosen.filter(|_| !ctx.type_system_refresh)?;
    let ty = Ty::Arrow {
        kind,
        params,
        ret: Box::new(ret),
    };
    Some(if origin == Origin::Kept {
        ty
    } else {
        ctx.has_reading_functions.set(true);
        base_function_type(&ty)
    })
}

/// Whether a part of the type is a subset type, a reference type or a function type.
fn has_constraint(ty: &Ty) -> bool {
    let mut found =
        is_reference(ty) || matches!(ty, Ty::Nat | Ty::Subset { .. } | Ty::Arrow { .. });
    ty.for_each_child(&mut |child| found |= has_constraint(child));
    found
}

/// The type `~>` with the base types of the parameters and of the result. The parameters keep their
/// constraints if the type of the result has none.
pub(crate) fn base_function_type(ty: &Ty) -> Ty {
    fn base(ty: &Ty) -> Ty {
        match ty {
            Ty::Arrow { .. } => base_function_type(ty),
            ty if is_reference(ty) => with_nullable(ty, true),
            _ => scalar_base_type(ty),
        }
    }
    let Ty::Arrow { params, ret, .. } = ty else {
        return ty.clone();
    };
    let can_change = has_constraint(ret);
    let param = |ty: &Ty| match ty {
        Ty::Arrow { params, ret, .. } if !can_change => Ty::Arrow {
            kind: ArrowKind::Total,
            params: params.clone(),
            ret: ret.clone(),
        },
        _ if can_change => base(ty),
        _ => ty.clone(),
    };
    Ty::Arrow {
        kind: ArrowKind::Total,
        params: params.iter().map(param).collect(),
        ret: Box::new(base(ret)),
    }
}

fn kept_or_base<'e>(
    ctx: &ResolverCtx,
    joined: Ty,
    values: impl IntoIterator<Item = &'e TypedExpr>,
) -> Ty {
    // The new type system does not go to the base type here.
    if ctx.type_system_refresh
        || !matches!(joined, Ty::Nat | Ty::Subset { .. })
        || Origin::all(ctx, values) == Origin::Kept
    {
        joined
    } else {
        scalar_base_type(&joined)
    }
}

/// The type of the results of `f` in `seq(n, f)` and `new [n](f)`, if this type is not written.
fn result_type(ctx: &ResolverCtx, function: &TypedExpr) -> Option<Ty> {
    if let TypedExprKind::Lambda { body, .. } = &function.kind {
        let base = || kept_or_base(ctx, part_type(ctx, body), [&**body]);
        return Some(function_type(ctx, [&**body]).unwrap_or_else(base));
    }
    match ctx.unifier.resolve(&function.ty) {
        Ty::Arrow { ret, .. } => Some(scalar_base_type(&ret)),
        _ => None,
    }
}

/// Records the element type of an array in a new variable. See [`ResolverCtx::array_elements`].
pub fn note_array(ctx: &mut ResolverCtx, id: LocalId, value: &TypedExpr) {
    if ctx.type_system_refresh {
        return;
    }
    let elem = match &value.kind {
        TypedExprKind::NewArray {
            elem_ty,
            init: Some(init),
            ..
        } if !ctx.explicit_type_args.contains(&value.span) => {
            let found = match &init.kind {
                TypedExprKind::SeqDisplay(_) => element_of(&part_type(ctx, init)).cloned(),
                _ => result_type(ctx, init),
            };
            let current = ctx.unifier.resolve(elem_ty);
            found.map(|ty| settle(&ty)).filter(|ty| {
                *ty != current && without_constraints(ty) == without_constraints(&current)
            })
        }
        _ => array_element(ctx, value),
    };
    if let Some(elem) = elem {
        ctx.array_elements.insert(id, elem);
    }
}

/// The type of arithmetic with values that all are numbers or have an inferred type.
fn arithmetic_type(ctx: &ResolverCtx, value: &TypedExpr, ty: &Ty) -> Ty {
    match &value.kind {
        TypedExprKind::Unary { expr, .. } if is_arithmetic(value) => arithmetic_type(ctx, expr, ty),
        TypedExprKind::Binary { left, right, .. } if is_arithmetic(value) => {
            let parts = [&**left, &**right].map(|part| arithmetic_type(ctx, part, ty));
            common_type(ctx, ty, parts)
        }
        _ => part_type(ctx, value),
    }
}

/// The type of `value` as in [`inferred_type`], with flexible types in it.
fn part_type(ctx: &ResolverCtx, value: &TypedExpr) -> Ty {
    let ty = ctx.unifier.resolve(&value.ty);
    let plain = widest_type(&ty);
    let found = match flexible_number(value, &ty) {
        Some(flexible) => flexible,
        None if !ctx.type_system_refresh && value.is_null_display() => return ty,
        // No constraint can go away. Arithmetic on elements of a collection can have one.
        None if ty == plain && (ctx.type_system_refresh || !can_have_constraint(&ty)) => return ty,
        None => part_type_of_kind(ctx, value, &ty),
    };
    if widest_type(&settle(&found)) == plain {
        found
    } else {
        ty
    }
}

/// The type of `value`, a part of a value where the type `ty` is expected. The literal `null` alone
/// does not know its class.
fn part_type_in(ctx: &ResolverCtx, value: &TypedExpr, ty: &Ty) -> Ty {
    if matches!(value.kind, TypedExprKind::Null) && is_reference(ty) {
        with_nullable(ty, true)
    } else {
        part_type(ctx, value)
    }
}

/// The type without the constraints that a value of a wider type can violate. The type `C` is a
/// subset type of `C?` with such a constraint.
fn widest_type(ty: &Ty) -> Ty {
    fn nullable(ty: &Ty) -> Ty {
        with_nullable(&ty.map_children(&mut nullable), true)
    }
    nullable(&without_constraints(ty))
}

/// True if a value of type `ty` has a reference that is not null.
fn has_non_null(ty: &Ty) -> bool {
    let mut found = is_reference(ty) && !is_nullable(ty);
    ty.for_each_child(&mut |child| found = found || has_non_null(child));
    found
}

/// `ty` with a `?` at each reference that has one in `other`. The type arguments of a class are not
/// variant, so they stay as they are.
fn with_nulls_of(ty: &Ty, other: &Ty) -> Ty {
    if is_reference(ty) && is_reference(other) {
        return if is_nullable(other) {
            with_nullable(ty, true)
        } else {
            ty.clone()
        };
    }
    if std::mem::discriminant(ty) != std::mem::discriminant(other) {
        return ty.clone();
    }
    let mut others = Vec::new();
    other.for_each_child(&mut |child| others.push(child.clone()));
    let mut others = others.iter();
    ty.map_children(&mut |child| {
        others
            .next()
            .map_or_else(|| child.clone(), |other| with_nulls_of(child, other))
    })
}

/// The common type of two parts of one value. Unlike in two values of one variable, the first tuple
/// does not decide the type.
fn join_parts(ctx: &ResolverCtx, a: &Ty, b: &Ty) -> Option<Ty> {
    match (a, b) {
        (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => {
            let parts = a.iter().zip(b).map(|(a, b)| join_parts(ctx, a, b));
            parts.collect::<Option<_>>().map(Ty::Tuple)
        }
        _ => join_types(&ctx.program, ctx.type_system_refresh, a, b),
    }
}

/// Gives a display the common type of its elements where that is wider than the type of the first
/// element or the expected type. A number without variables has the type of the other elements.
pub fn join_display_elements(ctx: &ResolverCtx, display: &mut TypedExpr) {
    fn join<'e>(
        ctx: &ResolverCtx,
        ty: &Ty,
        elems: impl Iterator<Item = &'e TypedExpr>,
        allows_arrow: bool,
    ) -> Option<Ty> {
        // The type of a number can still be open.
        let is_open = |ty: &Ty| matches!(ty, Ty::Error) || has_proxy(ty);
        let ty = &resolve_failed_ty(&ctx.unifier, ty);
        // The values themselves have the check for a function inside another value.
        if is_reference(ty) || is_open(ty) || !allows_arrow && mentions_arrow(ty) {
            return None;
        }
        let mut joined: Option<Ty> = None;
        for elem in elems {
            let own = ctx.unifier.resolve(&elem.ty);
            if flexible_number(elem, &own).is_some() {
                continue;
            }
            let own = match own {
                // The context gives such a type to a new value.
                Ty::Subset { .. } if is_new_collection(elem) => own.unwrap_subset_base().clone(),
                _ => resolve_failed_ty(&ctx.unifier, &settle(&part_type(ctx, elem))),
            };
            if is_open(&own) {
                return None;
            }
            joined = Some(match joined {
                None => own,
                Some(joined) => {
                    // A display has to admit the read effects and preconditions of
                    // each function, even when the first element fixes its signature.
                    let mut wider = join_parts(ctx, &joined, &own)?;
                    if let (Ty::Arrow { kind, .. }, Ty::Arrow { kind: next, .. }) =
                        (&mut wider, &own)
                    {
                        *kind = more_general_arrow(*kind, *next);
                    }
                    with_nulls_of(&wider, &own)
                }
            });
        }
        let joined = joined?;
        if let (
            Ty::Arrow { params, ret, kind },
            Ty::Arrow {
                params: own_params,
                ret: own_ret,
                kind: own_kind,
            },
        ) = (ty, &joined)
        {
            let fits = params == own_params
                && ret == own_ret
                && matches!(
                    (own_kind, kind),
                    (ArrowKind::Pure, _)
                        | (ArrowKind::Partial, ArrowKind::Partial)
                        | (_, ArrowKind::Total)
                );
            return (!fits).then_some(joined);
        }
        let both = join_parts(ctx, ty, &joined)?;
        (both != *ty).then_some(joined)
    }

    let ty = ctx.unifier.resolve(&display.ty);
    let wider = match (&display.kind, &ty) {
        (
            TypedExprKind::SeqDisplay(elems)
            | TypedExprKind::SetDisplay { elems, .. }
            | TypedExprKind::MultiSetDisplay(elems),
            Ty::Seq(elem) | Ty::Set(elem) | Ty::ISet(elem) | Ty::MultiSet(elem),
        ) => join(
            ctx,
            elem,
            elems.iter(),
            !matches!(ty, Ty::MultiSet(_)) && matches!(**elem, Ty::Arrow { .. }),
        )
        .map(|elem| with_element(&ty, elem)),
        (TypedExprKind::MapDisplay { entries, .. }, Ty::Map(key, value) | Ty::IMap(key, value)) => {
            // Keys and values infer their own types independently. A column
            // consisting solely of integer literals has no nat-valued peer
            // to constrain it. Check the resulting map against the target.
            let column = |ty: &Ty, project: fn(&(TypedExpr, TypedExpr)) -> &TypedExpr| {
                let mut values = entries.iter().map(project);
                if ty == &Ty::Nat
                    && !entries.is_empty()
                    && values.all(|item| {
                        flexible_number(item, &ctx.unifier.resolve(&item.ty)) == Some(FLEXIBLE_INT)
                    })
                {
                    return Some(Ty::Int);
                }
                join(ctx, ty, entries.iter().map(project), false)
            };
            let wider_key = column(key, |(k, _)| k);
            let wider_value = column(value, |(_, v)| v);
            (wider_key.is_some() || wider_value.is_some()).then(|| {
                let key = wider_key.unwrap_or_else(|| (**key).clone());
                let value = wider_value.unwrap_or_else(|| (**value).clone());
                with_entry(&ty, key, value)
            })
        }
        _ => None,
    };
    if let Some(wider) = wider {
        display.ty = wider;
    }
}

/// A text or a display, whose own type has no constraint.
const fn is_new_collection(value: &TypedExpr) -> bool {
    matches!(
        value.kind,
        TypedExprKind::StringLit(..)
            | TypedExprKind::SeqDisplay(_)
            | TypedExprKind::SetDisplay { .. }
            | TypedExprKind::MultiSetDisplay(_)
            | TypedExprKind::MapDisplay { .. }
    )
}

fn mentions_arrow(ty: &Ty) -> bool {
    let mut found = matches!(ty, Ty::Arrow { .. });
    ty.for_each_child(&mut |child| found = found || mentions_arrow(child));
    found
}

fn has_proxy(ty: &Ty) -> bool {
    let mut ids = HashSet::new();
    ty.collect_proxy_ids(&mut ids);
    !ids.is_empty()
}

/// Gives a composite expression, and the type arguments of a call, the types with `?` that follow
/// from its parts. The first branch or argument alone must not decide that a value is not null.
pub fn keep_nulls(ctx: &ResolverCtx, value: &mut TypedExpr) {
    let is_composite = matches!(
        value.kind,
        TypedExprKind::Null
            | TypedExprKind::If { .. }
            | TypedExprKind::Match { .. }
            | TypedExprKind::Let { .. }
            | TypedExprKind::StmtExpr { .. }
            | TypedExprKind::Tuple(_)
            | TypedExprKind::TupleIndex { .. }
            | TypedExprKind::SeqDisplay(_)
            | TypedExprKind::SetDisplay { .. }
            | TypedExprKind::MultiSetDisplay(_)
            | TypedExprKind::MapDisplay { .. }
            | TypedExprKind::SetComprehension { .. }
            | TypedExprKind::Index { .. }
            | TypedExprKind::Binary { .. }
            | TypedExprKind::FunctionCall { .. }
            | TypedExprKind::DatatypeCtor { .. }
            | TypedExprKind::DatatypeDestructor { .. }
    );
    let ty = ctx.unifier.resolve(&value.ty);
    let mentions_args = matches!(
        &value.kind,
        TypedExprKind::FunctionCall { type_args, .. } if !type_args.is_empty()
    );
    if !is_composite || !(has_non_null(&ty) || mentions_args) {
        return;
    }
    let given = match &value.kind {
        TypedExprKind::FunctionCall {
            func,
            type_args,
            args,
            ..
        } if !ctx.explicit_type_args.contains(&value.span) => ctx.function(*func).map(|function| {
            let formals = function.params.iter().map(|param| &param.ty);
            type_arguments(ctx, &function.type_params, type_args, formals, args)
        }),
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            type_args,
            args,
        } if !ctx.explicit_type_args.contains(&value.span) => {
            ctx.datatype(*datatype).and_then(|datatype| {
                let formals = datatype.ctors.get(*ctor_idx)?.params.iter();
                let formals = formals.map(|param| &param.ty);
                Some(type_arguments(
                    ctx,
                    &datatype.type_params,
                    type_args,
                    formals,
                    args,
                ))
            })
        }
        _ => None,
    };
    if has_non_null(&ty) {
        let widened = with_nulls_of(&ty, &inferred_type(ctx, value));
        if widened != ty {
            value.ty = widened;
        }
    }
    if let Some(given) = given
        && let TypedExprKind::FunctionCall { type_args, .. }
        | TypedExprKind::DatatypeCtor { type_args, .. } = &mut value.kind
    {
        for (own, (_, given)) in type_args.iter_mut().zip(&given) {
            let current = ctx.unifier.resolve(own);
            let widened = with_nulls_of(&current, given);
            if widened != current {
                *own = widened;
            }
        }
    }
}

/// Whether there can be a subset type with this base type in an inferred type.
fn can_have_constraint(ty: &Ty) -> bool {
    let mut found = matches!(ty, Ty::Int | Ty::Real | Ty::BitVec(_) | Ty::Newtype { .. });
    if !found {
        ty.for_each_child(&mut |child| found |= can_have_constraint(child));
    }
    found
}

/// The flexible type of a number without variables, such as `-1` or `1 - 2`.
pub(super) fn flexible_number(value: &TypedExpr, ty: &Ty) -> Option<Ty> {
    fn is_number(value: &TypedExpr) -> bool {
        match &value.kind {
            TypedExprKind::IntLit(_) | TypedExprKind::RealLit(_) => true,
            TypedExprKind::Unary {
                op: UnOp::Neg,
                expr,
            } => is_number(expr),
            TypedExprKind::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
                left,
                right,
            } => is_number(left) && is_number(right),
            _ => false,
        }
    }
    match base_type(ty) {
        Ty::Int if is_number(value) => Some(FLEXIBLE_INT),
        Ty::Real if is_number(value) => Some(FLEXIBLE_REAL),
        _ => None,
    }
}

#[allow(clippy::too_many_lines)]
fn part_type_of_kind(ctx: &ResolverCtx, value: &TypedExpr, ty: &Ty) -> Ty {
    let part = |value: &TypedExpr| part_type(ctx, value);
    let join = |values: Vec<Ty>| common_type(ctx, ty, values);
    match &value.kind {
        TypedExprKind::Null => with_nullable(ty, true),
        TypedExprKind::Local(id, _) => variable_type(ctx, *id, ty),
        TypedExprKind::Binary { op, left, right }
            if element_of(ty).is_some()
                || (*op == BinOp::Add && matches!(ty, Ty::Map(..) | Ty::IMap(..))) =>
        {
            if *op == BinOp::Sub
                && matches!(
                    ty.unwrap_subset_base(),
                    Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_)
                )
            {
                part(left)
            } else {
                join(vec![part(left), part(right)])
            }
        }
        // A legacy negation shares the operand's type. Unlike a binary
        // operation, it does not introduce a fresh type variable.
        TypedExprKind::Unary { op: UnOp::Neg, .. } if !ctx.type_system_refresh => ty.clone(),
        _ if is_arithmetic(value) && !ctx.type_system_refresh && has_kept_type(ctx, value) => {
            arithmetic_type(ctx, value, ty)
        }
        TypedExprKind::Cardinality(_)
        | TypedExprKind::Unary { .. }
        | TypedExprKind::Binary { .. } => scalar_base_type(ty),
        TypedExprKind::Let { body, .. } | TypedExprKind::StmtExpr { expr: body, .. } => {
            part_type_in(ctx, body, ty)
        }
        TypedExprKind::If { .. } | TypedExprKind::Match { .. }
            if matches!(ty, Ty::Arrow { .. }) =>
        {
            ty.clone()
        }
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            let joined = join(vec![
                part_type_in(ctx, then_branch, ty),
                part_type_in(ctx, else_branch, ty),
            ]);
            kept_or_base(ctx, joined, [&**then_branch, &**else_branch])
        }
        TypedExprKind::Match { cases, .. } => {
            let bodies = cases.iter().map(|case| part_type_in(ctx, &case.body, ty));
            let joined = join(bodies.collect());
            kept_or_base(ctx, joined, cases.iter().map(|case| &case.body))
        }
        TypedExprKind::Tuple(parts) => Ty::Tuple(parts.iter().map(part).collect()),
        TypedExprKind::TupleIndex { receiver, index } => match part(receiver) {
            Ty::Tuple(parts) => parts.get(*index).unwrap_or(ty).clone(),
            _ => ty.clone(),
        },
        TypedExprKind::SeqDisplay(elems)
        | TypedExprKind::SetDisplay { elems, .. }
        | TypedExprKind::MultiSetDisplay(elems) => match element_of(ty) {
            // The display has the kind of all its functions.
            None | Some(Ty::Arrow { .. }) => ty.clone(),
            Some(elem) => {
                let elem = common_type(
                    ctx,
                    elem,
                    elems.iter().map(|part| part_type_in(ctx, part, elem)),
                );
                with_element(ty, elem)
            }
        },
        TypedExprKind::MapDisplay { entries, .. } => match ty {
            Ty::Map(key, value) | Ty::IMap(key, value) => {
                let key = entry_type(ctx, key, entries.iter().map(|(key, _)| key));
                let value = entry_type(ctx, value, entries.iter().map(|(_, value)| value));
                with_entry(ty, key, value)
            }
            _ => ty.clone(),
        },
        TypedExprKind::Index { receiver, .. } => match part(receiver) {
            Ty::Seq(elem) => *elem,
            Ty::Map(_, value) | Ty::IMap(_, value) => *value,
            Ty::Array { .. } => array_element(ctx, receiver).unwrap_or_else(|| ty.clone()),
            _ => ty.clone(),
        },
        TypedExprKind::SeqComprehension { init, .. } if !ctx.type_system_refresh => {
            result_type(ctx, init).map_or_else(|| ty.clone(), |elem| with_element(ty, elem))
        }
        TypedExprKind::Apply { callee, .. } => match &callee.kind {
            TypedExprKind::Lambda { body, .. } if !ctx.type_system_refresh => part(body),
            _ => ty.clone(),
        },
        TypedExprKind::IndexUpdate {
            receiver, value, ..
        } if !ctx.type_system_refresh => match part(receiver) {
            // The new value gives the type if the others are numbers.
            Ty::Seq(elem) if is_flexible(&elem) => with_element(ty, part(value)),
            Ty::Map(key, elem) | Ty::IMap(key, elem) if is_flexible(&elem) => {
                with_entry(ty, *key, kept_or_base(ctx, part(value), [&**value]))
            }
            found => found,
        },
        TypedExprKind::SetComprehension {
            binders,
            term,
            map_val,
            ..
        } => {
            let key = match (term, binders.as_slice()) {
                (Some(term), _) => part(term),
                (None, [binder]) => variable_type(ctx, binder.id, &ctx.unifier.resolve(&binder.ty)),
                (None, _) => return ty.clone(),
            };
            match map_val {
                Some(value) => with_entry(ty, key, part(value)),
                None => with_element(ty, key),
            }
        }
        TypedExprKind::FunctionCall {
            func,
            owner_args,
            type_args,
            args,
            ..
        } if !ctx.explicit_type_args.contains(&value.span) => {
            let Some(function) = ctx.function(*func) else {
                return ty.clone();
            };
            let formals = function.params.iter().map(|param| &param.ty);
            let given = type_arguments(ctx, &function.type_params, type_args, formals, args);
            let owner = function.enclosing_datatype;
            let owner_params = owner.map_or_else(Vec::new, |id| owner_type_param_ids(ctx, id));
            let mapping: Vec<(u32, Ty)> = (owner_params.into_iter())
                .zip(owner_args.iter().map(|arg| ctx.unifier.resolve(arg)))
                .chain(given)
                .collect();
            function.return_ty.substitute_params(&mapping)
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            type_args,
            args,
        } if !ctx.explicit_type_args.contains(&value.span) => {
            let ctor = ctx
                .datatype(*datatype)
                .and_then(|datatype| Some((&datatype.type_params, datatype.ctors.get(*ctor_idx)?)));
            let (Some((params, ctor)), Ty::Datatype { id, name, .. }) = (ctor, ty) else {
                return ty.clone();
            };
            let formals = ctor.params.iter().map(|param| &param.ty);
            let given = type_arguments(ctx, params, type_args, formals, args);
            Ty::Datatype {
                id: *id,
                name: name.clone(),
                args: given.into_iter().map(|(_, arg)| arg).collect(),
            }
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let field = ctx.datatype(*datatype).and_then(|datatype| {
                let mut fields = datatype.ctors.iter().flat_map(|ctor| &ctor.params);
                let field = fields.find(|field| field.name == *field_name)?;
                Some((&datatype.type_params, &field.ty))
            });
            match (field, part(receiver)) {
                (Some((params, field)), Ty::Datatype { args, .. }) => {
                    let mapping: Vec<(u32, Ty)> = params.iter().map(|tp| tp.id).zip(args).collect();
                    field.substitute_params(&mapping)
                }
                _ => ty.clone(),
            }
        }
        _ => ty.clone(),
    }
}

/// The type arguments that the arguments of a call give.
fn type_arguments<'t>(
    ctx: &ResolverCtx,
    params: &[TypeParamHir],
    current: &[Ty],
    formals: impl Iterator<Item = &'t Ty>,
    args: &[TypedExpr],
) -> Vec<(u32, Ty)> {
    let open: HashSet<u32> = params.iter().map(|param| param.id).collect();
    let own: Vec<(u32, Ty)> = (params.iter().map(|param| param.id))
        .zip(current.iter().map(|ty| ctx.unifier.resolve(ty)))
        .collect();
    let variables: Vec<(u32, Ty)> = open.iter().map(|id| (*id, Ty::Proxy(*id))).collect();
    let mut bounds = Bounds::new(ctx);
    let mut mentioned = HashSet::new();
    for (formal, arg) in formals.zip(args) {
        let expected = formal.substitute_params(&own);
        let formal = formal.substitute_params(&variables);
        formal.collect_proxy_ids(&mut mentioned);
        let actual = part_type_in(ctx, arg, &expected);
        bounds.collect(&ctx.program, &open, &formal, &actual, Position::Lower);
    }
    let chosen = bounds.choose(ctx);
    (params.iter().zip(current))
        .map(|(param, current)| {
            let current = ctx.unifier.resolve(current);
            let found = chosen.iter().find(|(id, _)| *id == param.id);
            let ty = match (found, scalar_base_type(&current)) {
                (Some((_, ty)), _) => ty.clone(),
                // All arguments are numbers.
                (None, Ty::Int) if mentioned.contains(&param.id) => FLEXIBLE_INT,
                (None, Ty::Real) if mentioned.contains(&param.id) => FLEXIBLE_REAL,
                _ => return (param.id, current),
            };
            let is_same = widest_type(&settle(&ty)) == widest_type(&current);
            (param.id, if is_same { ty } else { current })
        })
        .collect()
}

fn variable_type(ctx: &ResolverCtx, id: LocalId, ty: &Ty) -> Ty {
    if !matches!(ty, Ty::Nat | Ty::Subset { .. }) || !ctx.open_vars.contains_key(&id) {
        return ty.clone();
    }
    ctx.used_open_vars.borrow_mut().insert(id);
    match base_type(ty) {
        Ty::Int => FLEXIBLE_INT,
        Ty::Real => FLEXIBLE_REAL,
        base => base,
    }
}

fn base_type(ty: &Ty) -> Ty {
    match ty.unwrap_subset_base() {
        Ty::Nat => Ty::Int,
        base => base.clone(),
    }
}

/// The base type of a type of numbers, bitvectors, characters or `bool`.
fn scalar_base_type(ty: &Ty) -> Ty {
    match base_type(ty) {
        base @ (Ty::Bool
        | Ty::Int
        | Ty::Real
        | Ty::Char
        | Ty::BitVec(_)
        | Ty::Ordinal
        | Ty::Newtype { .. }) => base,
        _ => ty.clone(),
    }
}

/// The type of an expression with one of several values, or `ty` if there is none.
fn common_type(ctx: &ResolverCtx, ty: &Ty, values: impl IntoIterator<Item = Ty>) -> Ty {
    let mut values = values.into_iter();
    let first = values.next();
    let joined = first.and_then(|first| {
        values.try_fold(first, |a, b| {
            let joined = join_parts(ctx, &a, &b)?;
            Some(with_nulls_of(&joined, &b))
        })
    });
    joined.unwrap_or_else(|| ty.clone())
}

fn array_element(ctx: &ResolverCtx, array: &TypedExpr) -> Option<Ty> {
    match &array.kind {
        TypedExprKind::Local(id, _) => ctx.array_elements.get(id).cloned(),
        _ => None,
    }
}

fn is_flexible(ty: &Ty) -> bool {
    *ty == FLEXIBLE_INT || *ty == FLEXIBLE_REAL
}

/// The type of the keys or the values of a map display.
fn entry_type<'e>(
    ctx: &ResolverCtx,
    ty: &Ty,
    parts: impl Iterator<Item = &'e TypedExpr> + Clone,
) -> Ty {
    let joined = common_type(
        ctx,
        ty,
        parts.clone().map(|part| part_type_in(ctx, part, ty)),
    );
    kept_or_base(ctx, joined, parts)
}

fn element_of(ty: &Ty) -> Option<&Ty> {
    match ty {
        Ty::Seq(elem) | Ty::Set(elem) | Ty::ISet(elem) | Ty::MultiSet(elem) => Some(elem),
        _ => None,
    }
}

/// `ty` with another element type.
fn with_element(ty: &Ty, elem: Ty) -> Ty {
    let elem = Box::new(elem);
    match ty {
        Ty::Seq(_) => Ty::Seq(elem),
        Ty::Set(_) => Ty::Set(elem),
        Ty::ISet(_) => Ty::ISet(elem),
        Ty::MultiSet(_) => Ty::MultiSet(elem),
        _ => ty.clone(),
    }
}

/// The map type `ty` with other types of keys and values.
fn with_entry(ty: &Ty, key: Ty, value: Ty) -> Ty {
    let (key, value) = (Box::new(key), Box::new(value));
    match ty {
        Ty::Map(..) => Ty::Map(key, value),
        Ty::IMap(..) => Ty::IMap(key, value),
        _ => ty.clone(),
    }
}

fn final_types(
    ctx: &ResolverCtx,
    scope: &LocalScope,
    body: &[TypedStmt],
    known: &HashMap<Span, FinalLocal>,
) -> HashMap<Span, FinalLocal> {
    let mut result = known.clone();
    if scope.widened_locals.is_empty() {
        return result;
    }
    let mut fixed = FixedLocals::default();
    if ctx.type_system_refresh {
        fixed.locals.extend(&scope.locals_used_as_class);
        for stmt in body {
            fixed.visit_stmt(stmt);
        }
    }
    for (id, widened) in &scope.widened_locals {
        let Some(first_type) = scope.first_types.get(id) else {
            continue;
        };
        let first = ctx.unifier.resolve(&first_type.ty);
        let is_fixed = fixed.locals.contains(id) && is_reference(&first);
        let ty = if is_fixed {
            first
        } else {
            ctx.unifier.resolve(widened)
        };
        let mut proxies = HashSet::new();
        ty.collect_proxy_ids(&mut proxies);
        // A type variable of this round means nothing in the next one.
        if proxies.is_empty() {
            result.insert(first_type.name, FinalLocal { ty, is_fixed });
        }
    }
    result
}

/// Local variables with a member selection. The new type system needs their type at once.
#[derive(Default)]
struct FixedLocals {
    locals: HashSet<LocalId>,
}

impl FixedLocals {
    fn receiver(&mut self, receiver: &TypedExpr) {
        if let TypedExprKind::Local(id, _) = &receiver.kind {
            self.locals.insert(*id);
        }
    }
}

impl HirVisitor for FixedLocals {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::FieldRead { receiver, .. }
            | TypedExprKind::FunctionCall {
                receiver: Some(receiver),
                ..
            } => self.receiver(receiver),
            _ => {}
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        if let TypedStmtKind::MethodCall {
            receiver: Some(receiver),
            ..
        } = &stmt.kind
        {
            self.receiver(receiver);
        }
        walk_stmt(self, stmt);
    }

    fn visit_assign_lhs(&mut self, lhs: &TypedAssignLhs) {
        if let TypedAssignLhs::Field { receiver, .. } = lhs {
            self.receiver(receiver);
        }
        walk_assign_lhs(self, lhs);
    }
}

/// Whether `value` has only numbers and the variable `local`.
fn uses_only(local: LocalId, value: &TypedExpr, is_used: &mut bool) -> bool {
    match &value.kind {
        TypedExprKind::IntLit(_) => true,
        TypedExprKind::Local(id, _) if *id == local => {
            *is_used = true;
            true
        }
        TypedExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => uses_only(local, expr, is_used),
        TypedExprKind::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
            left,
            right,
        } => uses_only(local, left, is_used) && uses_only(local, right, is_used),
        _ => false,
    }
}

/// The type `nat` or `int` that a later value gives a local variable. The old type system keeps
/// `nat` for `x := x - 1` and `x := 3`, and the verifier checks the value.
#[must_use]
pub fn number_type(
    ctx: &ResolverCtx,
    scope: &LocalScope,
    local: LocalId,
    value: &TypedExpr,
    ty: Ty,
) -> Ty {
    let mut is_used = false;
    let is_number = (scope.first_types.get(&local)).is_some_and(|first| first.is_number);
    if uses_only(local, value, &mut is_used) && (!ctx.type_system_refresh || is_number && is_used) {
        Ty::Nat
    } else if matches!(inferred_type(ctx, value), Ty::Nat) {
        ty
    } else {
        Ty::Int
    }
}

#[must_use]
pub fn is_reference(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_subset_base(),
        Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. } | Ty::Object { .. }
    )
}

const fn is_nullable(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Class { nullable: true, .. }
            | Ty::Trait { nullable: true, .. }
            | Ty::Array { nullable: true, .. }
            | Ty::Object { nullable: true }
    )
}

/// The type that Dafny gives a variable with values of these two reference types.
#[must_use]
pub fn join_references(program: &ResolvedProgram, refresh: bool, a: &Ty, b: &Ty) -> Option<Ty> {
    let (a, b) = (a.unwrap_subset_base(), b.unwrap_subset_base());
    if !is_reference(a) || !is_reference(b) {
        return None;
    }
    let nullable = is_nullable(a) || is_nullable(b);
    let object = Ty::Object { nullable };
    for (sub, sup) in [(a, b), (b, a)] {
        if matches!(sup, Ty::Object { .. }) {
            return (!is_value_trait(program, sub)).then_some(object);
        }
        if is_assignable_subtype(
            program,
            &with_nullable(sub, false),
            &with_nullable(sup, false),
        ) {
            return Some(with_nullable(sup, nullable));
        }
    }
    let ancestors = Ancestors::of(program, a);
    let others = Ancestors::of(program, b);
    let mut common = ancestors.traits;
    common.retain(|(ty, _)| {
        others
            .traits
            .iter()
            .any(|(other, _)| trait_id(other) == trait_id(ty))
    });
    let chosen = if refresh {
        let height = |entry: &(Ty, usize)| entry.1;
        loop {
            let Some(highest) = common.iter().map(height).max() else {
                break None;
            };
            let at_top: Vec<_> = common.iter().filter(|e| e.1 == highest).collect();
            if let [only] = at_top.as_slice() {
                break Some(only.0.clone());
            }
            common.retain(|e| e.1 != highest);
        }
    } else {
        // Here `object` is a common trait too if the program names it.
        let names_object = ancestors.names_object && others.names_object;
        match common.as_slice() {
            [only] if !names_object => Some(only.0.clone()),
            _ => None,
        }
    };
    if let Some(ty) = chosen {
        return Some(with_nullable(&ty, nullable));
    }
    (![a, b].into_iter().any(|ty| is_value_trait(program, ty))).then_some(object)
}

fn trait_id(ty: &Ty) -> Option<DefId> {
    match ty {
        Ty::Trait { id, .. } => Some(*id),
        _ => None,
    }
}

fn with_nullable(ty: &Ty, value: bool) -> Ty {
    let mut ty = ty.clone();
    if let Ty::Class { nullable, .. }
    | Ty::Trait { nullable, .. }
    | Ty::Array { nullable, .. }
    | Ty::Object { nullable } = &mut ty
    {
        *nullable = value;
    }
    ty
}

/// The traits above a type, each with the length of its longest path to a trait without parents.
struct Ancestors {
    traits: Vec<(Ty, usize)>,
    names_object: bool,
}

impl Ancestors {
    fn of(program: &ResolvedProgram, ty: &Ty) -> Self {
        let mut result = Self {
            traits: Vec::new(),
            names_object: false,
        };
        let mut work = parents(program, ty);
        while let Some(parent) = work.pop() {
            match parent.unwrap_subset_base() {
                Ty::Object { .. } => result.names_object = true,
                found @ Ty::Trait { .. }
                    if !(result.traits.iter()).any(|(ty, _)| trait_id(ty) == trait_id(found)) =>
                {
                    work.extend(parents(program, found));
                    result.traits.push((found.clone(), height(program, found)));
                }
                _ => {}
            }
        }
        result
    }
}

fn parents(program: &ResolvedProgram, ty: &Ty) -> Vec<Ty> {
    let (type_params, args, extends) = match ty {
        Ty::Class { id, args, .. } => {
            let Some(class) = program.find_class(*id) else {
                return Vec::new();
            };
            (&class.type_params, args, &class.extends)
        }
        Ty::Trait { id, args, .. } => {
            let Some(decl) = program.find_trait(*id) else {
                return Vec::new();
            };
            (&decl.type_params, args, &decl.extends)
        }
        _ => return Vec::new(),
    };
    let mapping: Vec<(u32, Ty)> = (type_params.iter().map(|tp| tp.id))
        .zip(args.iter().cloned())
        .collect();
    extends
        .iter()
        .map(|parent| parent.substitute_params(&mapping))
        .collect()
}

fn height(program: &ResolvedProgram, ty: &Ty) -> usize {
    let above = parents(program, ty);
    (above.iter())
        .filter(|parent| matches!(parent.unwrap_subset_base(), Ty::Trait { .. }))
        .map(|parent| height(program, parent.unwrap_subset_base()) + 1)
        .max()
        .unwrap_or(1)
}

/// Whether `got` contains a reference type that is not below the one in `want`: a value needs a
/// check at run time, or cannot be an instance at all.
#[must_use]
pub fn needs_downcast(program: &ResolvedProgram, got: &Ty, want: &Ty) -> bool {
    let any = |got: &[Ty], want: &[Ty]| {
        (got.iter().zip(want)).any(|(got, want)| needs_downcast(program, got, want))
    };
    match (got.unwrap_subset_base(), want.unwrap_subset_base()) {
        (Ty::Object { .. }, Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. })
        | (Ty::Trait { .. } | Ty::Class { .. }, Ty::Array { .. })
        | (Ty::Array { .. }, Ty::Class { .. } | Ty::Trait { .. })
        | (Ty::Trait { .. }, Ty::Class { .. }) => true,
        (Ty::Class { id, .. }, Ty::Class { id: other, .. }) => id != other,
        (got @ (Ty::Trait { .. } | Ty::Class { .. }), Ty::Trait { id, .. }) => {
            !matches!(got, Ty::Trait { id: same, .. } if same == id)
                && !implements_trait(program, got, *id)
        }
        (Ty::Seq(a), Ty::Seq(b))
        | (Ty::Set(a), Ty::Set(b))
        | (Ty::ISet(a), Ty::ISet(b))
        | (Ty::MultiSet(a), Ty::MultiSet(b)) => needs_downcast(program, a, b),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
            needs_downcast(program, k1, k2) || needs_downcast(program, v1, v2)
        }
        (Ty::Tuple(a), Ty::Tuple(b)) => any(a, b),
        (
            Ty::Datatype { id, args, .. },
            Ty::Datatype {
                id: other,
                args: want,
                ..
            },
        ) if id == other => (args.iter().zip(want).enumerate()).any(|(index, (got, want))| {
            variance_of(program, *id, index) == TypeVariance::Covariant
                && needs_downcast(program, got, want)
        }),
        _ => false,
    }
}

#[must_use]
pub fn variance_of(program: &ResolvedProgram, datatype: DefId, index: usize) -> TypeVariance {
    program
        .find_datatype(datatype)
        .and_then(|d| d.type_params.get(index))
        .and_then(|tp| program.type_param_variances.get(&tp.id).copied())
        .unwrap_or(TypeVariance::Invariant)
}

/// Whether Dafny infers the type of this value. In the old type system such a value has no check at
/// run time when it is assigned to a class or trait.
fn has_inferred_type(ctx: &ResolverCtx, scope: &LocalScope, value: &TypedExpr) -> bool {
    match &value.kind {
        TypedExprKind::Local(id, _) => scope.unannotated_locals.contains(id),
        TypedExprKind::Index { .. } => true,
        TypedExprKind::If { .. } | TypedExprKind::Match { .. } => !has_object_branch(ctx, value),
        TypedExprKind::FunctionCall { func, .. } => ctx
            .function(*func)
            .is_some_and(|f| is_own_type_param(&f.type_params, &f.return_ty)),
        _ => false,
    }
}

/// Whether a branch of `value` has the type `object`. Such a branch does not decide the type of the
/// value: the target does.
pub fn has_object_branch(ctx: &ResolverCtx, value: &TypedExpr) -> bool {
    match &value.kind {
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => has_object_branch(ctx, then_branch) || has_object_branch(ctx, else_branch),
        TypedExprKind::Match { cases, .. } => {
            (cases.iter()).any(|case| has_object_branch(ctx, &case.body))
        }
        TypedExprKind::Null => false,
        _ => matches!(
            ctx.unifier.resolve(&value.ty).unwrap_subset_base(),
            Ty::Object { .. }
        ),
    }
}

/// Whether the call chooses this type.
fn is_own_type_param(type_params: &[TypeParamHir], ty: &Ty) -> bool {
    matches!(ty, Ty::TypeParam { id, .. } if type_params.iter().any(|tp| tp.id == *id))
}

/// Reports a value that is no instance of the class or trait of its target.
pub fn check_value(ctx: &mut ResolverCtx, scope: &mut LocalScope, value: &TypedExpr, want: &Ty) {
    let got = ctx.unifier.resolve(&value.ty);
    let is_chosen = matches!(want, Ty::Proxy(_));
    let want = apply_mod_opaque_substs(ctx, scope.mod_idx, &ctx.unifier.resolve(want));
    // An open type argument gets its type from this value. It does not fix the type of the
    // local that supplies it: later assignments can widen the local and the call together.
    if !is_chosen
        && let TypedExprKind::Local(id, _) = &value.kind
        && matches!(
            want.unwrap_subset_base(),
            Ty::Class { .. } | Ty::Array { .. }
        )
    {
        scope.locals_used_as_class.insert(*id);
    }
    if let TypedExprKind::Local(id, _) = &value.kind
        && let Some(first) = scope.first_types.get(id)
        && (first.is_null || !first.is_known)
        && got == (Ty::Object { nullable: true })
        && ctx.unifier.resolve(&first.ty) == got
    {
        // The variable can come from `null`, which fits any reference type.
        return;
    }
    // No object is an instance of two classes.
    let is_impossible = matches!(
        (got.unwrap_subset_base(), want.unwrap_subset_base()),
        (Ty::Class { .. }, Ty::Class { .. })
    );
    let is_checked = is_impossible
        || ctx.type_system_refresh
        || is_reference(&got) && has_inferred_type(ctx, scope, value);
    if is_checked && needs_downcast(&ctx.program, &got, &want) {
        report_value(ctx, value, &got, &want);
    } else if !ctx.type_system_refresh
        && !is_chosen
        && has_other_arguments(&ctx.program, &got, &want)
    {
        if let TypedExprKind::Local(id, _) = &value.kind
            && scope.open_objects.contains(id)
        {
            scope.widened_locals.insert(*id, want);
        } else if has_final_type(ctx, scope, value) {
            report_value(ctx, value, &got, &want);
        }
    }
}

/// Whether the type arguments of `value` do not depend on its use.
fn has_final_type(ctx: &ResolverCtx, scope: &LocalScope, value: &TypedExpr) -> bool {
    match &value.kind {
        TypedExprKind::Local(id, _) => !scope.unannotated_locals.contains(id),
        TypedExprKind::This | TypedExprKind::FieldRead { .. } | TypedExprKind::NewObject { .. } => {
            true
        }
        TypedExprKind::FunctionCall { func, .. } => {
            ctx.explicit_type_args.contains(&value.span)
                || (ctx.function(*func)).is_some_and(|function| function.type_params.is_empty())
        }
        TypedExprKind::NewArray { .. } => ctx.explicit_type_args.contains(&value.span),
        TypedExprKind::Index { receiver, .. } => has_final_type(ctx, scope, receiver),
        _ => false,
    }
}

/// Whether the later uses of a variable with this value choose the type arguments of its class.
/// In the old type system, this is so if a generic function gives the arguments of the constructor.
#[must_use]
pub fn is_open_object(ctx: &ResolverCtx, value: &TypedExpr) -> bool {
    let TypedExprKind::NewObject {
        class_id: Some(class),
        ctor_id: Some(ctor),
        args,
        ..
    } = &value.kind
    else {
        return false;
    };
    let class = ctx.program.classes.iter().find(|c| c.id == *class);
    let (Some(class), Some(ctor)) = (class, ctx.method(*ctor)) else {
        return false;
    };
    let is_open = |value: &TypedExpr| {
        matches!(&value.kind, TypedExprKind::FunctionCall { func, .. }
            if !ctx.explicit_type_args.contains(&value.span)
                && (ctx.function(*func))
                    .is_some_and(|f| is_own_type_param(&f.type_params, &f.return_ty)))
    };
    let mut given = (ctor.params.iter().zip(args))
        .filter(|(param, _)| is_own_type_param(&class.type_params, &param.ty))
        .peekable();
    !ctx.type_system_refresh
        && !ctx.typed_objects.contains(&value.span)
        && given.peek().is_some()
        && given.all(|(_, value)| is_open(value) || uses_only(LocalId(u32::MAX), value, &mut false))
}

/// The common type of two values without an expected type.
pub fn join_values(ctx: &mut ResolverCtx, first: &Ty, later: &Ty) -> Option<Ty> {
    let refresh = ctx.type_system_refresh;
    let (a, b) = (ctx.unifier.resolve(first), ctx.unifier.resolve(later));
    let is_wrong_order =
        needs_downcast(&ctx.program, &a, &b) || needs_downcast(&ctx.program, &b, &a);
    if !is_wrong_order && ctx.unifier.unify(first, later) {
        // The types can still differ in their constraints.
        let (a, b) = (ctx.unifier.resolve(first), ctx.unifier.resolve(later));
        return join_types(&ctx.program, refresh, &a, &b).or(Some(a));
    }
    let a = resolve_failed_ty(&ctx.unifier, first);
    let b = resolve_failed_ty(&ctx.unifier, later);
    join_types(&ctx.program, refresh, &a, &b)
}

fn has_object(ty: &Ty) -> bool {
    match ty {
        Ty::Object { .. } => true,
        Ty::Seq(a) | Ty::Set(a) | Ty::ISet(a) | Ty::MultiSet(a) => has_object(a),
        Ty::Map(a, b) | Ty::IMap(a, b) => has_object(a) || has_object(b),
        _ => false,
    }
}

/// Whether Dafny does not accept the value, a sum of the local variable and other collections.
///
/// The old type system gives a sum the type of its right operand, and
/// the new one wants the same type for all operands.
pub fn is_wrong_sum(ctx: &ResolverCtx, local: LocalId, first: &Ty, value: &TypedExpr) -> bool {
    fn operands<'a>(expr: &'a TypedExpr, found: &mut Vec<&'a TypedExpr>) {
        match &expr.kind {
            TypedExprKind::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul,
                left,
                right,
            } => {
                operands(left, found);
                operands(right, found);
            }
            _ => found.push(expr),
        }
    }
    let mut found = Vec::new();
    operands(value, &mut found);
    let is_local = |e: &&TypedExpr| matches!(e.kind, TypedExprKind::Local(id, _) if id == local);
    if found.len() < 2 || !found.iter().any(is_local) {
        return false;
    }
    let is_last = found.last().is_some_and(is_local);
    let others: Vec<Ty> = (found.iter().filter(|e| !is_local(e)))
        .map(|e| ctx.unifier.resolve(&e.ty))
        .collect();
    // `null` has the type `object?` here until something else is known.
    if has_object(first) || others.iter().any(has_object) {
        return false;
    }
    let differs =
        |a: &Ty, b: &Ty| needs_downcast(&ctx.program, a, b) || needs_downcast(&ctx.program, b, a);
    others.windows(2).any(|pair| differs(&pair[0], &pair[1]))
        || others.iter().any(|other| {
            if ctx.type_system_refresh {
                differs(first, other)
            } else if is_last {
                needs_downcast(&ctx.program, other, first)
            } else {
                needs_downcast(&ctx.program, first, other)
            }
        })
}

/// The old type system reports a cast or test of a variable with an inferred type when the target
/// type does not contain all its values.
pub fn check_inferred_operand(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    operand: &TypedExpr,
    target: &Ty,
    span: Span,
    is_test: bool,
) {
    let got = ctx.unifier.resolve(&operand.ty);
    if ctx.type_system_refresh
        || !has_inferred_type(ctx, scope, operand)
        || !is_reference(&got)
        || !is_reference(target)
        || !needs_downcast(&ctx.program, &got, target)
    {
        return;
    }
    let kind = if is_test {
        "type test for type"
    } else {
        "type cast to reference type"
    };
    ctx.error(
        span,
        format!("{kind} '{target}' must be from an expression assignable to it (got '{got}')"),
    );
}

#[must_use]
pub const fn method_kind(kind: MethodKind) -> &'static str {
    match kind {
        MethodKind::Method => "method",
        MethodKind::Lemma => "lemma",
        MethodKind::Constructor => "constructor",
        MethodKind::LeastLemma => "least lemma",
        MethodKind::GreatestLemma => "greatest lemma",
        MethodKind::TwostateLemma => "twostate lemma",
    }
}

/// Reports the results of a method call that their targets do not accept.
pub fn check_method_results(
    ctx: &mut ResolverCtx,
    method: DefId,
    returns: &[Ty],
    outs: &[TypedAssignLhs],
    span: Span,
) {
    let Some(decl) = ctx.method(method) else {
        return;
    };
    let kind = method_kind(decl.kind);
    let declared: Vec<_> = (decl.returns.iter())
        .map(|r| (r.name.clone(), is_own_type_param(&decl.type_params, &r.ty)))
        .collect();
    // The targets can choose the type arguments of the method.
    let has_own_types = !decl.type_params.is_empty();
    let mut errors = Vec::new();
    for (index, (((name, is_generic), got), out)) in
        declared.iter().zip(returns).zip(outs).enumerate()
    {
        let is_strict = ctx.type_system_refresh || *is_generic;
        let (got, want) = (ctx.unifier.resolve(got), ctx.unifier.resolve(out.ty()));
        let has_other_arguments =
            !ctx.type_system_refresh && has_other_arguments(&ctx.program, &got, &want);
        let is_wrong = is_strict && needs_downcast(&ctx.program, &got, &want)
            || !has_own_types && has_other_arguments
            || !ctx.unifier.unify(&got, &want)
                && !is_assignable_subtype_opts(ctx.type_system_refresh, &ctx.program, &got, &want);
        if is_wrong {
            let at = if returns.len() > 1 {
                format!("at index {index} ")
            } else {
                String::new()
            };
            errors.push(format!(
                "incorrect return type {at}for {kind} out-parameter '{name}' (expected {got}, got {want})"
            ));
        }
    }
    for error in errors {
        ctx.error(span, error);
    }
}

/// The type that `value` gives to a type argument. In the old type system, `|s|` and `n + 1` are
/// not of type `nat` there, and the type of `null` is nullable.
fn argument_type(ctx: &ResolverCtx, value: &TypedExpr) -> Ty {
    fn has_flexible(ty: &Ty) -> bool {
        let mut found = is_flexible(ty);
        ty.for_each_child(&mut |child| found |= has_flexible(child));
        found
    }
    let ty = ctx.unifier.resolve(&value.ty);
    if ctx.type_system_refresh || matches!(ty, Ty::Arrow { .. }) {
        return ty;
    }
    if matches!(value.kind, TypedExprKind::Null) {
        return with_nullable(&ty, true);
    }
    let part = part_type(ctx, value);
    if has_flexible(&part) { ty } else { part }
}

/// What the arguments of a call say about the type variables `open`, and the type variables whose
/// first value is `null`: a later `null` does not change the type.
fn argument_bounds(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    open: &HashSet<u32>,
    formals: &[Option<Ty>],
    args: &[Expr],
) -> (Bounds, HashSet<u32>) {
    let mut bounds = Bounds::new(ctx);
    let mut literals = Vec::new();
    let mut nullable = HashSet::new();
    for (arg, formal) in args.iter().zip(formals) {
        if !ctx.type_system_refresh
            && matches!(arg, Expr::Null(_))
            && let Some(Ty::Proxy(id)) = formal.as_ref().map(|formal| ctx.unifier.resolve(formal))
            && bounds.entries.iter().all(|(other, ..)| *other != id)
        {
            nullable.insert(id);
        }
        if let Some(formal) = formal
            && (!needs_expected_context(arg) || has_own_type(arg))
        {
            let value = resolve_expr(ctx, scope, arg, None);
            let actual = resolve_failed_ty(&ctx.unifier, &argument_type(ctx, &value));
            let formal = ctx.unifier.resolve(formal);
            if let Ty::Proxy(id) = formal
                && is_literal_number(arg)
            {
                literals.push((id, Position::Lower, actual));
                continue;
            }
            bounds.collect(&ctx.program, open, &formal, &actual, Position::Lower);
        }
    }
    // A number takes the type of the other arguments. It decides only if there are none.
    literals.retain(|(id, ..)| bounds.entries.iter().all(|(other, ..)| other != id));
    bounds.entries.extend(literals);
    (bounds, nullable)
}

/// Resolves the arguments of a call for parameters of the types `formals`. Type arguments that the
/// call omits are type variables there. The first argument does not choose them alone.
#[allow(clippy::too_many_lines)]
pub fn resolve_call_args(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    callee: &Callee,
    formals: &[Option<Ty>],
    args: &[Expr],
) -> Vec<TypedExpr> {
    let mut open = HashSet::new();
    let mut formals: Vec<Option<Ty>> = (formals.iter())
        .map(|formal| formal.as_ref().map(|formal| ctx.unifier.resolve(formal)))
        .collect();
    for formal in formals.iter().flatten() {
        formal.collect_proxy_ids(&mut open);
    }
    let resolve_all =
        |ctx: &mut ResolverCtx, scope: &mut LocalScope, formals: &[Option<Ty>], is_strict: bool| {
            (args.iter().enumerate())
                .map(|(index, arg)| {
                    let formal = formals.get(index).and_then(Option::as_ref);
                    // A number does not change a type that the other arguments give.
                    let known = (formal.filter(|_| is_literal_number(arg)))
                        .map(|formal| ctx.unifier.resolve(formal));
                    let formal = known.as_ref().or(formal);
                    let target = callee.argument(index, args.len());
                    if is_strict {
                        return resolve_value(ctx, scope, arg, formal, &target);
                    }
                    let start = ctx.diagnostics.len();
                    let value = resolve_expr(ctx, scope, arg, formal);
                    retarget(ctx, scope, start, &value, &target);
                    value
                })
                .collect::<Vec<TypedExpr>>()
        };
    if open.is_empty() || args.is_empty() || ctx.type_system_refresh && args.len() < 2 {
        return resolve_all(ctx, scope, &formals, true);
    }
    let snapshot = Snapshot::take(ctx);
    let values = resolve_all(ctx, scope, &formals, false);
    let default = |ctx: &ResolverCtx, ty: &Ty| resolve_failed_ty(&ctx.unifier, ty);
    let has_wrong_value = |ctx: &ResolverCtx, values: &[TypedExpr]| {
        has_other_type(ctx, &open, &formals, values)
            || (values.iter().zip(&formals)).any(|(value, formal)| {
                formal.as_ref().is_some_and(|formal| {
                    let (mut got, want) = (argument_type(ctx, value), ctx.unifier.resolve(formal));
                    if let TypedExprKind::Lambda {
                        requires,
                        reads,
                        reads_star: false,
                        ..
                    } = &value.kind
                        && reads.is_empty()
                        && let Ty::Arrow { kind, .. } = &mut got
                    {
                        *kind = if requires.is_empty() {
                            bayleaf_syntax::ArrowKind::Pure
                        } else {
                            bayleaf_syntax::ArrowKind::Partial
                        };
                    }
                    let is_null = matches!(value.kind, TypedExprKind::Null);
                    is_null && got != want || needs_downcast(&ctx.program, &got, &want) || {
                        let (got, want) = (default(ctx, &got), default(ctx, &want));
                        join_types(&ctx.program, ctx.type_system_refresh, &want, &got)
                            .is_some_and(|joined| joined != want)
                    }
                })
            })
    };
    if ctx.diagnostics.len() == snapshot.diagnostics && !has_wrong_value(ctx, &values) {
        snapshot.keep(ctx);
        return values;
    }

    // Find the types of the arguments without the parameters, then the types for all of them.
    let first_errors: Vec<Diagnostic> = ctx.diagnostics[snapshot.diagnostics..].to_vec();
    snapshot.restore(ctx);
    let snapshot = Snapshot::take(ctx);
    let (bounds, nullable) = argument_bounds(ctx, scope, &open, &formals, args);
    snapshot.restore(ctx);
    let snapshot = Snapshot::take(ctx);
    let mut chosen = bounds.choose(ctx);
    for (id, ty) in &mut chosen {
        if nullable.contains(id) {
            *ty = with_nullable(ty, true);
        }
    }
    if let Ty::Proxy(first_new) = ctx.unifier.fresh_proxy() {
        let mut renamed = HashMap::new();
        for (_, ty) in &mut chosen {
            *ty = with_new_variables(ctx, ty, first_new, &mut renamed);
        }
    }
    for (id, ty) in &chosen {
        let _ = ctx.unifier.unify(&Ty::Proxy(*id), ty);
    }
    let first_formals = formals.clone();
    let fixed = bounds.fixed_types();
    for formal in formals.iter_mut().flatten() {
        *formal = with_types(formal, &fixed);
    }
    let values = resolve_all(ctx, scope, &formals, true);
    let is_better = ctx.diagnostics.len() == snapshot.diagnostics;
    if is_better || chosen.is_empty() || first_errors.is_empty() {
        snapshot.keep(ctx);
        return values;
    }
    snapshot.restore(ctx);
    resolve_all(ctx, scope, &first_formals, true)
}

/// Whether an invariant type argument of a value differs from the type that its variable has now.
fn has_other_type(
    ctx: &ResolverCtx,
    open: &HashSet<u32>,
    formals: &[Option<Ty>],
    values: &[TypedExpr],
) -> bool {
    let mut bounds = Bounds::new(ctx);
    for (value, formal) in values.iter().zip(formals) {
        if let Some(formal) = formal {
            let actual = resolve_failed_ty(&ctx.unifier, &value.ty);
            bounds.collect(&ctx.program, open, formal, &actual, Position::Lower);
        }
    }
    // A parameter of a function argument supplies an upper bound, not a
    // substitution. In Map(x => x + 1, xs: L<nat>), x ranges over int but
    // L fixes the type argument to nat. Recompute the call with that lower
    // or invariant bound before checking the lambda against its context.
    let changed = |id, ty: &Ty| resolve_failed_ty(&ctx.unifier, &Ty::Proxy(id)) != *ty;
    if !ctx.type_system_refresh {
        return bounds.fixed_types().iter().any(|(id, ty)| changed(*id, ty));
    }
    bounds.choose(ctx).iter().any(|(id, ty)| {
        let has = |pos| bounds.entries.iter().any(|(k, p, _)| k == id && *p == pos);
        has(Position::Upper) && (has(Position::Equal) || has(Position::Lower)) && changed(*id, ty)
    })
}

/// Replaces the type variables that have a type in `types`.
fn with_types(ty: &Ty, types: &[(u32, Ty)]) -> Ty {
    match ty {
        Ty::Proxy(id) => (types.iter().find(|(other, _)| other == id))
            .map_or_else(|| ty.clone(), |(_, ty)| ty.clone()),
        _ => ty.map_children(&mut |child| with_types(child, types)),
    }
}

/// The type of the type parameter `tp` that an argument with an invariant type argument gives, such as
/// `nat` for an `array<nat>` as `array<T>`. The new type system uses a common type of all arguments.
pub fn fixed_type_arg(ctx: &ResolverCtx, tp: u32, params: &[Ty], args: &[Ty]) -> Option<Ty> {
    let open = HashSet::from([tp]);
    let mut bounds = Bounds::new(ctx);
    for (param, arg) in params.iter().zip(args) {
        let formal = param.substitute_params(&[(tp, Ty::Proxy(tp))]);
        let actual = resolve_failed_ty(&ctx.unifier, arg);
        bounds.collect(&ctx.program, &open, &formal, &actual, Position::Lower);
    }
    bounds.fixed_types().pop().map(|(_, ty)| ty)
}

/// Does a nested argument impose a lower bound or an exact type?
///
/// A predicate on all integers accepts every natural number. It does not
/// force a sequence of natural numbers in the same call to widen.
pub fn supplies_lower_bound(ctx: &ResolverCtx, tp: u32, param: &Ty, actual: &Ty) -> bool {
    let mut bounds = Bounds::new(ctx);
    let formal = param.substitute_params(&[(tp, Ty::Proxy(tp))]);
    bounds.collect(
        &ctx.program,
        &HashSet::from([tp]),
        &formal,
        actual,
        Position::Lower,
    );
    bounds
        .entries
        .iter()
        .any(|(_, pos, _)| matches!(pos, Position::Lower | Position::Equal))
}

/// Replaces the type variables of a discarded resolution, whose numbers are in use again.
fn with_new_variables(
    ctx: &mut ResolverCtx,
    ty: &Ty,
    first_new: u32,
    renamed: &mut HashMap<u32, Ty>,
) -> Ty {
    match ty {
        Ty::Proxy(id) if *id >= first_new => (renamed.entry(*id))
            .or_insert_with(|| ctx.unifier.fresh_proxy())
            .clone(),
        _ => ty.map_children(&mut |child| with_new_variables(ctx, child, first_new, renamed)),
    }
}

/// A number without variables, such as `-1` or `1 - 2`.
fn is_literal_number(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(..) | Expr::RealLit(..) => true,
        Expr::Unary {
            op: UnOp::Neg,
            expr,
            ..
        }
        | Expr::Paren(expr, _) => is_literal_number(expr),
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
            left,
            right,
            ..
        } => is_literal_number(left) && is_literal_number(right),
        _ => false,
    }
}

/// Whether a display or call has elements that give it a type without a context.
pub fn has_own_type(expr: &Expr) -> bool {
    match expr {
        Expr::SeqDisplay(elems, _)
        | Expr::SetDisplay { elems, .. }
        | Expr::MultisetDisplay { elems, .. } => {
            !elems.is_empty() && elems.iter().all(has_own_type)
        }
        Expr::MapDisplay { entries, .. } => {
            !entries.is_empty()
                && (entries.iter()).all(|(key, value)| has_own_type(key) && has_own_type(value))
        }
        Expr::IntLit(..) | Expr::Call { .. } | Expr::Member { .. } => true,
        Expr::Paren(inner, _) => has_own_type(inner),
        _ => !needs_expected_context(expr),
    }
}

/// A display that does not need the type of its context, such as `[a]`, but not `[]`.
#[must_use]
pub fn is_display_with_type(expr: &Expr) -> bool {
    match expr {
        Expr::SeqDisplay(..)
        | Expr::SetDisplay { .. }
        | Expr::MultisetDisplay { .. }
        | Expr::MapDisplay { .. } => has_own_type(expr),
        Expr::Paren(inner, _) => is_display_with_type(inner),
        _ => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Position {
    Lower,
    Upper,
    Equal,
}

/// The types that a type variable must contain, be contained in, or be equal to.
struct Bounds {
    entries: Vec<(u32, Position, Ty)>,
    type_system_refresh: bool,
}

impl Bounds {
    const fn new(ctx: &ResolverCtx) -> Self {
        Self {
            entries: Vec::new(),
            type_system_refresh: ctx.type_system_refresh,
        }
    }

    /// The types that the old type system takes from invariant type arguments. The first one decides.
    fn fixed_types(&self) -> Vec<(u32, Ty)> {
        let mut result: Vec<(u32, Ty)> = Vec::new();
        for (id, position, ty) in &self.entries {
            if *position == Position::Equal
                && !self.type_system_refresh
                && result.iter().all(|(known, _)| known != id)
            {
                result.push((*id, ty.clone()));
            }
        }
        result
    }

    fn collect(
        &mut self,
        program: &ResolvedProgram,
        open: &HashSet<u32>,
        formal: &Ty,
        actual: &Ty,
        position: Position,
    ) {
        if let Ty::Proxy(id) = formal {
            if open.contains(id) && !matches!(actual, Ty::Error | Ty::Proxy(_)) {
                self.entries.push((*id, position, actual.clone()));
            }
            return;
        }
        // The old type system finds the base types first. Only a type variable that is an invariant
        // argument itself then gets the exact type.
        let position = if position == Position::Equal && !self.type_system_refresh {
            Position::Lower
        } else {
            position
        };
        let flipped = match position {
            Position::Lower => Position::Upper,
            Position::Upper => Position::Lower,
            Position::Equal => Position::Equal,
        };
        let mut all = |formals: &[Ty], actuals: &[Ty], position: Position| {
            for (formal, actual) in formals.iter().zip(actuals) {
                self.collect(program, open, formal, actual, position);
            }
        };
        match (formal.unwrap_subset_base(), actual.unwrap_subset_base()) {
            (Ty::Seq(a), Ty::Seq(b))
            | (Ty::Set(a), Ty::Set(b))
            | (Ty::ISet(a), Ty::ISet(b))
            | (Ty::MultiSet(a), Ty::MultiSet(b)) => {
                self.collect(program, open, a, b, position);
            }
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
                self.collect(program, open, k1, k2, position);
                self.collect(program, open, v1, v2, position);
            }
            (Ty::Tuple(a), Ty::Tuple(b)) => all(a, b, position),
            (
                Ty::Arrow { params, ret, .. },
                Ty::Arrow {
                    params: p, ret: r, ..
                },
            ) => {
                all(params, p, flipped);
                self.collect(program, open, ret, r, position);
            }
            (Ty::Array { elem, .. }, Ty::Array { elem: actual, .. }) => {
                self.collect(program, open, elem, actual, Position::Equal);
            }
            (
                Ty::Datatype { id, args, .. },
                Ty::Datatype {
                    id: other,
                    args: actuals,
                    ..
                },
            ) if id == other => {
                for (index, (formal, actual)) in args.iter().zip(actuals).enumerate() {
                    let position = match variance_of(program, *id, index) {
                        TypeVariance::Covariant => position,
                        TypeVariance::Contravariant => flipped,
                        TypeVariance::Invariant | TypeVariance::Nonvariant => Position::Equal,
                    };
                    self.collect(program, open, formal, actual, position);
                }
            }
            (
                Ty::Class { id, args, .. },
                Ty::Class {
                    id: other,
                    args: actuals,
                    ..
                },
            ) if id == other => {
                all(args, actuals, Position::Equal);
            }
            (Ty::Trait { id, args, .. }, actual) if !args.is_empty() => {
                if let Some(actuals) = trait_args(program, actual, *id) {
                    all(args, &actuals, Position::Equal);
                }
            }
            _ => {}
        }
    }

    fn choose(&self, ctx: &ResolverCtx) -> Vec<(u32, Ty)> {
        let mut result: Vec<(u32, Ty)> = Vec::new();
        for (id, _, _) in &self.entries {
            if result.iter().any(|(known, _)| known == id) {
                continue;
            }
            let at = |position: Position| {
                (self.entries.iter())
                    .filter(move |(other, p, _)| other == id && *p == position)
                    .map(|(_, _, ty)| ty)
            };
            let refresh = ctx.type_system_refresh;
            let joined = || {
                let mut values = at(Position::Lower);
                let first = values.next()?.clone();
                values.try_fold(first, |a, b| join_types(&ctx.program, refresh, &a, b))
            };
            let chosen = (at(Position::Equal).next().cloned())
                .or_else(joined)
                .or_else(|| at(Position::Upper).next().cloned());
            if let Some(ty) = chosen {
                result.push((*id, ty));
            }
        }
        result
    }
}

/// The type arguments for the trait `target` in the type `ty`.
#[must_use]
pub fn trait_args(program: &ResolvedProgram, ty: &Ty, target: DefId) -> Option<Vec<Ty>> {
    match ty {
        Ty::Trait { id, args, .. } if *id == target => Some(args.clone()),
        _ => (parents(program, ty).iter())
            .find_map(|parent| trait_args(program, parent.unwrap_subset_base(), target)),
    }
}
