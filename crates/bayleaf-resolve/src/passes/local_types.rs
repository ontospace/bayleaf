//! Types that Dafny infers from all uses of a variable or type parameter.
//!
//! The other passes give a local variable the type of its first value. Dafny collects constraints
//! first: in the old type system the variable gets a type for all values, and each use must agree
//! with it. In the new one a member selection or a use as a class fixes the type before that.

use std::collections::{HashMap, HashSet};

use bayleaf_core::{Diagnostic, Span};
use bayleaf_syntax::{BinOp, BlockStmt, BoundVar, Expr, MethodKind, TypeVariance, UnOp};

use crate::model::hir::{
    ResolvedProgram, TypeParamHir, TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind,
    TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use crate::model::scope::{FinalLocal, LocalScope, ResolverCtx};
use crate::model::types::{DefId, LocalId, Ty};
use crate::model::unify::UnifierCheckpoint;
use crate::model::visitor::{HirVisitor, walk_assign_lhs, walk_expr, walk_stmt};
use crate::passes::expr_resolve::{
    apply_mod_opaque_substs, is_assignable_subtype, is_assignable_subtype_opts, join_types,
    needs_expected_context, resolve_expr, resolve_failed_ty,
};
use crate::passes::mismatch::{Callee, report_value, resolve_value, retarget};
use crate::passes::pretype::implements_trait;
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
        let is_kept = |id: &LocalId| id.0 < self.next_local_id;
        ctx.inferred_locals.retain(is_kept);
        ctx.open_vars.retain(|id, _| is_kept(id));
        ctx.typed_locals.retain(is_kept);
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
    for round in 0.. {
        let snapshot = Snapshot::take(ctx);
        let body = resolve_block(ctx, scope, block);
        let next = final_types(ctx, scope, &body, &final_locals);
        let next_vars = find_subset_vars(ctx, &body, &subset_vars);
        if round == MAX_ROUNDS || next == final_locals && next_vars == subset_vars {
            snapshot.keep(ctx);
            return body;
        }
        snapshot.restore(ctx);
        final_locals = next;
        subset_vars = next_vars;
        *scope = start.clone();
        scope.final_locals.clone_from(&final_locals);
        scope.subset_vars.clone_from(&subset_vars);
    }
    Vec::new()
}

/// Records the variables without a declared type that a statement binds.
pub fn declare_open_vars(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    binders: &[BoundVar],
    vars: &[VarDeclHir],
) {
    let open = (binders.iter().zip(vars))
        .filter(|(binder, _)| binder.ty.is_none() && !scope.subset_vars.contains(&binder.name.span))
        .map(|(binder, var)| (var.id, binder.name.span));
    ctx.open_vars.extend(open);
}

/// Finds the bound variables with a use as a value of a declared subset type, such as an argument
/// for `n: nat`. The old type system gives such a variable the subset type.
fn find_subset_vars(ctx: &ResolverCtx, body: &[TypedStmt], known: &HashSet<Span>) -> HashSet<Span> {
    let mut finder = SubsetUses {
        ctx,
        used: HashSet::new(),
    };
    if !ctx.type_system_refresh && !ctx.open_vars.is_empty() {
        for stmt in body {
            finder.visit_stmt(stmt);
        }
    }
    let used = finder.used.iter().filter_map(|id| ctx.open_vars.get(id));
    known.iter().chain(used).copied().collect()
}

struct SubsetUses<'a> {
    ctx: &'a ResolverCtx,
    used: HashSet<LocalId>,
}

impl SubsetUses<'_> {
    fn value(&mut self, value: &TypedExpr, want: &Ty) {
        if let TypedExprKind::Local(id, _) = &value.kind
            && matches!(self.ctx.unifier.resolve(want), Ty::Nat | Ty::Subset { .. })
        {
            self.used.insert(*id);
        }
    }

    fn values(&mut self, values: &[TypedExpr], params: &[VarDeclHir]) {
        for (value, param) in values.iter().zip(params) {
            self.value(value, &param.ty);
        }
    }

    fn assigned(&mut self, lhs: &TypedAssignLhs, rhs: &TypedAssignRhs) {
        let is_inferred =
            matches!(lhs, TypedAssignLhs::Local(id, ..) if self.ctx.inferred_locals.contains(id));
        if let TypedAssignRhs::Expr(value) = rhs
            && !is_inferred
        {
            self.value(value, lhs.ty());
        }
    }
}

impl HirVisitor for SubsetUses<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::FunctionCall { func, args, .. } => {
                if let Some(function) = self.ctx.function(*func) {
                    self.values(args, &function.params);
                }
            }
            TypedExprKind::NewObject {
                ctor_id: Some(ctor),
                args,
                ..
            } => {
                if let Some(ctor) = self.ctx.method(*ctor) {
                    self.values(args, &ctor.params);
                }
            }
            TypedExprKind::DatatypeCtor {
                datatype,
                ctor_idx,
                args,
                ..
            } => {
                let datatype = self.ctx.datatype(*datatype);
                if let Some(ctor) = datatype.and_then(|d| d.ctors.get(*ctor_idx)) {
                    for (value, field) in args.iter().zip(&ctor.params) {
                        self.value(value, &field.ty);
                    }
                }
            }
            _ => {}
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::MethodCall { method, args, .. } => {
                if let Some(method) = self.ctx.method(*method) {
                    self.values(args, &method.params);
                }
            }
            TypedStmtKind::Assign { lhs, rhs } => {
                for (lhs, rhs) in lhs.iter().zip(rhs) {
                    self.assigned(lhs, rhs);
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

/// The type that a variable without a declared type gets from its first value.
#[must_use]
pub fn type_from_value(ctx: &ResolverCtx, value: &TypedExpr) -> Ty {
    let ty = ctx.unifier.resolve(&value.ty);
    let is_open =
        matches!(&value.kind, TypedExprKind::Local(id, _) if ctx.open_vars.contains_key(id));
    match (&ty, ty.unwrap_subset_base()) {
        (Ty::Nat, _) if !is_declared_nat(ctx, value) => Ty::Int,
        (Ty::Subset { .. }, Ty::Nat) if is_open => Ty::Int,
        (Ty::Subset { .. }, base) if is_open => base.clone(),
        _ => ty,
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

/// Whether the declaration of a variable or function gives the value the type `nat`. Dafny gives
/// other values of that kind, such as `|s|` and `n + 1`, the type `int`.
#[must_use]
pub fn is_declared_nat(ctx: &ResolverCtx, value: &TypedExpr) -> bool {
    match &value.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::Cardinality(_)
        | TypedExprKind::Unary { .. }
        | TypedExprKind::Binary { .. } => false,
        TypedExprKind::Local(id, _) if ctx.open_vars.contains_key(id) => false,
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => is_declared_nat(ctx, then_branch) && is_declared_nat(ctx, else_branch),
        TypedExprKind::Match { cases, .. } => {
            cases.iter().all(|case| is_declared_nat(ctx, &case.body))
        }
        TypedExprKind::Let { body, .. } => is_declared_nat(ctx, body),
        _ => matches!(ctx.unifier.resolve(&value.ty), Ty::Nat),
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
    let mut is_used = false;
    let is_number = (scope.first_types.get(&local)).is_some_and(|first| first.is_number);
    if uses_only(local, value, &mut is_used) && (!ctx.type_system_refresh || is_number && is_used) {
        Ty::Nat
    } else if is_declared_nat(ctx, value) {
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
            return Some(object);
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
    Some(chosen.map_or(object, |ty| with_nullable(&ty, nullable)))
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
            let Some(class) = program.classes.iter().find(|c| c.id == *id) else {
                return Vec::new();
            };
            (&class.type_params, args, &class.extends)
        }
        Ty::Trait { id, args, .. } => {
            let Some(decl) = program.traits.iter().find(|t| t.id == *id) else {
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
    (program.datatypes.iter())
        .find(|d| d.id == datatype)
        .and_then(|d| d.type_params.get(index))
        .and_then(|tp| program.type_param_variances.get(&tp.id).copied())
        .unwrap_or(TypeVariance::Invariant)
}

/// Whether Dafny infers the type of this value. In the old type system such a value has no check at
/// run time when it is assigned to a class or trait.
fn has_inferred_type(ctx: &ResolverCtx, scope: &LocalScope, value: &TypedExpr) -> bool {
    match &value.kind {
        TypedExprKind::Local(id, _) => scope.unannotated_locals.contains(id),
        TypedExprKind::Index { .. } | TypedExprKind::If { .. } | TypedExprKind::Match { .. } => {
            true
        }
        TypedExprKind::FunctionCall { func, .. } => ctx
            .function(*func)
            .is_some_and(|f| is_own_type_param(&f.type_params, &f.return_ty)),
        _ => false,
    }
}

/// Whether the call chooses this type.
fn is_own_type_param(type_params: &[TypeParamHir], ty: &Ty) -> bool {
    matches!(ty, Ty::TypeParam { id, .. } if type_params.iter().any(|tp| tp.id == *id))
}

/// Reports a value that is no instance of the class or trait of its target.
pub fn check_value(ctx: &mut ResolverCtx, scope: &mut LocalScope, value: &TypedExpr, want: &Ty) {
    let got = ctx.unifier.resolve(&value.ty);
    let want = apply_mod_opaque_substs(ctx, scope.mod_idx, &ctx.unifier.resolve(want));
    if let TypedExprKind::Local(id, _) = &value.kind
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
    }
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
    let mut errors = Vec::new();
    for (index, (((name, is_generic), got), out)) in
        declared.iter().zip(returns).zip(outs).enumerate()
    {
        let is_strict = ctx.type_system_refresh || *is_generic;
        let (got, want) = (ctx.unifier.resolve(got), ctx.unifier.resolve(out.ty()));
        let is_wrong = is_strict && needs_downcast(&ctx.program, &got, &want)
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

/// Resolves the arguments of a call for parameters of the types `formals`. Type arguments that the
/// call omits are type variables there. The first argument does not choose them alone.
pub fn resolve_call_args(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    callee: &Callee,
    formals: &[Option<Ty>],
    args: &[Expr],
) -> Vec<TypedExpr> {
    let mut open = HashSet::new();
    for formal in formals.iter().flatten() {
        ctx.unifier.resolve(formal).collect_proxy_ids(&mut open);
    }
    let resolve_all =
        |ctx: &mut ResolverCtx, scope: &mut LocalScope, is_strict: bool| -> Vec<TypedExpr> {
            (args.iter().enumerate())
                .map(|(index, arg)| {
                    let formal = formals.get(index).and_then(Option::as_ref);
                    let target = callee.argument(index, args.len());
                    if is_strict {
                        return resolve_value(ctx, scope, arg, formal, &target);
                    }
                    let start = ctx.diagnostics.len();
                    let value = resolve_expr(ctx, scope, arg, formal);
                    retarget(ctx, scope, start, &value, &target);
                    value
                })
                .collect()
        };
    if open.is_empty() || args.len() < 2 {
        return resolve_all(ctx, scope, true);
    }
    let snapshot = Snapshot::take(ctx);
    let values = resolve_all(ctx, scope, false);
    let default = |ctx: &ResolverCtx, ty: &Ty| resolve_failed_ty(&ctx.unifier, ty);
    let has_wrong_value = |ctx: &ResolverCtx, values: &[TypedExpr]| {
        (values.iter().zip(formals)).any(|(value, formal)| {
            formal.as_ref().is_some_and(|formal| {
                let (got, want) = (ctx.unifier.resolve(&value.ty), ctx.unifier.resolve(formal));
                needs_downcast(&ctx.program, &got, &want) || {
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
    let mut bounds = Bounds::default();
    for (arg, formal) in args.iter().zip(formals) {
        if let Some(formal) = formal
            && (!needs_expected_context(arg) || has_own_type(arg))
        {
            let value = resolve_expr(ctx, scope, arg, None);
            let actual = resolve_failed_ty(&ctx.unifier, &value.ty);
            let formal = ctx.unifier.resolve(formal);
            bounds.collect(&ctx.program, &open, &formal, &actual, Position::Lower);
        }
    }
    snapshot.restore(ctx);
    let snapshot = Snapshot::take(ctx);
    let mut chosen = bounds.choose(ctx);
    if let Ty::Proxy(first_new) = ctx.unifier.fresh_proxy() {
        let mut renamed = HashMap::new();
        for (_, ty) in &mut chosen {
            *ty = with_new_variables(ctx, ty, first_new, &mut renamed);
        }
    }
    for (id, ty) in &chosen {
        let _ = ctx.unifier.unify(&Ty::Proxy(*id), ty);
    }
    let values = resolve_all(ctx, scope, true);
    let is_better = ctx.diagnostics.len() == snapshot.diagnostics;
    if is_better || chosen.is_empty() || first_errors.is_empty() {
        snapshot.keep(ctx);
        return values;
    }
    snapshot.restore(ctx);
    resolve_all(ctx, scope, true)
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
#[derive(Default)]
struct Bounds {
    entries: Vec<(u32, Position, Ty)>,
}

impl Bounds {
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

fn trait_args(program: &ResolvedProgram, ty: &Ty, target: DefId) -> Option<Vec<Ty>> {
    match ty {
        Ty::Trait { id, args, .. } if *id == target => Some(args.clone()),
        _ => (parents(program, ty).iter())
            .find_map(|parent| trait_args(program, parent.unwrap_subset_base(), target)),
    }
}
