pub mod model;
pub mod passes;
pub mod validate;

use std::collections::{HashMap, HashSet};

use bayleaf_core::{DafnyOptions, Diagnostic, Span};
use bayleaf_syntax::LoadedUnit;

pub use model::hir::*;
use model::scope::{LateConst, ResolverCtx};
pub use model::types::{DefId, LocalId, Ty};
pub use model::{datatypes, hir, scope, types, unify, visitor};
use passes::decl_resolve::{
    PendingUnits, check_extends_and_overrides, populate_export_member_sigs, populate_signatures,
    refresh_cached_export_views, register_declarations, resolve_all_imports_and_exports,
    resolve_type_synonyms_and_subsets,
};
use passes::stmt_resolve::resolve_all_bodies;
pub use passes::triggers::has_induction_trigger;
pub use passes::{decl_resolve, expr_resolve, pretype, stmt_resolve};

fn new_context(opts: &DafnyOptions) -> ResolverCtx {
    let mut ctx = ResolverCtx::new();
    ctx.type_system_refresh = opts.type_system_refresh;
    ctx.general_traits = opts.general_traits;
    ctx.general_newtypes = opts.general_newtypes;
    ctx.referrers = opts.referrers;
    ctx.allow_axioms = opts.allow_axioms;
    ctx.allow_external_contracts = opts.allow_external_contracts;
    ctx.warn_shadowing = opts.warn_shadowing;
    ctx.enforce_determinism = opts.enforce_determinism;
    ctx.bare_patterns = opts
        .warn_missing_constructor_parentheses
        .then(std::collections::HashMap::new);
    ctx
}

/// Resolve parsed Dafny compilation units into a typed HIR [`ResolvedProgram`].
///
/// # Errors
/// Returns resolution or type-checking [`Diagnostic`]s when semantic checking fails. The warnings of
/// the program come before the errors.
#[allow(clippy::too_many_lines)]
pub fn resolve_units(
    units: &[LoadedUnit],
    opts: &DafnyOptions,
) -> Result<ResolvedProgram, Vec<Diagnostic>> {
    if let Some(unit) = units.iter().find(|u| u.file_id.copy() != 0) {
        let at = Span::new(unit.file_id.source(), 0, 0);
        return Err(vec![Diagnostic::error(
            at,
            "the program has too many files",
        )]);
    }
    let mut ctx = new_context(opts);
    let mut pending = PendingUnits::new();

    for unit in units {
        ctx.line_starts
            .insert(unit.file_id, unit.line_starts.clone());
        let is_included = unit.is_library || !unit.is_root;
        if unit.is_library
            && unit
                .path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("doo"))
        {
            ctx.library_files.insert(unit.file_id);
        }
        if is_included {
            pending.included_files.insert(unit.file_id);
            ctx.included_files.insert(unit.file_id);
        }
        ctx.assign_ops.extend(&unit.program.assign_ops);
        register_declarations(
            &mut ctx,
            &unit.program.decls,
            0,
            unit.file_id,
            is_included,
            opts,
            &mut pending,
        );
    }

    ctx.program.module_order = passes::module_dependencies::order_modules(&ctx, units)?;
    for unit in units {
        collect_module_spans(&unit.program.decls, &mut ctx.program.module_spans);
    }
    passes::refine_modules::resolve_refinements(&mut ctx, &mut pending, units, opts);
    resolve_all_imports_and_exports(&mut ctx, &mut pending);
    resolve_type_synonyms_and_subsets(&mut ctx, &pending);
    refresh_cached_export_views(&mut ctx);
    populate_signatures(&mut ctx, &pending);
    refresh_cached_export_views(&mut ctx);
    populate_export_member_sigs(&mut ctx, &pending);
    check_extends_and_overrides(&mut ctx);
    let signature_errors = ctx.diagnostics.len();
    resolve_all_bodies(&mut ctx, &pending, opts);
    let mut body_errors = signature_errors..ctx.diagnostics.len();
    passes::pretype::solve_deferred_members(&mut ctx);
    ctx.unifier.bind_open_reals();
    passes::operands::check_deferred_operands(&mut ctx);
    if ctx.type_system_refresh {
        // The refreshed resolver confirms operands within their enclosing member.
        body_errors.end = ctx.diagnostics.len();
    }
    ctx.program.included_files.clone_from(&ctx.included_files);
    ctx.program.next_local_id = ctx.next_local_id();
    passes::expr_resolve::infer_remaining_cast_types(&mut ctx);
    crate::validate::solve_type_bounds(&mut ctx);
    let resolver_errors = ctx.diagnostics.len();
    crate::validate::validate_pre_finalize(&mut ctx, &pending, opts);
    let underspecified = crate::validate::underspecified_types(&ctx, &pending);
    finalize_program_types(&mut ctx);
    passes::refine_modules::record_replaced_defs(&mut ctx, &pending);
    crate::validate::validate_program(&mut ctx, &pending, opts);
    if ctx.diagnostics.is_empty() {
        for (span, message) in underspecified {
            ctx.error(span, message);
        }
    }
    let phases = passes::shadow::ErrorPhases::new(&ctx.diagnostics, resolver_errors, body_errors);
    crate::validate::skip_dependent_modules(&mut ctx, &pending, units);
    let is_resolved = ctx.diagnostics.is_empty();
    if is_resolved {
        passes::refine_modules::check_replacements(&mut ctx, &pending);
    }
    ctx.program.next_def_id = ctx.next_def_id();
    ctx.program.next_local_id = ctx.next_local_id();
    let found = passes::warnings::find_body_warnings(&ctx, units);
    let constructors = if ctx.diagnostics.is_empty() {
        passes::bare_patterns::find_bare_patterns(&ctx, units)
    } else {
        Vec::new()
    };
    let matches = passes::redundant_branches::find_redundant_branches(&ctx);
    let triggers = if opts.manual_triggers {
        Vec::new()
    } else {
        let (warnings, missing) = passes::triggers::trigger_diagnostics(&ctx);
        ctx.program.missing_choice_triggers = missing;
        warnings
    };
    let late = passes::shadow::LateWarnings {
        triggers,
        matches,
        precedence: passes::precedence::find_precedence_warnings(&ctx, units),
        phases,
        inference: found.inference,
        limit: match opts.resource_limit {
            None | Some(0) => "timeLimit",
            Some(_) => "rlimit",
        },
        empty_datatypes: passes::warnings::find_empty_datatypes(&ctx),
        loops: found.loops,
        induction: std::mem::take(&mut ctx.induction_warnings),
        constructors,
        linter: found.linter,
    };
    // Dafny looks at the replacements after all modules, so these errors come after the warnings.
    let replacement_errors = if is_resolved {
        std::mem::take(&mut ctx.diagnostics)
    } else {
        Vec::new()
    };
    passes::shadow::finish_warnings(&mut ctx, units, &pending.module_spans, late);
    let modules = &ctx.program.refining_modules;
    let locate = |diagnostics: Vec<Diagnostic>| -> Vec<Diagnostic> {
        (diagnostics.into_iter())
            .map(|d| d.with_refining_module(modules))
            .collect()
    };
    let has_errors = !is_resolved || !replacement_errors.is_empty();
    ctx.warnings.extend(replacement_errors);
    let warnings = locate(ctx.warnings);
    if has_errors {
        return Err(warnings);
    }
    ctx.program.warnings = warnings;
    ctx.program.call_tokens = std::mem::take(&mut ctx.call_tokens);

    Ok(ctx.program)
}

#[allow(clippy::too_many_lines)]
fn finalize_program_types(ctx: &mut ResolverCtx) {
    let unifier = &ctx.unifier;
    let late_consts = &ctx.late_consts;
    let widened = &widened_types(unifier, &ctx.provisional_types);
    let fin = Finalizer {
        unifier,
        keep: HashSet::new(),
        late_consts,
        widened,
    };
    for s in &mut ctx.program.subsets {
        fin.ty(&mut s.base);
        fin.ty(&mut s.binder.ty);
        fin.expr(&mut s.constraint);
        if let Some(w) = s.witness.expr_mut() {
            fin.expr(w);
        }
    }
    for n in &mut ctx.program.newtypes {
        fin.ty(&mut n.base);
        fin.tys(&mut n.extends);
        fin.vars(&mut n.binder);
        fin.exprs(&mut n.constraint);
        if let Some(w) = n.witness.expr_mut() {
            fin.expr(w);
        }
    }
    for c in &mut ctx.program.classes {
        fin.tys(&mut c.extends);
        fin.tys(c.fields.iter_mut().map(|f| &mut f.ty));
        fin.stmts(c.iterator_body.iter_mut().flatten());
        fin.exprs(c.yield_ensures.iter_mut().map(|s| &mut s.expr));
        fin.exprs(&mut c.iterator_reads);
        fin.exprs(&mut c.iterator_modifies);
        fin.exprs(&mut c.iterator_decreases);
    }
    for t in &mut ctx.program.traits {
        fin.tys(&mut t.extends);
        fin.tys(t.fields.iter_mut().map(|f| &mut f.ty));
    }
    for c in &mut ctx.program.consts {
        fin.ty(&mut c.ty);
        fin.exprs(&mut c.init);
    }
    for o in &mut ctx.program.opaques {
        fin.tys(&mut o.extends);
    }
    for d in &mut ctx.program.datatypes {
        fin.tys(&mut d.extends);
        for p in d.ctors.iter_mut().flat_map(|c| &mut c.params) {
            fin.ty(&mut p.ty);
            fin.exprs(p.default.as_deref_mut());
        }
    }
    for f in &mut ctx.program.functions {
        let fin = Finalizer::keeping_param_proxies(unifier, late_consts, widened, &f.params);
        fin.params(&mut f.params);
        fin.ty(&mut f.return_ty);
        fin.vars(&mut f.return_var);
        fin.exprs(&mut f.body);
        fin.exprs(
            f.requires
                .iter_mut()
                .chain(&mut f.ensures)
                .map(|s| &mut s.expr),
        );
        fin.exprs(&mut f.reads);
        fin.decreases(&mut f.decreases);
        fin.stmts(f.by_method.iter_mut().flatten());
    }
    for m in &mut ctx.program.methods {
        let fin = Finalizer::keeping_param_proxies(unifier, late_consts, widened, &m.params);
        if let Some(groups) = ctx.program.induction_triggers.get_mut(&m.id) {
            fin.exprs(groups.iter_mut().flatten());
        }
        fin.params(&mut m.params);
        fin.vars(&mut m.returns);
        fin.exprs(
            m.requires
                .iter_mut()
                .chain(&mut m.ensures)
                .map(|s| &mut s.expr),
        );
        fin.exprs(m.reads.iter_mut().chain(&mut m.modifies));
        fin.decreases(&mut m.decreases);
        fin.stmts(m.body.iter_mut().flatten());
    }
}

/// For the position of an expression: the type that it got early, and its last type.
type WidenedTypes = HashMap<Span, Vec<(Ty, Ty)>>;

/// The expressions of [`ResolverCtx::provisional_types`] whose type changed after it was read.
fn widened_types(
    unifier: &model::unify::TypeUnifier,
    provisional: &[(Span, Ty, Ty)],
) -> WidenedTypes {
    let mut widened = WidenedTypes::new();
    for (span, early, inferred) in provisional {
        let last = unifier.resolve(inferred);
        if last != unifier.resolve(early) {
            widened
                .entry(*span)
                .or_default()
                .push((early.clone(), last));
        }
    }
    widened
}

/// Writes solved types back into the HIR, defaulting unsolved proxies outside `keep` to `int`.
struct Finalizer<'u> {
    unifier: &'u model::unify::TypeUnifier,
    keep: HashSet<u32>,
    /// See [`ResolverCtx::late_consts`].
    late_consts: &'u [LateConst],
    widened: &'u WidenedTypes,
}

impl<'u> Finalizer<'u> {
    fn keeping_param_proxies(
        unifier: &'u model::unify::TypeUnifier,
        late_consts: &'u [LateConst],
        widened: &'u WidenedTypes,
        params: &[VarDeclHir],
    ) -> Self {
        let mut keep = HashSet::new();
        for p in params {
            unifier.resolve(&p.ty).collect_proxy_ids(&mut keep);
        }
        Self {
            unifier,
            keep,
            late_consts,
            widened,
        }
    }

    fn ty(&self, ty: &mut Ty) {
        *ty = self.unifier.resolve(ty).default_proxies(&self.keep);
    }

    fn tys<'a>(&self, tys: impl IntoIterator<Item = &'a mut Ty>) {
        for t in tys {
            self.ty(t);
        }
    }

    fn vars<'a>(&self, vars: impl IntoIterator<Item = &'a mut VarDeclHir>) {
        for v in vars {
            self.ty(&mut v.ty);
        }
    }

    fn params(&self, params: &mut [VarDeclHir]) {
        for p in params {
            self.ty(&mut p.ty);
            self.exprs(p.default.as_deref_mut());
        }
    }

    fn exprs<'a>(&self, exprs: impl IntoIterator<Item = &'a mut TypedExpr>) {
        for e in exprs {
            self.expr(e);
        }
    }

    fn decreases(&self, decreases: &mut [TypedDecreases]) {
        for d in decreases {
            if let TypedDecreases::Expr(e) = d {
                self.expr(e);
            }
        }
    }

    /// Replaces the read of a member of a receiver whose type was not known when the read was
    /// resolved, if the member is a const.
    fn late_const(&self, expr: &mut TypedExpr) {
        let TypedExprKind::FieldRead {
            receiver,
            owner: None,
            field,
        } = &expr.kind
        else {
            return;
        };
        let rec_ty = self.unifier.resolve(&receiver.ty);
        if let Some(late) = self
            .late_consts
            .iter()
            .find(|l| l.name == *field && self.unifier.resolve(&l.rec_ty) == rec_ty)
        {
            expr.kind = TypedExprKind::ConstRef(
                late.id,
                late.name.clone(),
                (!late.is_static).then(|| receiver.clone()),
                late.owner_args.clone(),
            );
        }
    }

    #[allow(clippy::too_many_lines)]
    fn expr(&self, expr: &mut TypedExpr) {
        self.late_const(expr);
        if let Some((_, last)) = self
            .widened
            .get(&expr.span)
            .and_then(|types| types.iter().find(|(early, _)| *early == expr.ty))
        {
            expr.ty = last.clone();
        }
        self.ty(&mut expr.ty);
        match &mut expr.kind {
            TypedExprKind::Tuple(xs)
            | TypedExprKind::SeqDisplay(xs)
            | TypedExprKind::SetDisplay { elems: xs, .. }
            | TypedExprKind::MultiSetDisplay(xs)
            | TypedExprKind::Unchanged { exprs: xs, .. } => self.exprs(xs),
            TypedExprKind::DatatypeCtor {
                type_args, args, ..
            }
            | TypedExprKind::NewObject {
                type_args, args, ..
            } => {
                self.tys(type_args);
                self.exprs(args);
            }
            TypedExprKind::Cast { expr: e, to: ty }
            | TypedExprKind::IsType {
                expr: e,
                target: ty,
            } => {
                self.ty(ty);
                self.expr(e);
            }
            TypedExprKind::Unary { expr: e, .. }
            | TypedExprKind::Cardinality(e)
            | TypedExprKind::TupleIndex { receiver: e, .. }
            | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
            | TypedExprKind::DatatypeDestructor { receiver: e, .. }
            | TypedExprKind::MultiSetFrom(e)
            | TypedExprKind::MapMember { receiver: e, .. }
            | TypedExprKind::RealFloor(e)
            | TypedExprKind::Old { expr: e, .. }
            | TypedExprKind::Fresh { expr: e, .. }
            | TypedExprKind::Allocated(e)
            | TypedExprKind::Assigned(e)
            | TypedExprKind::FieldRead { receiver: e, .. }
            | TypedExprKind::ArrayLength { receiver: e, .. } => self.expr(e),
            TypedExprKind::ConstRef(_, _, receiver, owner_args) => {
                self.exprs(receiver.as_deref_mut());
                self.tys(owner_args);
            }
            TypedExprKind::Binary { left, right, .. } => {
                self.expr(left);
                self.expr(right);
            }
            TypedExprKind::PrefixEq { k, left, right, .. } => {
                self.expr(k);
                self.expr(left);
                self.expr(right);
            }
            TypedExprKind::ChainedRel { first, ops } => {
                self.expr(first);
                self.exprs(ops.iter_mut().map(|(_, r)| r));
            }
            TypedExprKind::SeqComprehension { len, init } => {
                self.expr(len);
                self.expr(init);
            }
            TypedExprKind::MapDisplay { entries, .. } => {
                for (k, v) in entries {
                    self.expr(k);
                    self.expr(v);
                }
            }
            TypedExprKind::SetComprehension {
                binders,
                range,
                term,
                map_val,
                triggers,
                ..
            } => {
                self.vars(binders);
                self.exprs(range.as_deref_mut());
                self.exprs(term.as_deref_mut());
                self.exprs(map_val.as_deref_mut());
                self.exprs(triggers.iter_mut().flatten());
            }
            TypedExprKind::DatatypeUpdate {
                receiver, updates, ..
            } => {
                self.expr(receiver);
                self.exprs(updates.iter_mut().map(|(_, v)| v));
            }
            TypedExprKind::FunctionCall {
                owner_args,
                type_args,
                receiver,
                prefix_k,
                args,
                ..
            } => {
                self.tys(owner_args.iter_mut().chain(type_args));
                self.exprs(receiver.as_deref_mut());
                self.exprs(prefix_k.as_deref_mut());
                self.exprs(args);
            }
            TypedExprKind::Apply { callee, args }
            | TypedExprKind::ArrowRequires { callee, args }
            | TypedExprKind::ArrowReads { callee, args } => {
                self.expr(callee);
                self.exprs(args);
            }
            TypedExprKind::Index { receiver, indices } => {
                self.expr(receiver);
                self.exprs(indices);
            }
            TypedExprKind::IndexUpdate {
                receiver,
                index,
                value,
            } => {
                self.expr(receiver);
                self.expr(index);
                self.expr(value);
            }
            TypedExprKind::Slice {
                receiver,
                start,
                end,
            } => {
                self.expr(receiver);
                self.exprs(start.as_deref_mut());
                self.exprs(end.as_deref_mut());
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.expr(cond);
                self.expr(then_branch);
                self.expr(else_branch);
            }
            TypedExprKind::Let {
                vars, rhs, body, ..
            } => {
                self.vars(vars);
                self.exprs(rhs);
                self.expr(body);
            }
            TypedExprKind::Match { scrutinee, cases } => {
                self.expr(scrutinee);
                for c in cases {
                    self.pattern(&mut c.pattern);
                    self.expr(&mut c.body);
                }
            }
            TypedExprKind::Quantifier {
                binders,
                range,
                body,
                triggers,
                ..
            } => {
                self.vars(binders);
                self.exprs(range.as_deref_mut());
                self.expr(body);
                self.exprs(triggers.iter_mut().flatten());
            }
            TypedExprKind::Lambda {
                params,
                requires,
                reads,
                body,
                ..
            } => {
                self.vars(params);
                self.exprs(requires);
                self.exprs(reads);
                self.expr(body);
            }
            TypedExprKind::StmtExpr { stmt, expr } => {
                self.stmt(stmt);
                self.expr(expr);
            }
            TypedExprKind::NewArray {
                elem_ty,
                dims,
                init,
            } => {
                self.ty(elem_ty);
                self.exprs(dims);
                self.exprs(init.as_deref_mut());
            }
            TypedExprKind::MemLoc {
                receiver, indices, ..
            } => {
                self.exprs(receiver.as_deref_mut());
                self.exprs(indices);
            }
            TypedExprKind::FpBuiltin(_, _, args) => self.exprs(args),
            TypedExprKind::BoolLit(_)
            | TypedExprKind::IntLit(_)
            | TypedExprKind::RealLit(_)
            | TypedExprKind::ApproxLit { .. }
            | TypedExprKind::FpConst(..)
            | TypedExprKind::CharLit(..)
            | TypedExprKind::StringLit(..)
            | TypedExprKind::Local(_, _)
            | TypedExprKind::This
            | TypedExprKind::Null
            | TypedExprKind::Error
            | TypedExprKind::Unreachable => {}
        }
    }

    fn pattern(&self, pat: &mut TypedPattern) {
        match pat {
            TypedPattern::Wildcard(t, _) => self.ty(t),
            TypedPattern::Var(v) => self.ty(&mut v.ty),
            TypedPattern::Lit(e) => self.expr(e),
            TypedPattern::Ctor {
                type_args,
                args,
                ty,
                ..
            } => {
                self.ty(ty);
                self.tys(type_args);
                for a in args {
                    self.pattern(a);
                }
            }
            TypedPattern::Tuple { elems, ty, .. } => {
                self.ty(ty);
                for e in elems {
                    self.pattern(e);
                }
            }
            TypedPattern::Or {
                left, right, ty, ..
            } => {
                self.ty(ty);
                self.pattern(left);
                self.pattern(right);
            }
        }
    }

    fn assign_lhs<'a>(&self, lhs: impl IntoIterator<Item = &'a mut TypedAssignLhs>) {
        for l in lhs {
            match l {
                TypedAssignLhs::Local(_, _, ty, _) => self.ty(ty),
                TypedAssignLhs::Field { receiver, ty, .. } => {
                    self.expr(receiver);
                    self.ty(ty);
                }
                TypedAssignLhs::Index {
                    receiver,
                    indices,
                    ty,
                    ..
                } => {
                    self.expr(receiver);
                    self.exprs(indices);
                    self.ty(ty);
                }
            }
        }
    }

    fn assign_rhs(&self, rhs: &mut [TypedAssignRhs]) {
        for r in rhs {
            if let TypedAssignRhs::Expr(e) = r {
                self.expr(e);
            }
        }
    }

    fn stmts<'a>(&self, stmts: impl IntoIterator<Item = &'a mut TypedStmt>) {
        for s in stmts {
            self.stmt(s);
        }
    }

    #[allow(clippy::too_many_lines)]
    fn stmt(&self, stmt: &mut TypedStmt) {
        match &mut stmt.kind {
            TypedStmtKind::Block(xs) => self.stmts(xs),
            TypedStmtKind::Opaque {
                modifies,
                ensures,
                body,
            } => {
                self.exprs(modifies.iter_mut());
                self.exprs(ensures.iter_mut().map(|s| &mut s.expr));
                self.stmts(body);
            }
            TypedStmtKind::VarDecl { vars, init } => {
                self.vars(vars);
                match init {
                    Some(TypedVarInit::Assign(rhs)) => self.assign_rhs(rhs),
                    Some(TypedVarInit::SuchThat { predicate, .. }) => self.expr(predicate),
                    None => {}
                }
            }
            TypedStmtKind::Assign { lhs, rhs } => {
                self.assign_lhs(lhs);
                self.assign_rhs(rhs);
            }
            TypedStmtKind::AssignSuchThat { lhs, predicate } => {
                self.assign_lhs(lhs);
                self.expr(predicate);
            }
            TypedStmtKind::MethodCall {
                owner_args,
                type_args,
                receiver,
                prefix_k,
                args,
                outs,
                by_block,
                ..
            } => {
                self.tys(owner_args.iter_mut().chain(type_args));
                self.exprs(receiver);
                self.exprs(prefix_k.as_deref_mut());
                self.exprs(args);
                self.assign_lhs(outs);
                self.stmts(by_block.iter_mut().flatten());
            }
            TypedStmtKind::ExprStmt(e)
            | TypedStmtKind::Assume { expr: e, .. }
            | TypedStmtKind::AssumeWf { expr: e } => self.expr(e),
            TypedStmtKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.exprs(cond);
                self.stmts(then_branch);
                self.stmts(else_branch.as_deref_mut());
            }
            TypedStmtKind::IfCase { cases } => {
                for (g, b, _) in cases {
                    self.expr(g);
                    self.stmts(b);
                }
            }
            TypedStmtKind::While {
                cond,
                invariants,
                decreases,
                modifies,
                body,
            } => {
                self.exprs(cond);
                self.exprs(invariants.iter_mut().map(|i| &mut i.expr));
                self.decreases(decreases);
                self.exprs(modifies);
                self.stmts(body.iter_mut().flatten());
            }
            TypedStmtKind::For {
                var,
                start,
                end,
                invariants,
                decreases,
                modifies,
                body,
                ..
            } => {
                self.ty(&mut var.ty);
                self.expr(start);
                self.exprs(end);
                self.exprs(invariants.iter_mut().map(|i| &mut i.expr));
                self.decreases(decreases);
                self.exprs(modifies);
                self.stmts(body.iter_mut().flatten());
            }
            TypedStmtKind::Match { scrutinee, cases } => {
                self.expr(scrutinee);
                for c in cases {
                    self.pattern(&mut c.pattern);
                    self.stmts(&mut c.body);
                }
            }
            TypedStmtKind::Assert { expr, by_block, .. } => {
                self.expr(expr);
                self.stmts(by_block.iter_mut().flatten());
            }
            TypedStmtKind::Expect { expr, msg } => {
                self.expr(expr);
                self.exprs(msg);
            }
            TypedStmtKind::Calc {
                default_op_k,
                lines,
                ..
            } => {
                self.exprs(default_op_k);
                for l in lines {
                    self.expr(&mut l.expr);
                    self.exprs(&mut l.op_k);
                    self.stmts(l.hints.iter_mut().flatten());
                }
            }
            TypedStmtKind::Forall {
                binders,
                range,
                ensures,
                body,
            } => {
                self.vars(binders);
                self.exprs(range);
                self.exprs(ensures);
                self.stmts(body.iter_mut().flatten());
            }
            TypedStmtKind::Return { values: xs }
            | TypedStmtKind::Print(xs)
            | TypedStmtKind::Modify { frames: xs, .. }
            | TypedStmtKind::Yield(xs) => self.exprs(xs),
            TypedStmtKind::Label { stmt: inner, .. } => self.stmt(inner),
            TypedStmtKind::Reveal { consts, .. } => self.exprs(consts),
            TypedStmtKind::ConstructorDivider
            | TypedStmtKind::Hide { .. }
            | TypedStmtKind::Break { .. }
            | TypedStmtKind::Continue { .. } => {}
        }
    }
}

fn collect_module_spans(decls: &[bayleaf_syntax::TopDecl], out: &mut Vec<bayleaf_core::Span>) {
    for decl in decls {
        if let bayleaf_syntax::TopDecl::Module(module) = decl {
            out.push(module.span);
            collect_module_spans(&module.decls, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use bayleaf_core::SourceMap;
    use bayleaf_syntax::load_program_with_includes;

    use super::*;

    #[test]
    fn resolves_option_match_and_recursive_fn() {
        let src = r"
datatype Option<T> = None | Some(value: T)
function UnwrapOr(x: Option<int>, d: int): int {
  match x {
    case None => d
    case Some(v) => v
  }
}
lemma Test(x: Option<int>)
  ensures x.Some? ==> UnwrapOr(x, 0) == x.value
{}
";
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        assert_eq!(loaded.diagnostics, Vec::new());
        let resolved = resolve_units(&loaded.units, &opts).expect("must resolve");
        assert_eq!(resolved.datatypes.len(), 1);
        assert_eq!(resolved.functions.len(), 1);
        assert_eq!(resolved.methods.len(), 1);
    }

    #[test]
    fn reports_unresolved_identifier() {
        let src = "function Foo(): int { missing_var }";
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        let err = resolve_units(&loaded.units, &opts).expect_err("must fail");
        assert_ne!(err, Vec::new());
    }

    fn resolve_src(src: &str) -> Result<ResolvedProgram, Vec<String>> {
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        assert_eq!(loaded.diagnostics, Vec::new());
        resolve_units(&loaded.units, &opts)
            .map_err(|ds| ds.into_iter().map(|d| d.message).collect())
    }

    #[test]
    fn equality_is_checked_only_for_type_parameters_that_require_it() {
        let src = "
datatype F = F(f: int -> int)
datatype Plain<T> = Plain(t: T)
datatype Eq<T(==)> = Eq(t: T)
method Ok(p: Plain<F>) {}
";
        resolve_src(src).expect("must resolve");
        let errs =
            resolve_src(&format!("{src}method Bad(p: Eq<F>) {{}}\n")).expect_err("must fail");
        assert_eq!(
            errs,
            ["type parameter (T) passed to type Eq must support equality (got F)"]
        );
    }

    #[test]
    fn export_views_reveal_constructors_by_item_kind() {
        let src = "
module A {
  export Rev reveals D
  export Prov provides D
  export All reveals *
  datatype D = X | Y(n: int)
}
";
        for (set, constructor_visible) in [("Rev", true), ("All", true), ("Prov", false)] {
            let user = format!(
                "{src}module B {{\n  import opened A`{set}\n  function F(): A.D {{ Y(1) }}\n}}\n"
            );
            assert_eq!(resolve_src(&user).is_ok(), constructor_visible, "{set}");
        }
    }

    #[test]
    fn failed_method_lookup_leaves_no_trace_of_the_receiver() {
        // `Get` is a method of `Other` only, so `....Get()` is first tried as a method call. The
        // receivers create and bind proxies before the lookup fails, and one has its own scope.
        let src = "
class Other { method Get() returns (r: int) { r := 0; } }
datatype Box<T> = Box(t: T) {
  function Get(): T { t }
}
function Id<T>(x: T): T { x }
method M(b: Box<nat>) returns (r: int, s: int, o: int) {
  var x := 5;
  r := Id(Box(x)).Get();
  s := (var y := b; Box(y.t)).Get();
  var other := new Other;
  o := other.Get();
}
";
        let resolved = resolve_src(src).expect("must resolve");
        let m = resolved
            .methods
            .iter()
            .find(|m| m.name == "M")
            .expect("method M");
        let body = format!("{:?}", m.body);
        assert!(!body.contains("Proxy("), "{body}");
        assert_eq!(body.matches("MethodCall {").count(), 1, "{body}");

        let errs = resolve_src(&src.replace("Id(Box(x)).Get()", "Id(true).Get()"))
            .expect_err("bool has no member Get");
        assert_eq!(errs, ["unresolved method/function 'Get' on 'bool'"]);
    }

    #[test]
    fn member_lookup_keeps_declaration_order_and_inheritance() {
        let src = "
trait Parent { const k: int  function G(x: int): bool { x > k } }
class C extends Parent {
  const c: nat
  function F(x: int): int { x + c }
  method Use() returns (a: int, b: bool, f: int -> int) {
    a := this.F(k) + this.c;
    b := this.G(a);
    f := this.F;
  }
}
";
        resolve_src(src).expect("must resolve");
    }
}
