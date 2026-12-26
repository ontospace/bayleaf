//! Finds type arguments that only the bound of their type parameter determines.
//!
//! For `method M<Y extends Trait<string>>(y: Y)`, the call `M(new C(v))` gives `string` to the type
//! parameter of `class C<R> extends Trait<R>` if `v` has no type of its own.

use crate::model::hir::{TypeParamHir, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty};

use super::ghost::parent_instance;
use super::visitor::{HirVisitor, walk_expr, walk_stmt};

/// The type arguments with their type parameters, for each use of a declaration with bounds.
struct Instances<'a> {
    ctx: &'a ResolverCtx,
    found: Vec<Vec<(u32, Ty)>>,
}

impl Instances<'_> {
    fn add(&mut self, params: Option<&Vec<TypeParamHir>>, args: &[Ty]) {
        let params = params.map_or(&[][..], Vec::as_slice);
        let bounds = &self.ctx.program.type_param_bounds;
        if params.iter().any(|p| bounds.contains_key(&p.id)) {
            let ids = params.iter().map(|p| p.id);
            self.found.push(ids.zip(args.iter().cloned()).collect());
        }
    }
}

impl HirVisitor for Instances<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        let ctx = self.ctx;
        match &expr.kind {
            TypedExprKind::FunctionCall {
                func, type_args, ..
            } => self.add(ctx.function(*func).map(|f| &f.type_params), type_args),
            TypedExprKind::DatatypeCtor {
                datatype,
                type_args,
                ..
            } => self.add(ctx.datatype(*datatype).map(|d| &d.type_params), type_args),
            TypedExprKind::NewObject {
                class_id: Some(class),
                type_args,
                ..
            } => self.add(ctx.class_decl(*class).map(|c| &c.type_params), type_args),
            _ => {}
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        if let TypedStmtKind::MethodCall {
            method, type_args, ..
        } = &stmt.kind
        {
            let method = self.ctx.method(*method);
            self.add(method.map(|m| &m.type_params), type_args);
        }
        walk_stmt(self, stmt);
    }
}

pub fn solve_type_bounds(ctx: &mut ResolverCtx) {
    if !ctx.type_system_refresh || ctx.program.type_param_bounds.is_empty() {
        return;
    }
    let mut instances = Instances {
        ctx,
        found: Vec::new(),
    };
    for function in &ctx.program.functions {
        function.body.iter().for_each(|b| instances.visit_expr(b));
    }
    for method in &ctx.program.methods {
        let body = method.body.iter().flatten();
        body.for_each(|s| instances.visit_stmt(s));
    }
    let found = instances.found;
    for args in found {
        for (param, arg) in &args {
            let bounds = ctx.program.type_param_bounds.get(param).cloned();
            for bound in bounds.into_iter().flatten() {
                let bound = bound.substitute_params(&args);
                let arg = ctx.unifier.resolve(arg);
                if matches!(arg, Ty::Proxy(_)) {
                    ctx.unifier.unify(&arg, &bound);
                } else if has_proxies(&arg)
                    && let Some(parent) = instance_of(ctx, &arg, &bound)
                {
                    ctx.unifier.unify(&parent, &bound);
                }
            }
        }
    }
}

/// The parent of `ty` that is an instance of the trait in `bound`.
fn instance_of(ctx: &ResolverCtx, ty: &Ty, bound: &Ty) -> Option<Ty> {
    let Ty::Trait { id: target, .. } = bound else {
        return None;
    };
    let (Ty::Class { id, args, .. } | Ty::Trait { id, args, .. } | Ty::Datatype { id, args, .. }) =
        ty
    else {
        return None;
    };
    let (params, extends) = declaration(ctx, *id)?;
    if id == target {
        return Some(ty.clone());
    }
    let mapping: Vec<(u32, Ty)> = (params.iter().map(|p| p.id))
        .zip(args.iter().cloned())
        .collect();
    let parent = parent_instance(ctx, extends, *target, &mut std::collections::HashSet::new())?;
    Some(parent.substitute_params(&mapping))
}

fn declaration(ctx: &ResolverCtx, id: DefId) -> Option<(&[TypeParamHir], &[Ty])> {
    if let Some(class) = ctx.class_decl(id) {
        Some((&class.type_params, &class.extends))
    } else if let Some(decl) = ctx.trait_decl(id) {
        Some((&decl.type_params, &decl.extends))
    } else {
        let datatype = ctx.datatype(id)?;
        Some((&datatype.type_params, &datatype.extends))
    }
}

fn has_proxies(ty: &Ty) -> bool {
    let mut found = std::collections::HashSet::new();
    ty.collect_proxy_ids(&mut found);
    !found.is_empty()
}
