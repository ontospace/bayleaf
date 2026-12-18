use std::collections::{HashMap, HashSet};

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_syntax::{ArrowKind, Expr, MethodKind, SpecClause, Stmt, TopDecl};

use crate::decl_resolve::PendingUnits;
use crate::hir::{
    TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr, TypedExprKind, TypedPattern,
    TypedStmt, TypedStmtKind, TypedVarInit,
};
use crate::scope::ResolverCtx;
use crate::types::{DefId, Ty};

/// Post-resolution semantic validation pass over non-included user declarations.
pub fn validate_program(ctx: &mut ResolverCtx, pending: &PendingUnits, opts: &DafnyOptions) {
    let meta = ValidationMeta::collect(ctx, pending);
    let mut diags: Vec<(Span, String)> = Vec::new();

    check_duplicate_members(ctx, pending, &mut diags);
    check_default_param_order(pending, &mut diags);
    check_diamond_trait_bodies(ctx, pending, &mut diags);
    check_datatype_positivity(ctx, pending, &mut diags);
    check_resolved_bodies_and_specs(ctx, pending, &meta, &mut diags);
    check_ast_extract_counts(ctx, pending, &mut diags);
    crate::validate_semantic::validate_batch2(ctx, pending, opts, &mut diags);
    crate::validate_batch3::validate_batch3(ctx, pending, opts, &mut diags);

    for (span, msg) in diags {
        ctx.error(span, msg);
    }
}

struct ValidationMeta {
    fn_arity: HashMap<DefId, (usize, usize)>,
    method_arity: HashMap<DefId, (usize, usize)>,
    ctor_arity: HashMap<(DefId, usize), (usize, usize)>,
    lambdas_with_reads: HashSet<Span>,
}

impl ValidationMeta {
    #[allow(clippy::too_many_lines)]
    fn collect(ctx: &ResolverCtx, pending: &PendingUnits) -> Self {
        let mut fn_arity: HashMap<DefId, (usize, usize)> = HashMap::new();
        for f in &ctx.program.functions {
            fn_arity.insert(f.id, (f.params.len(), f.params.len()));
        }
        for pf in &pending.functions {
            let max = pf.decl.params.len();
            let min = pf
                .decl
                .params
                .iter()
                .filter(|p| p.default.is_none())
                .count();
            fn_arity.insert(pf.id, (min, max));
        }

        let mut method_arity: HashMap<DefId, (usize, usize)> = HashMap::new();
        for m in &ctx.program.methods {
            method_arity.insert(m.id, (m.params.len(), m.params.len()));
        }
        for pm in &pending.methods {
            let max = pm.decl.params.len();
            let min = pm
                .decl
                .params
                .iter()
                .filter(|p| p.default.is_none())
                .count();
            method_arity.insert(pm.id, (min, max));
        }

        // Propagate inherited default-parameter minimums across module/type refinements.
        let mut fn_by_key: HashMap<(usize, Option<DefId>, &str), DefId> = HashMap::new();
        for pf in &pending.functions {
            fn_by_key.insert(
                (
                    pf.mod_idx,
                    pf.enclosing_datatype,
                    pf.decl.name.name.as_str(),
                ),
                pf.id,
            );
        }
        let mut m_by_key: HashMap<(usize, Option<DefId>, &str), DefId> = HashMap::new();
        for pm in &pending.methods {
            if let Some(mname) = &pm.decl.name {
                m_by_key.insert(
                    (pm.mod_idx, pm.enclosing_datatype, mname.name.as_str()),
                    pm.id,
                );
            }
        }
        for _ in 0..4 {
            for &(child_mod, parent_mod) in &pending.resolved_refinements {
                for pf in &pending.functions {
                    if pf.mod_idx != child_mod {
                        continue;
                    }
                    let parent_owner = pf
                        .enclosing_datatype
                        .and_then(|cid| ctx.program.refined_type_parents.get(&cid).copied())
                        .or(pf.enclosing_datatype);
                    if let Some(&pid) = fn_by_key
                        .get(&(parent_mod, parent_owner, pf.decl.name.name.as_str()))
                        .or_else(|| fn_by_key.get(&(parent_mod, None, pf.decl.name.name.as_str())))
                        && let Some(&(pmin, _)) = fn_arity.get(&pid)
                        && let Some((cmin, _)) = fn_arity.get_mut(&pf.id)
                    {
                        *cmin = (*cmin).min(pmin);
                    }
                }
                for pm in &pending.methods {
                    if pm.mod_idx != child_mod {
                        continue;
                    }
                    let Some(mname) = &pm.decl.name else {
                        continue;
                    };
                    let parent_owner = pm
                        .enclosing_datatype
                        .and_then(|cid| ctx.program.refined_type_parents.get(&cid).copied())
                        .or(pm.enclosing_datatype);
                    if let Some(&pid) = m_by_key
                        .get(&(parent_mod, parent_owner, mname.name.as_str()))
                        .or_else(|| m_by_key.get(&(parent_mod, None, mname.name.as_str())))
                        && let Some(&(pmin, _)) = method_arity.get(&pid)
                        && let Some((cmin, _)) = method_arity.get_mut(&pm.id)
                    {
                        *cmin = (*cmin).min(pmin);
                    }
                }
            }
        }

        let mut ctor_arity: HashMap<(DefId, usize), (usize, usize)> = HashMap::new();
        for dt in &ctx.program.datatypes {
            for (cidx, c) in dt.ctors.iter().enumerate() {
                ctor_arity.insert((dt.id, cidx), (c.params.len(), c.params.len()));
            }
        }
        for pd in &pending.datatypes {
            for (cidx, c) in pd.decl.ctors.iter().enumerate() {
                let max = c.params.len();
                let min = c.params.iter().filter(|p| p.default.is_none()).count();
                ctor_arity.insert((pd.id, cidx), (min, max));
            }
        }

        let mut lambdas_with_reads = HashSet::new();
        for pf in &pending.functions {
            if let Some(body) = &pf.decl.body {
                collect_ast_lambdas_with_reads(body, &mut lambdas_with_reads);
            }
            if let Some(bm) = &pf.decl.by_method {
                collect_stmt_lambdas_with_reads(&bm.stmts, &mut lambdas_with_reads);
            }
        }
        for pm in &pending.methods {
            if let Some(body) = &pm.decl.body {
                collect_stmt_lambdas_with_reads(&body.stmts, &mut lambdas_with_reads);
            }
        }

        Self {
            fn_arity,
            method_arity,
            ctor_arity,
            lambdas_with_reads,
        }
    }
}

fn collect_ast_lambdas_with_reads(expr: &Expr, out: &mut HashSet<Span>) {
    match expr {
        Expr::Lambda {
            specs, body, span, ..
        } => {
            if specs
                .iter()
                .any(|sp| matches!(sp, SpecClause::Reads { .. }))
            {
                out.insert(*span);
            }
            for sp in specs {
                if let SpecClause::Requires { expr: r, .. } = sp {
                    collect_ast_lambdas_with_reads(r, out);
                }
            }
            collect_ast_lambdas_with_reads(body, out);
        }
        Expr::Apply { callee, args, .. } | Expr::Call { callee, args, .. } => {
            collect_ast_lambdas_with_reads(callee, out);
            for a in args {
                collect_ast_lambdas_with_reads(a, out);
            }
        }
        Expr::Binary { left, right, .. } => {
            collect_ast_lambdas_with_reads(left, out);
            collect_ast_lambdas_with_reads(right, out);
        }
        Expr::Unary { expr: e, .. }
        | Expr::Old { expr: e, .. }
        | Expr::Fresh { expr: e, .. }
        | Expr::Cardinality(e, _)
        | Expr::Paren(e, _)
        | Expr::Ghost(e, _)
        | Expr::As { expr: e, .. }
        | Expr::Is { expr: e, .. } => collect_ast_lambdas_with_reads(e, out),
        Expr::Member { receiver, .. } => collect_ast_lambdas_with_reads(receiver, out),
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_ast_lambdas_with_reads(cond, out);
            collect_ast_lambdas_with_reads(then_branch, out);
            collect_ast_lambdas_with_reads(else_branch, out);
        }
        Expr::Let { rhs, body, .. } => {
            for r in rhs {
                collect_ast_lambdas_with_reads(r, out);
            }
            collect_ast_lambdas_with_reads(body, out);
        }
        Expr::Match {
            scrutinee, cases, ..
        } => {
            collect_ast_lambdas_with_reads(scrutinee, out);
            for c in cases {
                collect_ast_lambdas_with_reads(&c.body, out);
            }
        }
        Expr::Tuple(es, _)
        | Expr::SeqDisplay(es, _)
        | Expr::SetDisplay { elems: es, .. }
        | Expr::MultisetDisplay { elems: es, .. } => {
            for e in es {
                collect_ast_lambdas_with_reads(e, out);
            }
        }
        Expr::StmtExpr { stmt, expr, .. } => {
            collect_stmt_lambdas_with_reads(std::slice::from_ref(stmt.as_ref()), out);
            collect_ast_lambdas_with_reads(expr, out);
        }
        _ => {}
    }
}

fn collect_stmt_lambdas_with_reads(stmts: &[Stmt], out: &mut HashSet<Span>) {
    for s in stmts {
        match s {
            Stmt::Block(b)
            | Stmt::While { body: Some(b), .. }
            | Stmt::For { body: Some(b), .. }
            | Stmt::Forall { body: Some(b), .. }
            | Stmt::Opaque { body: b, .. } => collect_stmt_lambdas_with_reads(&b.stmts, out),
            Stmt::VarDecl {
                init: Some(bayleaf_syntax::VarInit::Assign(rhs)),
                ..
            }
            | Stmt::Assign { rhs, .. } => {
                for r in rhs {
                    match r {
                        bayleaf_syntax::AssignRhs::Expr(e)
                        | bayleaf_syntax::AssignRhs::BindOrReturn(e) => {
                            collect_ast_lambdas_with_reads(e, out);
                        }
                        bayleaf_syntax::AssignRhs::Expect { expr, msg, .. } => {
                            collect_ast_lambdas_with_reads(expr, out);
                            if let Some(m) = msg {
                                collect_ast_lambdas_with_reads(m, out);
                            }
                        }
                        bayleaf_syntax::AssignRhs::New { .. }
                        | bayleaf_syntax::AssignRhs::Havoc(_) => {}
                    }
                }
            }
            Stmt::CallOrExpr { expr: e, .. } | Stmt::Assume { expr: e, .. } => {
                collect_ast_lambdas_with_reads(e, out);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                if let Some(c) = cond {
                    collect_ast_lambdas_with_reads(c, out);
                }
                collect_stmt_lambdas_with_reads(&then_branch.stmts, out);
                if let Some(eb) = else_branch {
                    collect_stmt_lambdas_with_reads(std::slice::from_ref(eb.as_ref()), out);
                }
            }
            Stmt::Match { cases, .. } => {
                for c in cases {
                    collect_stmt_lambdas_with_reads(&c.body, out);
                }
            }
            _ => {}
        }
    }
}

fn is_included_span(pending: &PendingUnits, span: Span) -> bool {
    pending.included_files.contains(&span.file)
}

fn check_duplicate_members(
    _ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    let check_members = |members: &[TopDecl], diags: &mut Vec<(Span, String)>| {
        let mut seen: HashSet<&str> = HashSet::new();
        for d in members {
            match d {
                TopDecl::Field(f) => {
                    for (name, _) in &f.names {
                        if !seen.insert(name.name.as_str()) {
                            diags
                                .push((name.span, format!("Duplicate member name: {}", name.name)));
                        }
                    }
                }
                TopDecl::Const(c) => {
                    if !seen.insert(c.name.name.as_str()) {
                        diags.push((c.span, format!("Duplicate member name: {}", c.name.name)));
                    }
                }
                TopDecl::Function(f) => {
                    if !seen.insert(f.name.name.as_str()) {
                        diags.push((f.span, format!("Duplicate member name: {}", f.name.name)));
                    }
                }
                TopDecl::Method(m) => {
                    if m.kind != MethodKind::Constructor
                        && let Some(mname) = &m.name
                        && !mname.name.is_empty()
                        && !seen.insert(mname.name.as_str())
                    {
                        diags.push((m.span, format!("Duplicate member name: {}", mname.name)));
                    }
                }
                _ => {}
            }
        }
    };

    for pc in &pending.classes {
        if !is_included_span(pending, pc.decl.span) {
            check_members(&pc.decl.members, diags);
        }
    }
    for pt in &pending.traits {
        if !is_included_span(pending, pt.decl.span) {
            check_members(&pt.decl.members, diags);
        }
    }
    for pd in &pending.datatypes {
        if is_included_span(pending, pd.decl.span) {
            continue;
        }
        let mut seen: HashSet<&str> = HashSet::new();
        for c in &pd.decl.ctors {
            if !seen.insert(c.name.name.as_str()) {
                diags.push((
                    c.span,
                    format!("Duplicate constructor name: {}", c.name.name),
                ));
            }
        }
        check_members(&pd.decl.members, diags);
    }
}

fn check_diamond_trait_bodies(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    let collect_trait_ancestors = |roots: &[Ty]| -> Vec<DefId> {
        let mut order = Vec::new();
        let mut seen = HashSet::new();
        let mut stack: Vec<DefId> = roots
            .iter()
            .filter_map(|ty| match ty.unwrap_subset_base() {
                Ty::Trait { id, .. } => Some(*id),
                _ => None,
            })
            .collect();
        while let Some(tid) = stack.pop() {
            if !seen.insert(tid) {
                continue;
            }
            order.push(tid);
            if let Some(t) = ctx.trait_decl(tid) {
                for ext in &t.extends {
                    if let Ty::Trait { id, .. } = ext.unwrap_subset_base() {
                        stack.push(*id);
                    }
                }
            }
        }
        order
    };

    let check_type = |extends: &[Ty],
                      span: Span,
                      owner_name: &str,
                      diags: &mut Vec<(Span, String)>| {
        if extends.len() < 2 {
            return;
        }
        let ancestors = collect_trait_ancestors(extends);
        // Map member name -> distinct concrete DefIds defined on ancestor traits
        let mut method_bodies: HashMap<&str, HashSet<DefId>> = HashMap::new();
        let mut func_bodies: HashMap<&str, HashSet<DefId>> = HashMap::new();
        for tid in ancestors {
            if let Some(tr) = ctx.trait_decl(tid) {
                for &mid in &tr.methods {
                    if let Some(m) = ctx.method(mid)
                        && m.body.is_some()
                    {
                        method_bodies
                            .entry(m.name.as_str())
                            .or_default()
                            .insert(mid);
                    }
                }
                for &fid in &tr.functions {
                    if let Some(f) = ctx.function(fid)
                        && f.body.is_some()
                    {
                        func_bodies.entry(f.name.as_str()).or_default().insert(fid);
                    }
                }
            }
        }
        for (name, defs) in method_bodies {
            if defs.len() > 1 {
                diags.push((
                    span,
                    format!(
                        "trait or class '{owner_name}' inherits a member named '{name}' with a body from two traits"
                    ),
                ));
            }
        }
        for (name, defs) in func_bodies {
            if defs.len() > 1 {
                diags.push((
                    span,
                    format!(
                        "trait or class '{owner_name}' inherits a member named '{name}' with a body from two traits"
                    ),
                ));
            }
        }
    };

    for t in &ctx.program.traits {
        if !is_included_span(pending, t.span) {
            check_type(&t.extends, t.span, &t.name, diags);
        }
    }
    for c in &ctx.program.classes {
        if !is_included_span(pending, c.span) {
            check_type(&c.extends, c.span, &c.name, diags);
        }
    }
}

fn check_datatype_positivity(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    for dt in &ctx.program.datatypes {
        if is_included_span(pending, dt.span) {
            continue;
        }
        for ctor in &dt.ctors {
            for p in &ctor.params {
                if ty_has_non_strict_self_ref(&p.ty, dt.id, false) {
                    diags.push((
                        p.span,
                        format!(
                            "using the type being defined ('{}') here violates strict positivity",
                            dt.name
                        ),
                    ));
                }
            }
        }
    }
}

fn ty_has_non_strict_self_ref(ty: &Ty, self_id: DefId, non_strict: bool) -> bool {
    match ty {
        Ty::Datatype { id, args, .. } => {
            if *id == self_id && non_strict {
                return true;
            }
            args.iter()
                .any(|a| ty_has_non_strict_self_ref(a, self_id, non_strict))
        }
        Ty::ISet(inner) => ty_has_non_strict_self_ref(inner, self_id, true),
        Ty::IMap(k, v) => {
            ty_has_non_strict_self_ref(k, self_id, true)
                || ty_has_non_strict_self_ref(v, self_id, non_strict)
        }
        Ty::Arrow { params, ret, .. } => {
            params
                .iter()
                .any(|p| ty_has_non_strict_self_ref(p, self_id, true))
                || ty_has_non_strict_self_ref(ret, self_id, non_strict)
        }
        Ty::Seq(t) | Ty::Set(t) | Ty::MultiSet(t) => {
            ty_has_non_strict_self_ref(t, self_id, non_strict)
        }
        Ty::Map(k, v) => {
            ty_has_non_strict_self_ref(k, self_id, non_strict)
                || ty_has_non_strict_self_ref(v, self_id, non_strict)
        }
        Ty::Tuple(elems) => elems
            .iter()
            .any(|e| ty_has_non_strict_self_ref(e, self_id, non_strict)),
        Ty::Subset { base, args, .. } => {
            ty_has_non_strict_self_ref(base, self_id, non_strict)
                || args
                    .iter()
                    .any(|a| ty_has_non_strict_self_ref(a, self_id, non_strict))
        }
        Ty::Opaque { args, .. } | Ty::Class { args, .. } | Ty::Trait { args, .. } => args
            .iter()
            .any(|a| ty_has_non_strict_self_ref(a, self_id, non_strict)),
        _ => false,
    }
}

struct BodyContext {
    in_constructor: bool,
    pure_lambda_locals: HashSet<crate::LocalId>,
}

#[allow(clippy::too_many_lines)]
fn check_resolved_bodies_and_specs(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) {
    for st in &ctx.program.subsets {
        if !is_included_span(pending, st.span) {
            let bctx = BodyContext {
                in_constructor: false,
                pure_lambda_locals: HashSet::new(),
            };
            validate_expr(ctx, meta, &bctx, &st.constraint, diags);
        }
    }
    for nt in &ctx.program.newtypes {
        if !is_included_span(pending, nt.span)
            && let Some(c) = &nt.constraint
        {
            let bctx = BodyContext {
                in_constructor: false,
                pure_lambda_locals: HashSet::new(),
            };
            validate_expr(ctx, meta, &bctx, c, diags);
        }
    }
    for c in &ctx.program.consts {
        if c.is_included || is_included_span(pending, c.span) {
            continue;
        }
        check_no_proxy(&c.ty, c.span, diags);
        if let Some(init) = &c.init {
            let bctx = BodyContext {
                in_constructor: false,
                pure_lambda_locals: HashSet::new(),
            };
            validate_expr(ctx, meta, &bctx, init, diags);
        }
    }
    for f in &ctx.program.functions {
        if f.is_included || is_included_span(pending, f.span) {
            continue;
        }
        for p in &f.params {
            check_no_proxy(&p.ty, p.span, diags);
        }
        check_no_proxy(&f.return_ty, f.span, diags);
        let pure_lambda_locals = f.by_method.as_deref().map_or_else(HashSet::new, |stmts| {
            collect_pure_lambda_locals(stmts, meta)
        });
        let bctx = BodyContext {
            in_constructor: false,
            pure_lambda_locals,
        };
        for cl in f.requires.iter().chain(&f.ensures) {
            validate_expr(ctx, meta, &bctx, &cl.expr, diags);
        }
        for r in &f.reads {
            validate_expr(ctx, meta, &bctx, r, diags);
        }
        for dec in &f.decreases {
            if let TypedDecreases::Expr(e) = dec {
                validate_expr(ctx, meta, &bctx, e, diags);
            }
        }
        if let Some(body) = &f.body {
            validate_expr(ctx, meta, &bctx, body, diags);
        }
        if let Some(stmts) = &f.by_method {
            for s in stmts {
                validate_stmt(ctx, meta, &bctx, s, diags);
            }
        }
    }
    for m in &ctx.program.methods {
        if m.is_included || is_included_span(pending, m.span) {
            continue;
        }
        for p in &m.params {
            check_no_proxy(&p.ty, p.span, diags);
        }
        for r in &m.returns {
            check_no_proxy(&r.ty, r.span, diags);
        }
        let pure_lambda_locals = m.body.as_deref().map_or_else(HashSet::new, |stmts| {
            collect_pure_lambda_locals(stmts, meta)
        });
        let bctx = BodyContext {
            in_constructor: m.kind == MethodKind::Constructor,
            pure_lambda_locals,
        };
        for cl in m.requires.iter().chain(&m.ensures) {
            validate_expr(ctx, meta, &bctx, &cl.expr, diags);
        }
        for dec in &m.decreases {
            if let TypedDecreases::Expr(e) = dec {
                validate_expr(ctx, meta, &bctx, e, diags);
            }
        }
        if let Some(stmts) = &m.body {
            for s in stmts {
                validate_stmt(ctx, meta, &bctx, s, diags);
            }
        }
    }
}

fn check_no_proxy(ty: &Ty, span: Span, diags: &mut Vec<(Span, String)>) {
    if ty_contains_proxy(ty) {
        diags.push((
            span,
            format!("the type ('{ty}') of this variable or expression is underspecified"),
        ));
    }
}

fn ty_contains_proxy(ty: &Ty) -> bool {
    match ty {
        Ty::Proxy(_) => true,
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Ghost(t)
        | Ty::Newtype { base: t, .. }
        | Ty::Array { elem: t, .. } => ty_contains_proxy(t),
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_contains_proxy(k) || ty_contains_proxy(v),
        Ty::Tuple(elems) => elems.iter().any(ty_contains_proxy),
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(ty_contains_proxy) || ty_contains_proxy(ret)
        }
        Ty::Datatype { args, .. }
        | Ty::Opaque { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. } => args.iter().any(ty_contains_proxy),
        Ty::Subset { base, args, .. } => {
            ty_contains_proxy(base) || args.iter().any(ty_contains_proxy)
        }
        _ => false,
    }
}

#[allow(clippy::too_many_lines)]
fn validate_expr(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    bctx: &BodyContext,
    expr: &TypedExpr,
    diags: &mut Vec<(Span, String)>,
) {
    match &expr.kind {
        TypedExprKind::IntLit(s) => {
            if let Ty::BitVec(width) = expr.ty.unwrap_newtype_and_subset_base() {
                check_bv_literal(s, *width, expr.span, diags);
            }
        }
        TypedExprKind::FunctionCall {
            func,
            receiver,
            prefix_k,
            args,
            ..
        } => {
            let is_fn_value =
                args.is_empty() && matches!(expr.ty.unwrap_subset_base(), Ty::Arrow { .. });
            if !is_fn_value
                && let Some(&(min, max)) = meta.fn_arity.get(func)
                && (args.len() < min || args.len() > max)
            {
                let name = ctx.function(*func).map_or("function", |f| f.name.as_str());
                diags.push((
                    expr.span,
                    format!(
                        "wrong number of arguments (function '{name}' expects between {min} and {max}, got {})",
                        args.len()
                    ),
                ));
            }
            if let Some(rec) = receiver {
                validate_expr(ctx, meta, bctx, rec, diags);
            }
            if let Some(k) = prefix_k {
                validate_expr(ctx, meta, bctx, k, diags);
            }
            for a in args {
                validate_expr(ctx, meta, bctx, a, diags);
            }
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            if let Some(&(min, max)) = meta.ctor_arity.get(&(*datatype, *ctor_idx))
                && (args.len() < min || args.len() > max)
            {
                diags.push((
                    expr.span,
                    format!(
                        "wrong number of arguments (datatype constructor expects between {min} and {max}, got {})",
                        args.len()
                    ),
                ));
            }
            for a in args {
                validate_expr(ctx, meta, bctx, a, diags);
            }
        }
        TypedExprKind::Tuple(elems)
        | TypedExprKind::SeqDisplay(elems)
        | TypedExprKind::MultiSetDisplay(elems)
        | TypedExprKind::SetDisplay { elems, .. } => {
            for e in elems {
                validate_expr(ctx, meta, bctx, e, diags);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                validate_expr(ctx, meta, bctx, k, diags);
                validate_expr(ctx, meta, bctx, v, diags);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            validate_expr(ctx, meta, bctx, len, diags);
            validate_expr(ctx, meta, bctx, init, diags);
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            triggers,
            ..
        } => {
            for b in binders {
                check_no_proxy(&b.ty, b.span, diags);
            }
            if let Some(r) = range {
                validate_expr(ctx, meta, bctx, r, diags);
            }
            if let Some(t) = term {
                validate_expr(ctx, meta, bctx, t, diags);
            }
            if let Some(mv) = map_val {
                validate_expr(ctx, meta, bctx, mv, diags);
            }
            for tr in triggers {
                for e in tr {
                    validate_expr(ctx, meta, bctx, e, diags);
                }
            }
        }
        TypedExprKind::Cardinality(e)
        | TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e) => {
            validate_expr(ctx, meta, bctx, e, diags);
        }
        TypedExprKind::Binary { left, right, .. } => {
            validate_expr(ctx, meta, bctx, left, diags);
            validate_expr(ctx, meta, bctx, right, diags);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            validate_expr(ctx, meta, bctx, k, diags);
            validate_expr(ctx, meta, bctx, left, diags);
            validate_expr(ctx, meta, bctx, right, diags);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            validate_expr(ctx, meta, bctx, first, diags);
            for (_, rhs) in ops {
                validate_expr(ctx, meta, bctx, rhs, diags);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            validate_expr(ctx, meta, bctx, receiver, diags);
            for (_, v) in updates {
                validate_expr(ctx, meta, bctx, v, diags);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            validate_expr(ctx, meta, bctx, callee, diags);
            for a in args {
                validate_expr(ctx, meta, bctx, a, diags);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            validate_expr(ctx, meta, bctx, receiver, diags);
            for i in indices {
                validate_expr(ctx, meta, bctx, i, diags);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            validate_expr(ctx, meta, bctx, receiver, diags);
            validate_expr(ctx, meta, bctx, index, diags);
            validate_expr(ctx, meta, bctx, value, diags);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            validate_expr(ctx, meta, bctx, receiver, diags);
            if let Some(s) = start {
                validate_expr(ctx, meta, bctx, s, diags);
            }
            if let Some(e) = end {
                validate_expr(ctx, meta, bctx, e, diags);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            validate_expr(ctx, meta, bctx, cond, diags);
            validate_expr(ctx, meta, bctx, then_branch, diags);
            validate_expr(ctx, meta, bctx, else_branch, diags);
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for v in vars {
                check_no_proxy(&v.ty, v.span, diags);
            }
            for r in rhs {
                validate_expr(ctx, meta, bctx, r, diags);
            }
            validate_expr(ctx, meta, bctx, body, diags);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            validate_expr(ctx, meta, bctx, scrutinee, diags);
            for c in cases {
                validate_pattern_exprs(ctx, meta, bctx, &c.pattern, diags);
                validate_expr(ctx, meta, bctx, &c.body, diags);
            }
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            for b in binders {
                check_no_proxy(&b.ty, b.span, diags);
            }
            if let Some(r) = range {
                validate_expr(ctx, meta, bctx, r, diags);
            }
            validate_expr(ctx, meta, bctx, body, diags);
            for tr in triggers {
                for e in tr {
                    validate_expr(ctx, meta, bctx, e, diags);
                }
            }
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            for p in params {
                check_no_proxy(&p.ty, p.span, diags);
            }
            for r in requires {
                validate_expr(ctx, meta, bctx, r, diags);
            }
            for r in reads {
                validate_expr(ctx, meta, bctx, r, diags);
            }
            validate_expr(ctx, meta, bctx, body, diags);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            validate_stmt(ctx, meta, bctx, stmt, diags);
            validate_expr(ctx, meta, bctx, inner, diags);
        }
        TypedExprKind::FieldRead { receiver, .. } | TypedExprKind::ArrayLength { receiver, .. } => {
            validate_expr(ctx, meta, bctx, receiver, diags);
        }
        TypedExprKind::NewObject {
            type_args, args, ..
        } => {
            for ta in type_args {
                check_no_proxy(ta, expr.span, diags);
            }
            for a in args {
                validate_expr(ctx, meta, bctx, a, diags);
            }
        }
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
        } => {
            check_no_proxy(elem_ty, expr.span, diags);
            for d in dims {
                validate_expr(ctx, meta, bctx, d, diags);
            }
            if let Some(i) = init {
                validate_expr(ctx, meta, bctx, i, diags);
            }
        }
        TypedExprKind::Unchanged { exprs, .. } => {
            for e in exprs {
                validate_expr(ctx, meta, bctx, e, diags);
            }
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                validate_expr(ctx, meta, bctx, r, diags);
            }
            for i in indices {
                validate_expr(ctx, meta, bctx, i, diags);
            }
        }
        TypedExprKind::ConstRef(_, _, Some(r)) => {
            validate_expr(ctx, meta, bctx, r, diags);
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(_, _, None)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Error
        | TypedExprKind::Unreachable => {}
    }
}

fn validate_pattern_exprs(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    bctx: &BodyContext,
    pat: &TypedPattern,
    diags: &mut Vec<(Span, String)>,
) {
    match pat {
        TypedPattern::Wildcard(_, _) | TypedPattern::Var(_) => {}
        TypedPattern::Lit(e) => validate_expr(ctx, meta, bctx, e, diags),
        TypedPattern::Ctor { args, .. } => {
            for a in args {
                validate_pattern_exprs(ctx, meta, bctx, a, diags);
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            for e in elems {
                validate_pattern_exprs(ctx, meta, bctx, e, diags);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            validate_pattern_exprs(ctx, meta, bctx, left, diags);
            validate_pattern_exprs(ctx, meta, bctx, right, diags);
        }
    }
}

#[allow(clippy::too_many_lines)]
fn validate_stmt(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    bctx: &BodyContext,
    stmt: &TypedStmt,
    diags: &mut Vec<(Span, String)>,
) {
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            for s in stmts {
                validate_stmt(ctx, meta, bctx, s, diags);
            }
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                check_no_proxy(&v.ty, v.span, diags);
            }
            if let Some(init) = init {
                match init {
                    TypedVarInit::Assign(rhs) => {
                        for r in rhs {
                            if let TypedAssignRhs::Expr(e) = r {
                                validate_expr(ctx, meta, bctx, e, diags);
                            }
                        }
                    }
                    TypedVarInit::SuchThat {
                        predicate: pred, ..
                    } => validate_expr(ctx, meta, bctx, pred, diags),
                }
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for (idx, l) in lhs.iter().enumerate() {
                let rhs_expr = rhs.get(idx).and_then(|r| match r {
                    TypedAssignRhs::Expr(e) => Some(e),
                    TypedAssignRhs::Havoc(_) => None,
                });
                check_assign_lhs(ctx, meta, bctx, l, rhs_expr, diags);
                validate_assign_lhs(ctx, meta, bctx, l, diags);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    validate_expr(ctx, meta, bctx, e, diags);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                check_assign_lhs(ctx, meta, bctx, l, None, diags);
                validate_assign_lhs(ctx, meta, bctx, l, diags);
            }
            validate_expr(ctx, meta, bctx, predicate, diags);
        }
        TypedStmtKind::MethodCall {
            method,
            receiver,
            prefix_k,
            args,
            outs,
            ..
        } => {
            if let Some(&(min, max)) = meta.method_arity.get(method)
                && (args.len() < min || args.len() > max)
            {
                let name = ctx.method(*method).map_or("method", |m| m.name.as_str());
                diags.push((
                    stmt.span,
                    format!(
                        "wrong number of arguments (method '{name}' expects between {min} and {max}, got {})",
                        args.len()
                    ),
                ));
            }
            if let Some(m) = ctx.method(*method)
                && outs.len() > m.returns.len()
            {
                diags.push((
                    stmt.span,
                    format!(
                        "too many out-arguments for method '{}' (expected at most {}, got {})",
                        m.name,
                        m.returns.len(),
                        outs.len()
                    ),
                ));
            }
            if let Some(rec) = receiver {
                validate_expr(ctx, meta, bctx, rec, diags);
            }
            if let Some(k) = prefix_k {
                validate_expr(ctx, meta, bctx, k, diags);
            }
            for a in args {
                validate_expr(ctx, meta, bctx, a, diags);
            }
            for o in outs {
                check_assign_lhs(ctx, meta, bctx, o, None, diags);
                validate_assign_lhs(ctx, meta, bctx, o, diags);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            validate_expr(ctx, meta, bctx, e, diags);
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                validate_expr(ctx, meta, bctx, c, diags);
            }
            for s in then_branch {
                validate_stmt(ctx, meta, bctx, s, diags);
            }
            if let Some(eb) = else_branch {
                validate_stmt(ctx, meta, bctx, eb, diags);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, body, _) in cases {
                validate_expr(ctx, meta, bctx, g, diags);
                for s in body {
                    validate_stmt(ctx, meta, bctx, s, diags);
                }
            }
        }
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            modifies,
            body,
        } => {
            if let Some(c) = cond {
                validate_expr(ctx, meta, bctx, c, diags);
            }
            for cl in invariants {
                validate_expr(ctx, meta, bctx, &cl.expr, diags);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    validate_expr(ctx, meta, bctx, e, diags);
                }
            }
            for m in modifies {
                validate_expr(ctx, meta, bctx, m, diags);
            }
            if let Some(b) = body {
                for s in b {
                    validate_stmt(ctx, meta, bctx, s, diags);
                }
            }
        }
        TypedStmtKind::For {
            var,
            start,
            end,
            invariants,
            decreases,
            body,
            ..
        } => {
            check_no_proxy(&var.ty, var.span, diags);
            validate_expr(ctx, meta, bctx, start, diags);
            if let Some(e) = end {
                validate_expr(ctx, meta, bctx, e, diags);
            }
            for cl in invariants {
                validate_expr(ctx, meta, bctx, &cl.expr, diags);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    validate_expr(ctx, meta, bctx, e, diags);
                }
            }
            if let Some(b) = body {
                for s in b {
                    validate_stmt(ctx, meta, bctx, s, diags);
                }
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            validate_expr(ctx, meta, bctx, scrutinee, diags);
            for c in cases {
                validate_pattern_exprs(ctx, meta, bctx, &c.pattern, diags);
                for s in &c.body {
                    validate_stmt(ctx, meta, bctx, s, diags);
                }
            }
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            validate_expr(ctx, meta, bctx, expr, diags);
            if let Some(b) = by_block {
                for s in b {
                    validate_stmt(ctx, meta, bctx, s, diags);
                }
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            validate_expr(ctx, meta, bctx, expr, diags);
            if let Some(m) = msg {
                validate_expr(ctx, meta, bctx, m, diags);
            }
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            if let Some(k) = default_op_k {
                validate_expr(ctx, meta, bctx, k, diags);
            }
            for l in lines {
                validate_expr(ctx, meta, bctx, &l.expr, diags);
                if let Some(k) = &l.op_k {
                    validate_expr(ctx, meta, bctx, k, diags);
                }
                for h in &l.hints {
                    for s in h {
                        validate_stmt(ctx, meta, bctx, s, diags);
                    }
                }
            }
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            for b in binders {
                check_no_proxy(&b.ty, b.span, diags);
            }
            if let Some(r) = range {
                validate_expr(ctx, meta, bctx, r, diags);
            }
            for e in ensures {
                validate_expr(ctx, meta, bctx, e, diags);
            }
            if let Some(b) = body {
                for s in b {
                    validate_stmt(ctx, meta, bctx, s, diags);
                }
            }
        }
        TypedStmtKind::Return { values } => {
            for v in values {
                validate_expr(ctx, meta, bctx, v, diags);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            validate_stmt(ctx, meta, bctx, inner, diags);
        }
        TypedStmtKind::Opaque { ensures, body } => {
            for cl in ensures {
                validate_expr(ctx, meta, bctx, &cl.expr, diags);
            }
            for s in body {
                validate_stmt(ctx, meta, bctx, s, diags);
            }
        }
        TypedStmtKind::Print(args) => {
            for a in args {
                validate_expr(ctx, meta, bctx, a, diags);
            }
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

fn validate_assign_lhs(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    bctx: &BodyContext,
    lhs: &TypedAssignLhs,
    diags: &mut Vec<(Span, String)>,
) {
    match lhs {
        TypedAssignLhs::Local(_, _, ty, span) => check_no_proxy(ty, *span, diags),
        TypedAssignLhs::Field { receiver, .. } => validate_expr(ctx, meta, bctx, receiver, diags),
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            validate_expr(ctx, meta, bctx, receiver, diags);
            for i in indices {
                validate_expr(ctx, meta, bctx, i, diags);
            }
        }
    }
}

fn check_assign_lhs(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    bctx: &BodyContext,
    lhs: &TypedAssignLhs,
    rhs_expr: Option<&TypedExpr>,
    diags: &mut Vec<(Span, String)>,
) {
    match lhs {
        TypedAssignLhs::Field {
            receiver,
            field,
            ty,
            span,
            ..
        } => {
            // Check mutable field vs function/method/const.
            if !is_mutable_member_on_ty(
                ctx,
                &receiver.ty,
                field,
                bctx.in_constructor && matches!(receiver.kind, TypedExprKind::This),
            ) {
                diags.push((
                    *span,
                    "LHS of assignment must denote a mutable field".to_owned(),
                ));
                return;
            }
            let rhs_ty = rhs_expr.map_or(ty, |e| &e.ty);
            if rhs_has_forbidden_general_arrow(rhs_expr, rhs_ty, meta, &bctx.pure_lambda_locals) {
                diags.push((
                    *span,
                    "To prevent the creation of non-terminating functions, storing functions with read effects into an object's fields is not allowed".to_owned(),
                ));
            } else if ty_contains_arrow_with_ref(rhs_ty) {
                diags.push((
                    *span,
                    "To prevent the creation of non-terminating functions, storing functions into an object's fields is not allowed".to_owned(),
                ));
            }
        }
        TypedAssignLhs::Index {
            receiver, ty, span, ..
        } => {
            if matches!(receiver.ty.unwrap_subset_base(), Ty::Array { .. }) {
                let rhs_ty = rhs_expr.map_or(ty, |e| &e.ty);
                if rhs_has_forbidden_general_arrow(rhs_expr, rhs_ty, meta, &bctx.pure_lambda_locals)
                {
                    diags.push((
                        *span,
                        "To prevent the creation of non-terminating functions, storing functions with read effects into heap memory locations is not allowed".to_owned(),
                    ));
                }
            }
        }
        TypedAssignLhs::Local(..) => {}
    }
}

#[allow(clippy::too_many_lines)]
fn collect_pure_lambda_locals(
    stmts: &[TypedStmt],
    meta: &ValidationMeta,
) -> HashSet<crate::LocalId> {
    fn visit_stmts<'a>(
        stmts: &'a [TypedStmt],
        candidates: &mut Vec<(crate::LocalId, &'a TypedExpr)>,
        poisoned: &mut HashSet<crate::LocalId>,
    ) {
        for s in stmts {
            match &s.kind {
                TypedStmtKind::Block(inner) | TypedStmtKind::Opaque { body: inner, .. } => {
                    visit_stmts(inner, candidates, poisoned);
                }
                TypedStmtKind::Label { stmt: inner, .. } => {
                    visit_stmts(std::slice::from_ref(inner.as_ref()), candidates, poisoned);
                }
                TypedStmtKind::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    visit_stmts(then_branch, candidates, poisoned);
                    if let Some(eb) = else_branch {
                        visit_stmts(std::slice::from_ref(eb.as_ref()), candidates, poisoned);
                    }
                }
                TypedStmtKind::IfCase { cases } => {
                    for (_, b, _) in cases {
                        visit_stmts(b, candidates, poisoned);
                    }
                }
                TypedStmtKind::While { body: Some(b), .. }
                | TypedStmtKind::For { body: Some(b), .. }
                | TypedStmtKind::Forall { body: Some(b), .. } => {
                    visit_stmts(b, candidates, poisoned);
                }
                TypedStmtKind::Match { cases, .. } => {
                    for c in cases {
                        visit_stmts(&c.body, candidates, poisoned);
                    }
                }
                TypedStmtKind::VarDecl { vars, init } => {
                    if let Some(TypedVarInit::Assign(rhs)) = init {
                        for (idx, v) in vars.iter().enumerate() {
                            if let Some(TypedAssignRhs::Expr(e)) = rhs.get(idx) {
                                candidates.push((v.id, e));
                            } else {
                                poisoned.insert(v.id);
                            }
                        }
                    } else {
                        for v in vars {
                            poisoned.insert(v.id);
                        }
                    }
                }
                TypedStmtKind::Assign { lhs, rhs } => {
                    for (idx, l) in lhs.iter().enumerate() {
                        if let TypedAssignLhs::Local(id, _, _, _) = l {
                            if let Some(TypedAssignRhs::Expr(e)) = rhs.get(idx) {
                                candidates.push((*id, e));
                            } else {
                                poisoned.insert(*id);
                            }
                        }
                    }
                }
                TypedStmtKind::AssignSuchThat { lhs, .. } => {
                    for l in lhs {
                        if let TypedAssignLhs::Local(id, _, _, _) = l {
                            poisoned.insert(*id);
                        }
                    }
                }
                TypedStmtKind::MethodCall { outs, .. } => {
                    for o in outs {
                        if let TypedAssignLhs::Local(id, _, _, _) = o {
                            poisoned.insert(*id);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut candidates = Vec::new();
    let mut poisoned = HashSet::new();
    visit_stmts(stmts, &mut candidates, &mut poisoned);

    let mut pure = HashSet::new();
    loop {
        let mut changed = false;
        for &(id, expr) in &candidates {
            if !poisoned.contains(&id)
                && !pure.contains(&id)
                && is_pure_lambda_ctor_tree(expr, meta, &pure)
            {
                pure.insert(id);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for (id, expr) in &candidates {
        if !is_pure_lambda_ctor_tree(expr, meta, &pure) {
            pure.remove(id);
        }
    }
    pure
}

fn rhs_has_forbidden_general_arrow(
    rhs_expr: Option<&TypedExpr>,
    rhs_ty: &Ty,
    meta: &ValidationMeta,
    pure_lambda_locals: &HashSet<crate::LocalId>,
) -> bool {
    if !ty_contains_general_arrow(rhs_ty) {
        return false;
    }
    if let Some(expr) = rhs_expr
        && is_pure_lambda_ctor_tree(expr, meta, pure_lambda_locals)
    {
        return false;
    }
    true
}

fn is_pure_lambda_ctor_tree(
    expr: &TypedExpr,
    meta: &ValidationMeta,
    pure_lambda_locals: &HashSet<crate::LocalId>,
) -> bool {
    match &expr.kind {
        TypedExprKind::Lambda { .. } => !meta.lambdas_with_reads.contains(&expr.span),
        TypedExprKind::Local(id, _) => pure_lambda_locals.contains(id),
        TypedExprKind::DatatypeCtor { args, .. } | TypedExprKind::Tuple(args) => {
            args.iter().all(|a| {
                !ty_contains_general_arrow(&a.ty)
                    || is_pure_lambda_ctor_tree(a, meta, pure_lambda_locals)
            })
        }
        _ => false,
    }
}

fn is_mutable_member_on_ty(
    ctx: &ResolverCtx,
    rec_ty: &Ty,
    member: &str,
    allow_const: bool,
) -> bool {
    let base = rec_ty.unwrap_subset_base();
    match base {
        Ty::Class { id, .. } => {
            if let Some(c) = ctx.class_decl(*id) {
                if c.fields.iter().any(|f| f.name == member) {
                    return true;
                }
                if allow_const && has_const_named(ctx, &c.consts, member) {
                    return true;
                }
                if c.functions
                    .iter()
                    .any(|&fid| ctx.function(fid).is_some_and(|f| f.name == member))
                    || c.methods
                        .iter()
                        .any(|&mid| ctx.method(mid).is_some_and(|m| m.name == member))
                    || (!allow_const && has_const_named(ctx, &c.consts, member))
                {
                    return false;
                }
                return extends_has_mutable_field(ctx, &c.extends, member, allow_const);
            }
            true
        }
        Ty::Trait { id, .. } => {
            if let Some(t) = ctx.trait_decl(*id) {
                if t.fields.iter().any(|f| f.name == member) {
                    return true;
                }
                if allow_const && has_const_named(ctx, &t.consts, member) {
                    return true;
                }
                return extends_has_mutable_field(ctx, &t.extends, member, allow_const);
            }
            true
        }
        _ => true,
    }
}

fn has_const_named(ctx: &ResolverCtx, consts: &[DefId], name: &str) -> bool {
    consts
        .iter()
        .any(|&cid| ctx.const_decl(cid).is_some_and(|c| c.name == name))
}

fn extends_has_mutable_field(
    ctx: &ResolverCtx,
    extends: &[Ty],
    member: &str,
    allow_const: bool,
) -> bool {
    for ext in extends {
        if let Ty::Trait { id, .. } = ext.unwrap_subset_base()
            && let Some(t) = ctx.trait_decl(*id)
            && (t.fields.iter().any(|f| f.name == member)
                || (allow_const && has_const_named(ctx, &t.consts, member))
                || extends_has_mutable_field(ctx, &t.extends, member, allow_const))
        {
            return true;
        }
    }
    false
}

fn ty_contains_general_arrow(ty: &Ty) -> bool {
    match ty {
        Ty::Arrow { kind, params, ret } => {
            *kind == ArrowKind::Total
                || params.iter().any(ty_contains_general_arrow)
                || ty_contains_general_arrow(ret)
        }
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Ghost(t)
        | Ty::Newtype { base: t, .. } => ty_contains_general_arrow(t),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_contains_general_arrow(k) || ty_contains_general_arrow(v)
        }
        Ty::Tuple(elems) => elems.iter().any(ty_contains_general_arrow),
        Ty::Datatype { args, .. } | Ty::Opaque { args, .. } => {
            args.iter().any(ty_contains_general_arrow)
        }
        Ty::Subset { base, args, .. } => {
            ty_contains_general_arrow(base) || args.iter().any(ty_contains_general_arrow)
        }
        _ => false,
    }
}

fn ty_contains_arrow_with_ref(ty: &Ty) -> bool {
    match ty {
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(ty_contains_ref_value) || ty_contains_arrow_with_ref(ret)
        }
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Ghost(t)
        | Ty::Newtype { base: t, .. } => ty_contains_arrow_with_ref(t),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_contains_arrow_with_ref(k) || ty_contains_arrow_with_ref(v)
        }
        Ty::Tuple(elems) => elems.iter().any(ty_contains_arrow_with_ref),
        Ty::Datatype { args, .. } | Ty::Opaque { args, .. } => {
            args.iter().any(ty_contains_arrow_with_ref)
        }
        Ty::Subset { base, args, .. } => {
            ty_contains_arrow_with_ref(base) || args.iter().any(ty_contains_arrow_with_ref)
        }
        _ => false,
    }
}

fn ty_contains_ref_value(ty: &Ty) -> bool {
    match ty {
        Ty::Class { .. } | Ty::Trait { .. } | Ty::Object { .. } | Ty::Array { .. } => true,
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Newtype { base: t, .. } => {
            ty_contains_ref_value(t)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_contains_ref_value(k) || ty_contains_ref_value(v),
        Ty::Tuple(elems) => elems.iter().any(ty_contains_ref_value),
        Ty::Datatype { args, .. } | Ty::Opaque { args, .. } => {
            args.iter().any(ty_contains_ref_value)
        }
        Ty::Subset { base, args, .. } => {
            ty_contains_ref_value(base) || args.iter().any(ty_contains_ref_value)
        }
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(ty_contains_ref_value) || ty_contains_ref_value(ret)
        }
        _ => false,
    }
}

fn check_bv_literal(lit: &str, width: u32, span: Span, diags: &mut Vec<(Span, String)>) {
    let cleaned: String = lit.chars().filter(|&c| c != '_').collect();
    let val = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
        .map_or_else(
            || cleaned.parse::<u128>().ok(),
            |hex| u128::from_str_radix(hex, 16).ok(),
        );
    let out_of_range = val.is_none_or(|v| {
        if width == 0 {
            v > 0
        } else if width < 128 {
            v >= (1u128 << width)
        } else {
            false
        }
    });
    if out_of_range {
        diags.push((span, format!("literal '{lit}' out of range for bv{width}")));
    }
}

fn check_ast_extract_counts(
    _ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    for pm in &pending.methods {
        if is_included_span(pending, pm.decl.span) {
            continue;
        }
        if let Some(body) = &pm.decl.body {
            walk_ast_stmts(&body.stmts, diags);
        }
    }
    for pf in &pending.functions {
        if is_included_span(pending, pf.decl.span) {
            continue;
        }
        if let Some(body) = &pf.decl.by_method {
            walk_ast_stmts(&body.stmts, diags);
        }
    }
}

fn walk_ast_stmts(stmts: &[Stmt], diags: &mut Vec<(Span, String)>) {
    for s in stmts {
        match s {
            Stmt::VarDecl {
                vars,
                init: Some(bayleaf_syntax::VarInit::Assign(rhs)),
                span,
                ..
            } => {
                let has_expect = rhs
                    .iter()
                    .any(|r| matches!(r, bayleaf_syntax::AssignRhs::Expect { .. }));
                if has_expect
                    && ((vars.is_empty() && rhs.len() > 1) || (vars.len() > 1 && rhs.len() == 1))
                {
                    diags.push((
                        *span,
                        format!(
                            "number of lhs ({}) must match number of rhs ({})",
                            vars.len(),
                            rhs.len()
                        ),
                    ));
                }
                for r in rhs {
                    if let bayleaf_syntax::AssignRhs::Expr(Expr::StmtExpr { stmt, .. }) = r {
                        walk_ast_stmts(std::slice::from_ref(stmt.as_ref()), diags);
                    }
                }
            }
            Stmt::Assign { lhs, rhs, span } => {
                let has_expect = rhs
                    .iter()
                    .any(|r| matches!(r, bayleaf_syntax::AssignRhs::Expect { .. }));
                if has_expect
                    && ((lhs.is_empty() && rhs.len() > 1) || (lhs.len() > 1 && rhs.len() == 1))
                {
                    diags.push((
                        *span,
                        format!(
                            "number of lhs ({}) must match number of rhs ({})",
                            lhs.len(),
                            rhs.len()
                        ),
                    ));
                }
            }
            Stmt::Block(b)
            | Stmt::While { body: Some(b), .. }
            | Stmt::For { body: Some(b), .. }
            | Stmt::Forall { body: Some(b), .. }
            | Stmt::Opaque { body: b, .. }
            | Stmt::Assert {
                by_block: Some(b), ..
            } => walk_ast_stmts(&b.stmts, diags),
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                walk_ast_stmts(&then_branch.stmts, diags);
                if let Some(eb) = else_branch {
                    walk_ast_stmts(std::slice::from_ref(eb.as_ref()), diags);
                }
            }
            Stmt::IfCase { cases, .. } => {
                for c in cases {
                    walk_ast_stmts(&c.2, diags);
                }
            }
            Stmt::Match { cases, .. } => {
                for c in cases {
                    walk_ast_stmts(&c.body, diags);
                }
            }
            Stmt::Label { stmt: inner, .. } => {
                walk_ast_stmts(std::slice::from_ref(inner.as_ref()), diags);
            }
            _ => {}
        }
    }
}

fn check_param_defaults(params: &[bayleaf_syntax::Param], diags: &mut Vec<(Span, String)>) {
    let mut seen_default = false;
    for p in params {
        if p.default.is_some() {
            seen_default = true;
        } else if seen_default {
            diags.push((
                p.span,
                "a parameter without a default value cannot follow a parameter with a default value"
                    .to_owned(),
            ));
        }
    }
}

fn check_default_param_order(pending: &PendingUnits, diags: &mut Vec<(Span, String)>) {
    for pf in &pending.functions {
        if !is_included_span(pending, pf.decl.span) {
            check_param_defaults(&pf.decl.params, diags);
        }
    }
    for pm in &pending.methods {
        if !is_included_span(pending, pm.decl.span) {
            check_param_defaults(&pm.decl.params, diags);
        }
    }
    for pd in &pending.datatypes {
        if !is_included_span(pending, pd.decl.span) {
            for c in &pd.decl.ctors {
                check_param_defaults(&c.params, diags);
            }
        }
    }
}
