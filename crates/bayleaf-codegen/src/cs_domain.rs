use std::collections::HashSet;
use std::fmt::Write as _;

use bayleaf_resolve::hir::{TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedStmt, VarDeclHir};
use bayleaf_resolve::types::{LocalId, Ty};
use bayleaf_syntax::{CompKind, QuantKind};

use crate::common::CodeWriter;
use crate::cs_gen::{CsGen, cs_default, cs_expr, cs_is_type_expr, emit_stmt};
use crate::cs_runtime::{cs_ident, cs_member_ident};
use crate::dast::{
    BinderDomain, SearchLimit, SearchSyntax, binders_type_constraints, collect_conjuncts,
    empty_collection_quantifier, extract_binder_domain, quantifier_domain_parts,
    search_needs_limit, split_binder_guards, split_type_guards, unwrap_single_assign,
};

fn emit_cs_int_domain_step(
    g: &mut CsGen<'_>,
    dom: &BinderDomain<'_>,
    cand_var: &str,
    opens: &mut Vec<String>,
) -> Result<(), String> {
    match dom {
        BinderDomain::IntRange {
            lo,
            lo_inc,
            hi,
            hi_inc,
        } => {
            let start_s = cs_int_bound(g, lo, *lo_inc, "+ 1")?;
            let hi_s = cs_expr(g, hi)?;
            let hi_var = g.ctx.fresh_tmp("_hi");
            let cmp = if *hi_inc { "<=" } else { "<" };
            opens.push(format!("var {hi_var} = DafnyInt({hi_s});"));
            opens.push(format!(
                "for (BigInteger {cand_var} = {start_s}; {cand_var} {cmp} {hi_var}; {cand_var}++) {{"
            ));
        }
        BinderDomain::IntFrom { lo, lo_inc } => {
            let start_s = cs_int_bound(g, lo, *lo_inc, "+ 1")?;
            opens.push(format!(
                "foreach (var {cand_var} in DafnyIntUp({start_s})) {{"
            ));
        }
        BinderDomain::IntUpTo { hi, hi_inc } => {
            let end_s = cs_int_bound(g, hi, *hi_inc, "- 1")?;
            opens.push(format!(
                "foreach (var {cand_var} in DafnyIntDown({end_s})) {{"
            ));
        }
        BinderDomain::IntUnbounded => {
            opens.push(format!("foreach (var {cand_var} in DafnyIntAll()) {{"));
        }
        _ => {}
    }
    Ok(())
}

/// Integer loop endpoint; an exclusive bound is moved inward by `step`.
fn cs_int_bound(
    g: &mut CsGen<'_>,
    bound: &TypedExpr,
    inclusive: bool,
    step: &str,
) -> Result<String, String> {
    let s = cs_expr(g, bound)?;
    Ok(if inclusive {
        format!("DafnyInt({s})")
    } else {
        format!("(DafnyInt({s}) {step})")
    })
}

/// Appends the header of exactly one loop (plus any setup lines) for `dom` to `opens`.
fn emit_cs_domain_step(
    g: &mut CsGen<'_>,
    dom: &BinderDomain<'_>,
    cand_var: &str,
    bty: &Ty,
    opens: &mut Vec<String>,
) -> Result<(), String> {
    match dom {
        BinderDomain::Collection(coll) => {
            let cs = cs_expr(g, coll)?;
            opens.push(format!(
                "foreach (var {cand_var} in DafnyIterColl({cs})) {{"
            ));
            if matches!(
                g.ctx.cp.unwrap_ty(bty),
                Ty::Class { .. }
                    | Ty::Trait { .. }
                    | Ty::Object { nullable: false }
                    | Ty::Array {
                        nullable: false,
                        ..
                    }
            ) {
                let cond = cs_is_type_expr(g, cand_var, bty, bty)?;
                opens.push(format!("if (!({cond})) continue;"));
            }
        }
        BinderDomain::Subsets { superset, strict } => {
            let ss = cs_expr(g, superset)?;
            let st = if *strict { "true" } else { "false" };
            opens.push(format!(
                "foreach (var {cand_var} in ((DafnySet)DafnyForce({ss})!).Subsets({st})) {{"
            ));
        }
        BinderDomain::IntRange { .. }
        | BinderDomain::IntFrom { .. }
        | BinderDomain::IntUpTo { .. }
        | BinderDomain::IntUnbounded => emit_cs_int_domain_step(g, dom, cand_var, opens)?,
        BinderDomain::Exact(value) => {
            let vs = cs_expr(g, value)?;
            opens.push(format!(
                "foreach (var {cand_var} in new object?[] {{ {vs} }}) {{"
            ));
        }
        BinderDomain::Bool => {
            opens.push(format!(
                "foreach (var {cand_var} in new object?[] {{ false, true }}) {{"
            ));
        }
        BinderDomain::Char => {
            opens.push(format!(
                "foreach (var {cand_var} in DafnyCharIter(_unicodeChar)) {{"
            ));
        }
        BinderDomain::BitVec(w) => {
            let lim_v = g.ctx.fresh_tmp("_lim");
            opens.push(format!("var {lim_v} = BigInteger.One << {w};"));
            opens.push(format!(
                "for (BigInteger {cand_var} = 0; {cand_var} < {lim_v}; {cand_var}++) {{"
            ));
        }
        BinderDomain::NullaryDatatype(dt_id) => {
            let dt_name = g.ctx.ty_name(*dt_id);
            let mut items: Vec<String> = g.ctx.cp.datatypes.get(dt_id).map_or_default(|dt| {
                dt.ctors
                    .iter()
                    .filter(|c| !c.is_ghost)
                    .map(|c| format!("new {dt_name}._C_{}()", cs_ident(&c.name)))
                    .collect()
            });
            if items.is_empty() {
                let def = cs_default(
                    g,
                    &Ty::Datatype {
                        id: *dt_id,
                        name: dt_name,
                        args: Vec::new(),
                    },
                )?;
                items.push(def);
            }
            opens.push(format!(
                "foreach (var {cand_var} in new object?[] {{ {} }}) {{",
                items.join(", ")
            ));
        }
    }
    Ok(())
}

const CS_SEARCH: SearchSyntax = SearchSyntax {
    start: "for (long $l = 5; ; $l *= 2) {",
    count: "long $c = $l;",
    check: "if ($c == 0) break; $c--;",
};

type CsDomainBodyFn<'a> = dyn FnMut(&mut CsGen<'_>, &[String]) -> Result<String, String> + 'a;

fn emit_cs_domain_loops(
    g: &mut CsGen<'_>,
    binders: &[(LocalId, String, Ty)],
    init_conjuncts: Vec<&TypedExpr>,
    assign_existing: bool,
    inner_body: &mut CsDomainBodyFn<'_>,
) -> Result<Option<String>, String> {
    let extra = binders_type_constraints(g.ctx.cp, binders)?;
    let mut rem = init_conjuncts;
    rem.extend(extra.iter());
    let mut opens: Vec<String> = Vec::new();
    let limit = (assign_existing && search_needs_limit(g.ctx.cp, binders, &rem, &extra))
        .then(|| SearchLimit::start(g.ctx.fresh_tmp("_limit"), &CS_SEARCH, &mut opens));

    if limit.is_some() {
        SearchLimit::order_conjuncts(&mut rem, &extra);
    }

    for (idx, (bid, bname, bty)) in binders.iter().enumerate() {
        let unbound: HashSet<LocalId> = binders[idx..].iter().map(|(id, _, _)| *id).collect();
        let Some((dom, next_rem)) =
            extract_binder_domain(&rem, *bid, bty, &unbound, g.ctx.cp, assign_existing)
        else {
            return Ok(None);
        };
        let later_unbound: HashSet<LocalId> =
            binders[idx + 1..].iter().map(|(id, _, _)| *id).collect();
        let cand_var = g.ctx.fresh_tmp("_cand");
        let loop_start = opens.len();
        emit_cs_domain_step(g, &dom, &cand_var, bty, &mut opens)?;
        let decl = if assign_existing { "" } else { "object? " };
        opens.push(format!("{decl}{bname} = {cand_var};"));
        let (mut early, mut later) = split_binder_guards(next_rem, &extra, &later_unbound);
        if let Some(limit) = &limit {
            let (types, others) = split_type_guards(early, &extra);
            for e in types {
                opens.push(format!("if (!DafnyBool({})) continue;", cs_expr(g, e)?));
            }
            limit.count(&g.ctx.fresh_tmp("_count"), loop_start, &mut opens);
            early = others;
        }
        if idx + 1 < binders.len() {
            for e in early {
                opens.push(format!("if (!DafnyBool({})) continue;", cs_expr(g, e)?));
            }
        } else {
            later.extend(early);
        }
        rem = later;
    }

    let guard_parts: Vec<String> = rem
        .iter()
        .map(|e| Ok(format!("DafnyBool({})", cs_expr(g, e)?)))
        .collect::<Result<_, String>>()?;
    let inner = inner_body(g, &guard_parts)?;
    let close_str = "} ".repeat(binders.len() + usize::from(limit.is_some()));
    Ok(Some(format!("{} {inner} {close_str}", opens.join(" "))))
}

pub fn cs_quantifier(
    g: &mut CsGen<'_>,
    kind: QuantKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &TypedExpr,
) -> Result<String, String> {
    let exec_binders: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, g.ctx.local_name(b), b.ty.clone()))
        .collect();
    if exec_binders.is_empty() {
        return cs_expr(g, body);
    }
    if let Some(coll) = empty_collection_quantifier(kind, binders, range, body) {
        return Ok(format!("(DafnyLen({}) == 0)", cs_expr(g, coll)?));
    }
    let fallback = match kind {
        QuantKind::Forall => "true",
        QuantKind::Exists => "false",
    };
    let (conjs, check_expr) = quantifier_domain_parts(kind, range, body);
    let Some(loops) = emit_cs_domain_loops(g, &exec_binders, conjs, false, &mut |g, rem| {
        let mut parts = rem.to_vec();
        match (kind, check_expr) {
            (QuantKind::Forall, Some(b)) => {
                let bs = format!("DafnyBool({})", cs_expr(g, b)?);
                if parts.is_empty() {
                    Ok(format!("if (!({bs})) return (object?)false;"))
                } else {
                    Ok(format!(
                        "if (({}) && !({bs})) return (object?)false;",
                        parts.join(" && ")
                    ))
                }
            }
            (QuantKind::Exists, ce) => {
                if let Some(b) = ce {
                    parts.push(format!("DafnyBool({})", cs_expr(g, b)?));
                }
                if parts.is_empty() {
                    Ok("return (object?)true;".to_owned())
                } else {
                    Ok(format!("if ({}) return (object?)true;", parts.join(" && ")))
                }
            }
            _ => Ok(String::new()),
        }
    })?
    else {
        return Err("unbounded quantifier expression is not supported in C# codegen".to_owned());
    };
    Ok(format!(
        "((Func<object?>)(() => {{ {loops} return (object?){fallback}; }}))()"
    ))
}

pub fn cs_comprehension(
    g: &mut CsGen<'_>,
    kind: CompKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: Option<&TypedExpr>,
    map_val: Option<&TypedExpr>,
) -> Result<String, String> {
    if matches!(kind, CompKind::Iset | CompKind::Imap) {
        return Err("infinite comprehension is not supported in C# codegen".to_owned());
    }
    let exec_binders: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, g.ctx.local_name(b), b.ty.clone()))
        .collect();
    let is_map = matches!(kind, CompKind::Map);
    if exec_binders.is_empty() {
        return Ok(if is_map {
            "new DafnyMap()".to_owned()
        } else {
            "new DafnySet()".to_owned()
        });
    }
    let mut conjs = Vec::new();
    if let Some(r) = range {
        collect_conjuncts(r, &mut conjs);
    }
    let acc_v = g.ctx.fresh_tmp("_acc");
    let binder_key = || -> String {
        if exec_binders.len() == 1 {
            exec_binders[0].1.clone()
        } else {
            let names: Vec<&str> = exec_binders.iter().map(|(_, n, _)| n.as_str()).collect();
            format!("new DafnyTuple({})", names.join(", "))
        }
    };
    let Some(loops) = emit_cs_domain_loops(g, &exec_binders, conjs, false, &mut |g, rem| {
        let key = match term {
            Some(t) => cs_expr(g, t)?,
            None => binder_key(),
        };
        let stmt = if is_map {
            let v = match map_val {
                Some(e) => cs_expr(g, e)?,
                None => "null".to_owned(),
            };
            format!("{acc_v}.Add(({key}, {v}));")
        } else {
            format!("{acc_v}.Add({key});")
        };
        Ok(wrap_cs_rem_guard(rem, &stmt))
    })?
    else {
        return Err("unbounded set/map comprehension is not supported in C# codegen".to_owned());
    };
    if is_map {
        Ok(format!(
            "((Func<object?>)(() => {{ var {acc_v} = new List<(object?, object?)>(); {loops} return new DafnyMap({acc_v}); }}))()"
        ))
    } else {
        Ok(format!(
            "((Func<object?>)(() => {{ var {acc_v} = new List<object?>(); {loops} return new DafnySet({acc_v}); }}))()"
        ))
    }
}

/// Search loops that assign `vars` and jump to `lbl` on the first witness of `pred`.
fn emit_cs_goto_search(
    g: &mut CsGen<'_>,
    vars: &[(LocalId, String, Ty)],
    pred: &TypedExpr,
    lbl: &str,
) -> Result<Option<String>, String> {
    let mut conjs = Vec::new();
    collect_conjuncts(pred, &mut conjs);
    emit_cs_domain_loops(g, vars, conjs, true, &mut |_g, rem| {
        if rem.is_empty() {
            Ok(format!("goto {lbl};"))
        } else {
            Ok(format!("if ({}) goto {lbl};", rem.join(" && ")))
        }
    })
}

pub fn cs_let_such_that(
    g: &mut CsGen<'_>,
    vars: &[VarDeclHir],
    rhs: &[TypedExpr],
    body: &TypedExpr,
) -> Result<String, String> {
    let Some(pred) = rhs.first() else {
        return cs_expr(g, body);
    };
    let exec_vars: Vec<(LocalId, String, Ty)> = vars
        .iter()
        .filter(|v| !v.is_ghost)
        .map(|v| (v.id, g.ctx.local_name(v), v.ty.clone()))
        .collect();
    if exec_vars.is_empty() {
        return cs_expr(g, body);
    }
    let mut decls = String::new();
    for (_, vn, ty) in &exec_vars {
        let def = cs_default(g, ty)?;
        let _ = write!(decls, "object? {vn} = {def}; ");
    }
    let lbl = g.ctx.fresh_tmp("_lst");
    let Some(loops) = emit_cs_goto_search(g, &exec_vars, pred, &lbl)? else {
        return Err(
            "executable let-such-that (`:|`) with unbounded domain is not supported in C# codegen"
                .to_owned(),
        );
    };
    let bs = cs_expr(g, body)?;
    Ok(format!(
        "((Func<object?>)(() => {{ {decls}{loops} {lbl}: return {bs}; }}))()"
    ))
}

pub fn emit_cs_such_that_stmt(
    g: &mut CsGen<'_>,
    vars: &[(LocalId, String, Ty)],
    pred: &TypedExpr,
) -> Result<(), String> {
    let lbl = g.ctx.fresh_tmp("_st");
    let Some(loops) = emit_cs_goto_search(g, vars, pred, &lbl)? else {
        return Err(
            "executable assign-such-that (`:|`) with unbounded domain is not supported in C# codegen"
                .to_owned(),
        );
    };
    g.ctx.line(&loops);
    g.ctx.line(&format!("{lbl}: ;"));
    Ok(())
}

fn wrap_cs_rem_guard(rem: &[String], stmt_s: &str) -> String {
    if rem.is_empty() {
        stmt_s.to_owned()
    } else {
        format!("if ({}) {{ {stmt_s} }}", rem.join(" && "))
    }
}

pub fn emit_cs_forall(
    g: &mut CsGen<'_>,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &[TypedStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let binder_info: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, g.ctx.local_name(b), b.ty.clone()))
        .collect();
    let mut conjs = Vec::new();
    if let Some(r) = range {
        collect_conjuncts(r, &mut conjs);
    }
    if let Some((lhs, rhs)) = unwrap_single_assign(body)
        && lhs.len() == 1
        && rhs.len() == 1
        && let TypedAssignRhs::Expr(rhs_e) = &rhs[0]
    {
        match &lhs[0] {
            TypedAssignLhs::Field {
                receiver, field, ..
            } => {
                let fa = g.ctx.fresh_tmp("_fa");
                let owner_cls = match g.ctx.cp.unwrap_ty(&receiver.ty) {
                    Ty::Class { id, .. } | Ty::Trait { id, .. } => g.ctx.ty_name(*id),
                    _ => "object".to_owned(),
                };
                let Some(loops) =
                    emit_cs_domain_loops(g, &binder_info, conjs, false, &mut |g, rem| {
                        let rs = cs_expr(g, receiver)?;
                        let vs = cs_expr(g, rhs_e)?;
                        let push = format!("{fa}.Add(({rs}, {vs}));");
                        Ok(wrap_cs_rem_guard(rem, &push))
                    })?
                else {
                    return Err(
                        "unbounded `forall` statement is not supported in C# codegen".to_owned(),
                    );
                };
                let fname = cs_member_ident(field);
                let uv = g.ctx.fresh_tmp("_u");
                g.ctx
                    .line(&format!("var {fa} = new List<(object?, object?)>();"));
                g.ctx.line(&loops);
                g.ctx.line(&format!(
                    "foreach (var {uv} in {fa}) {{ (({owner_cls})DafnyForce({uv}.Item1)!).{fname} = {uv}.Item2; }}"
                ));
                return Ok(());
            }
            TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                return emit_cs_forall_index(g, &binder_info, conjs, receiver, indices, rhs_e);
            }
            TypedAssignLhs::Local(..) => {}
        }
    }
    let Some(loops) = emit_cs_domain_loops(g, &binder_info, conjs, false, &mut |g, rem| {
        let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("    ", 256));
        let res = body
            .iter()
            .try_for_each(|s| emit_stmt(g, s, all_returns, None));
        let body_writer = std::mem::replace(&mut g.ctx.writer, saved);
        res?;
        let body_s = body_writer.finish();
        Ok(wrap_cs_rem_guard(rem, body_s.trim()))
    })?
    else {
        return Err("unbounded `forall` statement is not supported in C# codegen".to_owned());
    };
    g.ctx.line(&loops);
    Ok(())
}

fn emit_cs_forall_index(
    g: &mut CsGen<'_>,
    binder_info: &[(LocalId, String, Ty)],
    conjs: Vec<&TypedExpr>,
    receiver: &TypedExpr,
    indices: &[TypedExpr],
    rhs_e: &TypedExpr,
) -> Result<(), String> {
    let fa = g.ctx.fresh_tmp("_fa");
    let Some(loops) = emit_cs_domain_loops(g, binder_info, conjs, false, &mut |g, rem| {
        let rs = cs_expr(g, receiver)?;
        let idxs: Vec<String> = if indices.is_empty() {
            vec!["(object?)0".to_owned()]
        } else {
            indices
                .iter()
                .map(|i| cs_expr(g, i))
                .collect::<Result<_, String>>()?
        };
        let vs = cs_expr(g, rhs_e)?;
        let push = format!(
            "{fa}.Add(({rs}, new object?[] {{ {} }}, {vs}));",
            idxs.join(", ")
        );
        Ok(wrap_cs_rem_guard(rem, &push))
    })?
    else {
        return Err("unbounded `forall` statement is not supported in C# codegen".to_owned());
    };
    let uv = g.ctx.fresh_tmp("_u");
    g.ctx.line(&format!(
        "var {fa} = new List<(object?, object?[], object?)>();"
    ));
    g.ctx.line(&loops);
    g.ctx.line(&format!(
        "foreach (var {uv} in {fa}) {{ ((DafnyArray)DafnyForce({uv}.Item1)!).Set({uv}.Item3, {uv}.Item2); }}"
    ));
    Ok(())
}
