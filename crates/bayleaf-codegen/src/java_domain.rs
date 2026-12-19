use std::collections::HashSet;
use std::fmt::Write as _;

use bayleaf_resolve::hir::{TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedStmt, VarDeclHir};
use bayleaf_resolve::types::{LocalId, Ty};
use bayleaf_syntax::{CompKind, QuantKind};

use crate::common::CodeWriter;
use crate::dast::{
    BinderDomain, binder_type_constraints, collect_conjuncts, empty_collection_quantifier,
    expr_mentions_any_local, extract_binder_domain, quantifier_domain_parts, unwrap_single_assign,
};
use crate::java_gen::{
    JavaGen, emit_stmt, java_default, java_expr, java_is_type_expr, wrap_java_thunk_captures,
};
use crate::java_runtime::java_ident;

fn emit_java_int_domain_step(
    g: &mut JavaGen<'_>,
    dom: &BinderDomain<'_>,
    cand_var: &str,
    opens: &mut Vec<String>,
) -> Result<Option<usize>, String> {
    match dom {
        BinderDomain::IntRange {
            lo,
            lo_inc,
            hi,
            hi_inc,
        } => {
            let lo_s = java_expr(g, lo)?;
            let start_s = if *lo_inc {
                format!("DafnyInt({lo_s})")
            } else {
                format!("DafnyInt({lo_s}).add(BigInteger.ONE)")
            };
            let hi_s = java_expr(g, hi)?;
            let hi_var = g.ctx.fresh_tmp("_hi");
            let cmp = if *hi_inc { "<= 0" } else { "< 0" };
            opens.push(format!("BigInteger {hi_var} = DafnyInt({hi_s});"));
            opens.push(format!(
                "for (BigInteger {cand_var} = {start_s}; {cand_var}.compareTo({hi_var}) {cmp}; {cand_var} = {cand_var}.add(BigInteger.ONE)) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntFrom { lo, lo_inc } => {
            let lo_s = java_expr(g, lo)?;
            let start_s = if *lo_inc {
                format!("DafnyInt({lo_s})")
            } else {
                format!("DafnyInt({lo_s}).add(BigInteger.ONE)")
            };
            opens.push(format!(
                "for (BigInteger {cand_var} : DafnyIntUp({start_s})) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntUpTo { hi, hi_inc } => {
            let hi_s = java_expr(g, hi)?;
            let end_s = if *hi_inc {
                format!("DafnyInt({hi_s})")
            } else {
                format!("DafnyInt({hi_s}).subtract(BigInteger.ONE)")
            };
            opens.push(format!(
                "for (BigInteger {cand_var} : DafnyIntDown({end_s})) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntUnbounded => {
            opens.push(format!("for (BigInteger {cand_var} : DafnyIntAll()) {{"));
            Ok(Some(1))
        }
        _ => Ok(None),
    }
}

fn emit_java_domain_step(
    g: &mut JavaGen<'_>,
    dom: &BinderDomain<'_>,
    cand_var: &str,
    bty: &Ty,
    opens: &mut Vec<String>,
) -> Result<Option<usize>, String> {
    match dom {
        BinderDomain::Collection(coll) => {
            let cs = java_expr(g, coll)?;
            opens.push(format!("for (Object {cand_var} : DafnyIterColl({cs})) {{"));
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
                let cond = java_is_type_expr(g, cand_var, bty, bty)?;
                opens.push(format!("if (!({cond})) continue;"));
            }
            Ok(Some(1))
        }
        BinderDomain::Subsets { superset, strict } => {
            let ss = java_expr(g, superset)?;
            let st = if *strict { "true" } else { "false" };
            opens.push(format!(
                "for (Object {cand_var} : ((DafnySet) DafnyForce({ss})).subsets({st})) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntRange { .. }
        | BinderDomain::IntFrom { .. }
        | BinderDomain::IntUpTo { .. }
        | BinderDomain::IntUnbounded => emit_java_int_domain_step(g, dom, cand_var, opens),
        BinderDomain::Bool => {
            opens.push(format!(
                "for (Object {cand_var} : new Object[]{{ false, true }}) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::Char => {
            opens.push(format!(
                "for (Object {cand_var} : DafnyCharIter(_unicodeChar)) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::BitVec(w) => {
            let lim_v = g.ctx.fresh_tmp("_lim");
            opens.push(format!(
                "BigInteger {lim_v} = BigInteger.ONE.shiftLeft({w});"
            ));
            opens.push(format!(
                "for (BigInteger {cand_var} = BigInteger.ZERO; {cand_var}.compareTo({lim_v}) < 0; {cand_var} = {cand_var}.add(BigInteger.ONE)) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::NullaryDatatype(dt_id) => {
            let dt_name = g.ctx.ty_name(*dt_id);
            let mut items: Vec<String> = g.ctx.cp.datatypes.get(dt_id).map_or_default(|dt| {
                dt.ctors
                    .iter()
                    .filter(|c| !c.is_ghost)
                    .map(|c| format!("new {dt_name}._C_{}()", java_ident(&c.name)))
                    .collect()
            });
            if items.is_empty() {
                let def = java_default(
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
                "for (Object {cand_var} : new Object[]{{ {} }}) {{",
                items.join(", ")
            ));
            Ok(Some(1))
        }
    }
}

type JavaDomainBodyFn<'a> = dyn FnMut(&mut JavaGen<'_>, &[String]) -> Result<String, String> + 'a;

fn emit_java_domain_loops(
    g: &mut JavaGen<'_>,
    binders: &[(LocalId, String, Ty)],
    init_conjuncts: Vec<&TypedExpr>,
    assign_existing: bool,
    inner_body: &mut JavaDomainBodyFn<'_>,
) -> Result<Option<String>, String> {
    let extra: Vec<TypedExpr> = binders
        .iter()
        .flat_map(|(id, name, ty)| binder_type_constraints(g.ctx.cp, *id, name, ty))
        .collect();
    let mut rem = init_conjuncts;
    rem.extend(extra.iter());
    let mut opens: Vec<String> = Vec::new();
    let mut closes: usize = 0;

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
        let Some(added) = emit_java_domain_step(g, &dom, &cand_var, bty, &mut opens)? else {
            return Ok(None);
        };
        closes += added;
        if assign_existing {
            opens.push(format!("{bname} = {cand_var};"));
        } else {
            opens.push(format!("Object {bname} = {cand_var};"));
        }
        let mut early = Vec::new();
        let mut later = Vec::new();
        for c in next_rem {
            if expr_mentions_any_local(c, &later_unbound) {
                later.push(c);
            } else {
                early.push(c);
            }
        }
        if !early.is_empty() && idx + 1 < binders.len() {
            for e in early {
                opens.push(format!("if (!DafnyBool({})) continue;", java_expr(g, e)?));
            }
        } else {
            later.extend(early);
        }
        rem = later;
    }

    let guard_parts: Vec<String> = rem
        .iter()
        .map(|e| Ok(format!("DafnyBool({})", java_expr(g, e)?)))
        .collect::<Result<_, String>>()?;
    let inner = inner_body(g, &guard_parts)?;
    let close_str = "} ".repeat(closes);
    Ok(Some(format!("{} {inner} {close_str}", opens.join(" "))))
}

pub fn java_quantifier(
    g: &mut JavaGen<'_>,
    expr: &TypedExpr,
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
        return java_expr(g, body);
    }
    if let Some(coll) = empty_collection_quantifier(kind, binders, range, body) {
        return Ok(format!("(DafnyLen({}).signum() == 0)", java_expr(g, coll)?));
    }
    let fallback = match kind {
        QuantKind::Forall => "true",
        QuantKind::Exists => "false",
    };
    let bound: HashSet<LocalId> = exec_binders.iter().map(|(id, _, _)| *id).collect();
    let (conjs, check_expr) = quantifier_domain_parts(kind, range, body);
    let Some(loops) = emit_java_domain_loops(g, &exec_binders, conjs, false, &mut |g, rem| {
        let mut parts = rem.to_vec();
        match (kind, check_expr) {
            (QuantKind::Forall, Some(b)) => {
                let bs = format!("DafnyBool({})", java_expr(g, b)?);
                if parts.is_empty() {
                    Ok(format!("if (!({bs})) return Boolean.FALSE;"))
                } else {
                    Ok(format!(
                        "if (({}) && !({bs})) return Boolean.FALSE;",
                        parts.join(" && ")
                    ))
                }
            }
            (QuantKind::Exists, ce) => {
                if let Some(b) = ce {
                    parts.push(format!("DafnyBool({})", java_expr(g, b)?));
                }
                if parts.is_empty() {
                    Ok("return Boolean.TRUE;".to_owned())
                } else {
                    Ok(format!("if ({}) return Boolean.TRUE;", parts.join(" && ")))
                }
            }
            _ => Ok(String::new()),
        }
    })?
    else {
        return Err("unbounded quantifier expression is not supported in Java codegen".to_owned());
    };
    let body_s = format!("{loops} return {fallback};");
    Ok(wrap_java_thunk_captures(g, expr, &bound, &body_s))
}

pub fn java_comprehension(
    g: &mut JavaGen<'_>,
    expr: &TypedExpr,
    kind: CompKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: Option<&TypedExpr>,
    map_val: Option<&TypedExpr>,
) -> Result<String, String> {
    if matches!(kind, CompKind::Iset | CompKind::Imap) {
        return Err("infinite comprehension is not supported in Java codegen".to_owned());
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
    let bound: HashSet<LocalId> = exec_binders.iter().map(|(id, _, _)| *id).collect();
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
    let Some(loops) = emit_java_domain_loops(g, &exec_binders, conjs, false, &mut |g, rem| {
        let stmt = if is_map {
            let k = match term {
                Some(t) => java_expr(g, t)?,
                None => binder_key(),
            };
            let v = match map_val {
                Some(e) => java_expr(g, e)?,
                None => "null".to_owned(),
            };
            format!("{acc_v}.add(new DafnyPair({k}, {v}));")
        } else {
            let elem = match term {
                Some(t) => java_expr(g, t)?,
                None => binder_key(),
            };
            format!("{acc_v}.add({elem});")
        };
        Ok(wrap_java_rem_guard(rem, &stmt))
    })?
    else {
        return Err("unbounded set/map comprehension is not supported in Java codegen".to_owned());
    };
    let body_s = if is_map {
        format!(
            "ArrayList<DafnyPair> {acc_v} = new ArrayList<>(); {loops} return new DafnyMap({acc_v});"
        )
    } else {
        format!(
            "ArrayList<Object> {acc_v} = new ArrayList<>(); {loops} return new DafnySet({acc_v});"
        )
    };
    Ok(wrap_java_thunk_captures(g, expr, &bound, &body_s))
}

pub fn java_let_such_that(
    g: &mut JavaGen<'_>,
    expr: &TypedExpr,
    vars: &[VarDeclHir],
    rhs: &[TypedExpr],
    body: &TypedExpr,
) -> Result<String, String> {
    let Some(pred) = rhs.first() else {
        return java_expr(g, body);
    };
    let exec_vars: Vec<(LocalId, String, Ty)> = vars
        .iter()
        .filter(|v| !v.is_ghost)
        .map(|v| (v.id, g.ctx.local_name(v), v.ty.clone()))
        .collect();
    if exec_vars.is_empty() {
        return java_expr(g, body);
    }
    let bound: HashSet<LocalId> = exec_vars.iter().map(|(id, _, _)| *id).collect();
    let mut conjs = Vec::new();
    collect_conjuncts(pred, &mut conjs);
    let mut decls = String::new();
    for (_, vn, ty) in &exec_vars {
        let def = java_default(g, ty)?;
        let _ = write!(decls, "Object {vn} = {def}; ");
    }
    let lbl = g.ctx.fresh_tmp("_lst");
    let Some(loops) = emit_java_domain_loops(g, &exec_vars, conjs, true, &mut |_g, rem| {
        if rem.is_empty() {
            Ok(format!("break {lbl};"))
        } else {
            Ok(format!("if ({}) break {lbl};", rem.join(" && ")))
        }
    })?
    else {
        return Err(
            "executable let-such-that (`:|`) with unbounded domain is not supported in Java codegen"
                .to_owned(),
        );
    };
    let bs = java_expr(g, body)?;
    let body_s = format!("{decls}{lbl}: {{ {loops} }} return {bs};");
    Ok(wrap_java_thunk_captures(g, expr, &bound, &body_s))
}

pub fn emit_java_such_that_stmt(
    g: &mut JavaGen<'_>,
    vars: &[(LocalId, String, Ty)],
    pred: &TypedExpr,
) -> Result<(), String> {
    let mut conjs = Vec::new();
    collect_conjuncts(pred, &mut conjs);
    let lbl = g.ctx.fresh_tmp("_st");
    let Some(loops) = emit_java_domain_loops(g, vars, conjs, true, &mut |_g, rem| {
        if rem.is_empty() {
            Ok(format!("break {lbl};"))
        } else {
            Ok(format!("if ({}) break {lbl};", rem.join(" && ")))
        }
    })?
    else {
        return Err(
            "executable assign-such-that (`:|`) with unbounded domain is not supported in Java codegen"
                .to_owned(),
        );
    };
    g.ctx.line(&format!("{lbl}: {{ {loops} }}"));
    Ok(())
}

fn wrap_java_rem_guard(rem: &[String], stmt_s: &str) -> String {
    if rem.is_empty() {
        stmt_s.to_owned()
    } else {
        format!("if ({}) {{ {stmt_s} }}", rem.join(" && "))
    }
}

pub fn emit_java_forall(
    g: &mut JavaGen<'_>,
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
                    Ty::Class { id, .. } => g.ctx.ty_name(*id),
                    Ty::Trait { id, .. } => format!("I_{}", g.ctx.ty_name(*id)),
                    _ => "Object".to_owned(),
                };
                let is_trait = matches!(g.ctx.cp.unwrap_ty(&receiver.ty), Ty::Trait { .. });
                let Some(loops) =
                    emit_java_domain_loops(g, &binder_info, conjs, false, &mut |g, rem| {
                        let rs = java_expr(g, receiver)?;
                        let vs = java_expr(g, rhs_e)?;
                        let push = format!("{fa}.add(new DafnyPair({rs}, {vs}));");
                        Ok(wrap_java_rem_guard(rem, &push))
                    })?
                else {
                    return Err(
                        "unbounded `forall` statement is not supported in Java codegen".to_owned(),
                    );
                };
                let fname = java_ident(field);
                let uv = g.ctx.fresh_tmp("_u");
                g.ctx
                    .line(&format!("ArrayList<DafnyPair> {fa} = new ArrayList<>();"));
                g.ctx.line(&loops);
                if is_trait {
                    g.ctx.line(&format!(
                        "for (DafnyPair {uv} : {fa}) {{ (({owner_cls}) DafnyForce({uv}.key))._set_{fname}({uv}.val); }}"
                    ));
                } else {
                    g.ctx.line(&format!(
                        "for (DafnyPair {uv} : {fa}) {{ (({owner_cls}) DafnyForce({uv}.key)).{fname} = {uv}.val; }}"
                    ));
                }
                return Ok(());
            }
            TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                return emit_java_forall_index(g, &binder_info, conjs, receiver, indices, rhs_e);
            }
            TypedAssignLhs::Local(..) => {}
        }
    }
    let Some(loops) = emit_java_domain_loops(g, &binder_info, conjs, false, &mut |g, rem| {
        let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("    ", 256));
        let res = (|| -> Result<(), String> {
            for s in body {
                emit_stmt(g, s, all_returns, None)?;
            }
            Ok(())
        })();
        let body_writer = std::mem::replace(&mut g.ctx.writer, saved);
        res?;
        let body_s = body_writer.finish();
        Ok(wrap_java_rem_guard(rem, body_s.trim()))
    })?
    else {
        return Err("unbounded `forall` statement is not supported in Java codegen".to_owned());
    };
    g.ctx.line(&loops);
    Ok(())
}

fn emit_java_forall_index(
    g: &mut JavaGen<'_>,
    binder_info: &[(LocalId, String, Ty)],
    conjs: Vec<&TypedExpr>,
    receiver: &TypedExpr,
    indices: &[TypedExpr],
    rhs_e: &TypedExpr,
) -> Result<(), String> {
    let fa = g.ctx.fresh_tmp("_fa");
    let Some(loops) = emit_java_domain_loops(g, binder_info, conjs, false, &mut |g, rem| {
        let rs = java_expr(g, receiver)?;
        let idxs: Vec<String> = if indices.is_empty() {
            vec!["BigInteger.ZERO".to_owned()]
        } else {
            indices
                .iter()
                .map(|i| java_expr(g, i))
                .collect::<Result<_, String>>()?
        };
        let vs = java_expr(g, rhs_e)?;
        let push = format!(
            "{fa}.add(new Object[]{{ {rs}, new Object[]{{ {} }}, {vs} }});",
            idxs.join(", ")
        );
        Ok(wrap_java_rem_guard(rem, &push))
    })?
    else {
        return Err("unbounded `forall` statement is not supported in Java codegen".to_owned());
    };
    let uv = g.ctx.fresh_tmp("_u");
    g.ctx
        .line(&format!("ArrayList<Object[]> {fa} = new ArrayList<>();"));
    g.ctx.line(&loops);
    g.ctx.line(&format!(
        "for (Object[] {uv} : {fa}) {{ ((DafnyArray) DafnyForce({uv}[0])).set({uv}[2], (Object[]) {uv}[1]); }}"
    ));
    Ok(())
}
