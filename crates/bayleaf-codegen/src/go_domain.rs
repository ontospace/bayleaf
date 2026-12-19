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
use crate::go_gen::{
    GoGen, emit_stmt, go_default, go_expr, go_is_type_expr, wrap_go_iife_captures,
};
use crate::go_runtime::{go_field_ident, go_ident};

fn emit_go_int_domain_step(
    g: &mut GoGen<'_>,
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
            let lo_s = go_expr(g, lo)?;
            let start_s = if *lo_inc {
                format!("new(big.Int).Set(DafnyInt({lo_s}))")
            } else {
                format!("new(big.Int).Add(DafnyInt({lo_s}), big.NewInt(1))")
            };
            let hi_s = go_expr(g, hi)?;
            let hi_var = g.ctx.fresh_tmp("_hi");
            let cmp = if *hi_inc { "<= 0" } else { "< 0" };
            opens.push(format!("{hi_var} := DafnyInt({hi_s})"));
            opens.push(format!(
                "for {cand_var} := {start_s}; {cand_var}.Cmp({hi_var}) {cmp}; {cand_var} = new(big.Int).Add({cand_var}, big.NewInt(1)) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntFrom { lo, lo_inc } => {
            let lo_s = go_expr(g, lo)?;
            let start_s = if *lo_inc {
                format!("new(big.Int).Set(DafnyInt({lo_s}))")
            } else {
                format!("new(big.Int).Add(DafnyInt({lo_s}), big.NewInt(1))")
            };
            opens.push(format!(
                "for {cand_var} := {start_s}; ; {cand_var} = new(big.Int).Add({cand_var}, big.NewInt(1)) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntUpTo { hi, hi_inc } => {
            let hi_s = go_expr(g, hi)?;
            let end_s = if *hi_inc {
                format!("new(big.Int).Set(DafnyInt({hi_s}))")
            } else {
                format!("new(big.Int).Sub(DafnyInt({hi_s}), big.NewInt(1))")
            };
            opens.push(format!(
                "for {cand_var} := {end_s}; ; {cand_var} = new(big.Int).Sub({cand_var}, big.NewInt(1)) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntUnbounded => {
            let k_v = g.ctx.fresh_tmp("_k");
            let n_v = g.ctx.fresh_tmp("_n");
            opens.push(format!("for {k_v}, {n_v} := big.NewInt(0), false; ; {{"));
            opens.push(format!("var {cand_var} *big.Int"));
            opens.push(format!(
                "if {k_v}.Sign() == 0 {{ {cand_var} = big.NewInt(0); {k_v} = big.NewInt(1) }} else if !{n_v} {{ {cand_var} = new(big.Int).Set({k_v}); {n_v} = true }} else {{ {cand_var} = new(big.Int).Neg({k_v}); {k_v} = new(big.Int).Add({k_v}, big.NewInt(1)); {n_v} = false }}"
            ));
            Ok(Some(1))
        }
        _ => Ok(None),
    }
}

fn emit_go_domain_step(
    g: &mut GoGen<'_>,
    dom: &BinderDomain<'_>,
    cand_var: &str,
    bty: &Ty,
    opens: &mut Vec<String>,
) -> Result<Option<usize>, String> {
    match dom {
        BinderDomain::Collection(coll) => {
            let cs = go_expr(g, coll)?;
            opens.push(format!("for _, {cand_var} := range DafnyIterColl({cs}) {{"));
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
                let cond = go_is_type_expr(g, cand_var, bty, bty)?;
                opens.push(format!("if !({cond}) {{ continue }}"));
            }
            Ok(Some(1))
        }
        BinderDomain::Subsets { superset, strict } => {
            let ss = go_expr(g, superset)?;
            let st = if *strict { "true" } else { "false" };
            opens.push(format!(
                "for _, {cand_var} := range DafnyForce({ss}).(DafnySet).Subsets({st}) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntRange { .. }
        | BinderDomain::IntFrom { .. }
        | BinderDomain::IntUpTo { .. }
        | BinderDomain::IntUnbounded => emit_go_int_domain_step(g, dom, cand_var, opens),
        BinderDomain::Bool => {
            opens.push(format!(
                "for _, {cand_var} := range []any{{ false, true }} {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::Char => {
            let cv = g.ctx.fresh_tmp("_ch");
            let max_s = if g.unicode_char {
                "0x110000"
            } else {
                "0x10000"
            };
            opens.push(format!("for {cv} := rune(0); {cv} < {max_s}; {cv}++ {{"));
            if g.unicode_char {
                opens.push(format!("if {cv} == 0xD800 {{ {cv} = 0xE000 }}"));
            }
            opens.push(format!("{cand_var} := DafnyChar{{Code: {cv}}}"));
            Ok(Some(1))
        }
        BinderDomain::BitVec(w) => {
            let lim_v = g.ctx.fresh_tmp("_lim");
            opens.push(format!("{lim_v} := new(big.Int).Lsh(big.NewInt(1), {w})"));
            opens.push(format!(
                "for {cand_var} := big.NewInt(0); {cand_var}.Cmp({lim_v}) < 0; {cand_var} = new(big.Int).Add({cand_var}, big.NewInt(1)) {{"
            ));
            Ok(Some(1))
        }
        BinderDomain::NullaryDatatype(dt_id) => {
            let dt_name = g.ctx.ty_name(*dt_id);
            let mut items: Vec<String> = g.ctx.cp.datatypes.get(dt_id).map_or_default(|dt| {
                dt.ctors
                    .iter()
                    .filter(|c| !c.is_ghost)
                    .map(|c| format!("&C_{dt_name}_{}{{}}", go_ident(&c.name)))
                    .collect()
            });
            if items.is_empty() {
                let def = go_default(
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
                "for _, {cand_var} := range []any{{ {} }} {{",
                items.join(", ")
            ));
            Ok(Some(1))
        }
    }
}

type GoDomainBodyFn<'a> = dyn FnMut(&mut GoGen<'_>, &[String]) -> Result<String, String> + 'a;

fn emit_go_domain_loops(
    g: &mut GoGen<'_>,
    binders: &[(LocalId, String, Ty)],
    init_conjuncts: Vec<&TypedExpr>,
    assign_existing: bool,
    inner_body: &mut GoDomainBodyFn<'_>,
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
        let Some(added) = emit_go_domain_step(g, &dom, &cand_var, bty, &mut opens)? else {
            return Ok(None);
        };
        closes += added;
        if assign_existing {
            opens.push(format!("{bname} = {cand_var};"));
        } else {
            opens.push(format!("var {bname} any = {cand_var}; _ = {bname};"));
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
                opens.push(format!("if !DafnyBool({}) {{ continue }};", go_expr(g, e)?));
            }
        } else {
            later.extend(early);
        }
        rem = later;
    }

    let guard_parts: Vec<String> = rem
        .iter()
        .map(|e| Ok(format!("DafnyBool({})", go_expr(g, e)?)))
        .collect::<Result<_, String>>()?;
    let inner = inner_body(g, &guard_parts)?;
    let close_str = "} ".repeat(closes);
    Ok(Some(format!("{} {inner} {close_str}", opens.join("\n"))))
}

pub fn go_quantifier(
    g: &mut GoGen<'_>,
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
        return go_expr(g, body);
    }
    if let Some(coll) = empty_collection_quantifier(kind, binders, range, body) {
        return Ok(format!("(DafnyLen({}).Sign() == 0)", go_expr(g, coll)?));
    }
    let fallback = match kind {
        QuantKind::Forall => "true",
        QuantKind::Exists => "false",
    };
    let bound: HashSet<LocalId> = exec_binders.iter().map(|(id, _, _)| *id).collect();
    let (conjs, check_expr) = quantifier_domain_parts(kind, range, body);
    let Some(loops) = emit_go_domain_loops(g, &exec_binders, conjs, false, &mut |g, rem| {
        let mut parts = rem.to_vec();
        match (kind, check_expr) {
            (QuantKind::Forall, Some(b)) => {
                let bs = format!("DafnyBool({})", go_expr(g, b)?);
                if parts.is_empty() {
                    Ok(format!("if !({bs}) {{ return false }}"))
                } else {
                    Ok(format!(
                        "if ({}) && !({bs}) {{ return false }}",
                        parts.join(" && ")
                    ))
                }
            }
            (QuantKind::Exists, ce) => {
                if let Some(b) = ce {
                    parts.push(format!("DafnyBool({})", go_expr(g, b)?));
                }
                if parts.is_empty() {
                    Ok("return true".to_owned())
                } else {
                    Ok(format!("if {} {{ return true }}", parts.join(" && ")))
                }
            }
            _ => Ok(String::new()),
        }
    })?
    else {
        return Err("unbounded quantifier expression is not supported in Go codegen".to_owned());
    };
    let body_s = format!("{loops}\nreturn {fallback}");
    Ok(wrap_go_iife_captures(g, expr, &bound, &body_s))
}

pub fn go_comprehension(
    g: &mut GoGen<'_>,
    expr: &TypedExpr,
    kind: CompKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: Option<&TypedExpr>,
    map_val: Option<&TypedExpr>,
) -> Result<String, String> {
    if matches!(kind, CompKind::Iset | CompKind::Imap) {
        return Err("infinite comprehension is not supported in Go codegen".to_owned());
    }
    let exec_binders: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, g.ctx.local_name(b), b.ty.clone()))
        .collect();
    let is_map = matches!(kind, CompKind::Map);
    if exec_binders.is_empty() {
        return Ok(if is_map {
            "DafnyMap{}".to_owned()
        } else {
            "DafnySet{}".to_owned()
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
            format!("DafnyNewTuple({})", names.join(", "))
        }
    };
    let Some(loops) = emit_go_domain_loops(g, &exec_binders, conjs, false, &mut |g, rem| {
        let stmt = if is_map {
            let k = match term {
                Some(t) => go_expr(g, t)?,
                None => binder_key(),
            };
            let v = match map_val {
                Some(e) => go_expr(g, e)?,
                None => "nil".to_owned(),
            };
            format!("{acc_v} = append({acc_v}, DafnyPair{{Key: {k}, Val: {v}}})")
        } else {
            let elem = match term {
                Some(t) => go_expr(g, t)?,
                None => binder_key(),
            };
            format!("{acc_v} = append({acc_v}, {elem})")
        };
        Ok(wrap_go_rem_guard(rem, &stmt))
    })?
    else {
        return Err("unbounded set/map comprehension is not supported in Go codegen".to_owned());
    };
    let body_s = if is_map {
        format!("{acc_v} := make([]DafnyPair, 0)\n{loops}\nreturn NewDafnyMap({acc_v})")
    } else {
        format!("{acc_v} := make([]any, 0)\n{loops}\nreturn NewDafnySet({acc_v})")
    };
    Ok(wrap_go_iife_captures(g, expr, &bound, &body_s))
}

pub fn go_let_such_that(
    g: &mut GoGen<'_>,
    expr: &TypedExpr,
    vars: &[VarDeclHir],
    rhs: &[TypedExpr],
    body: &TypedExpr,
) -> Result<String, String> {
    let Some(pred) = rhs.first() else {
        return go_expr(g, body);
    };
    let exec_vars: Vec<(LocalId, String, Ty)> = vars
        .iter()
        .filter(|v| !v.is_ghost)
        .map(|v| (v.id, g.ctx.local_name(v), v.ty.clone()))
        .collect();
    if exec_vars.is_empty() {
        return go_expr(g, body);
    }
    let bound: HashSet<LocalId> = exec_vars.iter().map(|(id, _, _)| *id).collect();
    let mut conjs = Vec::new();
    collect_conjuncts(pred, &mut conjs);
    let mut decls = String::new();
    for (_, vn, ty) in &exec_vars {
        let def = go_default(g, ty)?;
        let _ = writeln!(decls, "var {vn} any = {def}; _ = {vn}");
    }
    let bs = go_expr(g, body)?;
    let Some(loops) = emit_go_domain_loops(g, &exec_vars, conjs, true, &mut |_g, rem| {
        if rem.is_empty() {
            Ok(format!("return {bs}"))
        } else {
            Ok(format!("if {} {{ return {bs} }}", rem.join(" && ")))
        }
    })?
    else {
        return Err(
            "executable let-such-that (`:|`) with unbounded domain is not supported in Go codegen"
                .to_owned(),
        );
    };
    let body_s = format!("{decls}{loops}\nreturn {bs}");
    Ok(wrap_go_iife_captures(g, expr, &bound, &body_s))
}

pub fn emit_go_such_that_stmt(
    g: &mut GoGen<'_>,
    vars: &[(LocalId, String, Ty)],
    pred: &TypedExpr,
) -> Result<(), String> {
    let mut conjs = Vec::new();
    collect_conjuncts(pred, &mut conjs);
    let Some(loops) = emit_go_domain_loops(g, vars, conjs, true, &mut |_g, rem| {
        if rem.is_empty() {
            Ok("return".to_owned())
        } else {
            Ok(format!("if {} {{ return }}", rem.join(" && ")))
        }
    })?
    else {
        return Err(
            "executable assign-such-that (`:|`) with unbounded domain is not supported in Go codegen"
                .to_owned(),
        );
    };
    g.ctx.line("func() {");
    g.ctx.indent();
    g.ctx.line(&loops);
    g.ctx.dedent();
    g.ctx.line("}()");
    Ok(())
}

fn wrap_go_rem_guard(rem: &[String], stmt_s: &str) -> String {
    if rem.is_empty() {
        stmt_s.to_owned()
    } else {
        format!("if {} {{ {stmt_s} }}", rem.join(" && "))
    }
}

pub fn emit_go_forall(
    g: &mut GoGen<'_>,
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
                    Ty::Class { id, .. } => format!("*{}", g.ctx.ty_name(*id)),
                    Ty::Trait { id, .. } => format!("I_{}", g.ctx.ty_name(*id)),
                    _ => "any".to_owned(),
                };
                let is_trait = matches!(g.ctx.cp.unwrap_ty(&receiver.ty), Ty::Trait { .. });
                let Some(loops) =
                    emit_go_domain_loops(g, &binder_info, conjs, false, &mut |g, rem| {
                        let rs = go_expr(g, receiver)?;
                        let vs = go_expr(g, rhs_e)?;
                        let push =
                            format!("{fa} = append({fa}, DafnyPair{{Key: {rs}, Val: {vs}}})");
                        Ok(wrap_go_rem_guard(rem, &push))
                    })?
                else {
                    return Err(
                        "unbounded `forall` statement is not supported in Go codegen".to_owned(),
                    );
                };
                let fname = go_field_ident(field);
                let uv = g.ctx.fresh_tmp("_u");
                g.ctx.line(&format!("{fa} := make([]DafnyPair, 0)"));
                g.ctx.line(&loops);
                if is_trait {
                    let sname = format!("_set_{}", go_ident(field));
                    g.ctx.line(&format!(
                        "for _, {uv} := range {fa} {{ DafnyForce({uv}.Key).({owner_cls}).{sname}({uv}.Val) }}"
                    ));
                } else {
                    g.ctx.line(&format!(
                        "for _, {uv} := range {fa} {{ DafnyForce({uv}.Key).({owner_cls}).{fname} = {uv}.Val }}"
                    ));
                }
                return Ok(());
            }
            TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                return emit_go_forall_index(g, &binder_info, conjs, receiver, indices, rhs_e);
            }
            TypedAssignLhs::Local(..) => {}
        }
    }
    let Some(loops) = emit_go_domain_loops(g, &binder_info, conjs, false, &mut |g, rem| {
        let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("\t", 256));
        let res = (|| -> Result<(), String> {
            for s in body {
                emit_stmt(g, s, all_returns, None)?;
            }
            Ok(())
        })();
        let body_writer = std::mem::replace(&mut g.ctx.writer, saved);
        res?;
        let body_s = body_writer.finish();
        Ok(wrap_go_rem_guard(rem, body_s.trim()))
    })?
    else {
        return Err("unbounded `forall` statement is not supported in Go codegen".to_owned());
    };
    g.ctx.line(&loops);
    Ok(())
}

fn emit_go_forall_index(
    g: &mut GoGen<'_>,
    binder_info: &[(LocalId, String, Ty)],
    conjs: Vec<&TypedExpr>,
    receiver: &TypedExpr,
    indices: &[TypedExpr],
    rhs_e: &TypedExpr,
) -> Result<(), String> {
    let fa = g.ctx.fresh_tmp("_fa");
    let Some(loops) = emit_go_domain_loops(g, binder_info, conjs, false, &mut |g, rem| {
        let rs = go_expr(g, receiver)?;
        let idxs: Vec<String> = if indices.is_empty() {
            vec!["big.NewInt(0)".to_owned()]
        } else {
            indices
                .iter()
                .map(|i| go_expr(g, i))
                .collect::<Result<_, String>>()?
        };
        let vs = go_expr(g, rhs_e)?;
        let push = format!(
            "{fa} = append({fa}, []any{{{rs}, []any{{{}}}, {vs}}})",
            idxs.join(", ")
        );
        Ok(wrap_go_rem_guard(rem, &push))
    })?
    else {
        return Err("unbounded `forall` statement is not supported in Go codegen".to_owned());
    };
    let uv = g.ctx.fresh_tmp("_u");
    g.ctx.line(&format!("{fa} := make([][]any, 0)"));
    g.ctx.line(&loops);
    g.ctx.line(&format!(
        "for _, {uv} := range {fa} {{ DafnyForce({uv}[0]).(*DafnyArray).Set({uv}[2], {uv}[1].([]any)...) }}"
    ));
    Ok(())
}
