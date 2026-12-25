use std::collections::HashSet;

use bayleaf_resolve::hir::{TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedStmt, VarDeclHir};
use bayleaf_resolve::types::{LocalId, Ty};
use bayleaf_syntax::{CompKind, QuantKind};

use crate::dast::{
    BinderDomain, SearchLimit, binders_type_constraints, collect_conjuncts,
    empty_collection_quantifier, extract_binder_domain, quantifier_domain_parts,
    search_needs_limit, split_binder_guards, split_type_guards, unwrap_single_assign,
};
use crate::py_gen::{
    PyGen, emit_py_block_body, emit_py_except, py_bool, py_default, py_expr, py_exprs,
    py_is_type_expr,
};
use crate::py_runtime::py_ident;

struct DomainStep {
    var: String,
    iter_expr: String,
    filters: Vec<String>,
    assign_to: Option<String>,
}

fn py_domain_iter(
    g: &mut PyGen<'_>,
    dom: &BinderDomain<'_>,
    bty: &Ty,
    cand_var: &str,
) -> Result<(String, Vec<String>), String> {
    match dom {
        BinderDomain::Collection(coll) => {
            let cs = py_expr(g, coll)?;
            let iter_e = format!("_dafny_iter_coll({cs})");
            let mut filters = Vec::new();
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
                filters.push(py_is_type_expr(g, cand_var, bty, bty)?);
            }
            Ok((iter_e, filters))
        }
        BinderDomain::Subsets { superset, strict } => {
            let ss = py_expr(g, superset)?;
            let st = py_bool(*strict);
            Ok((format!("_dafny_subsets({ss}, {st})"), Vec::new()))
        }
        BinderDomain::IntRange {
            lo,
            lo_inc,
            hi,
            hi_inc,
        } => {
            let lo_s = py_expr(g, lo)?;
            let start_s = if *lo_inc {
                lo_s
            } else {
                format!("(({lo_s}) + 1)")
            };
            let hi_s = py_expr(g, hi)?;
            let stop_s = if *hi_inc {
                format!("(({hi_s}) + 1)")
            } else {
                hi_s
            };
            Ok((format!("range({start_s}, {stop_s})"), Vec::new()))
        }
        BinderDomain::IntFrom { lo, lo_inc } => {
            let lo_s = py_expr(g, lo)?;
            let start_s = if *lo_inc {
                lo_s
            } else {
                format!("(({lo_s}) + 1)")
            };
            Ok((format!("_dafny_int_up({start_s})"), Vec::new()))
        }
        BinderDomain::IntUpTo { hi, hi_inc } => {
            let hi_s = py_expr(g, hi)?;
            let end_s = if *hi_inc {
                hi_s
            } else {
                format!("(({hi_s}) - 1)")
            };
            Ok((format!("_dafny_int_down({end_s})"), Vec::new()))
        }
        BinderDomain::IntUnbounded => Ok(("_dafny_int_all()".to_owned(), Vec::new())),
        BinderDomain::Exact(value) => Ok((format!("[{}]", py_expr(g, value)?), Vec::new())),
        BinderDomain::Bool => Ok(("(False, True)".to_owned(), Vec::new())),
        BinderDomain::Char => {
            let iter_e = if g.unicode_char {
                "(_DafnyChar(_cp) for _r in ((0, 0xD800), (0xE000, 0x110000)) for _cp in range(_r[0], _r[1]))"
            } else {
                "(_DafnyChar(_cp) for _cp in range(0, 0x10000))"
            };
            Ok((iter_e.to_owned(), Vec::new()))
        }
        BinderDomain::BitVec(w) => Ok((format!("range(0, 1 << {w})"), Vec::new())),
        BinderDomain::NullaryDatatype(dt_id) => {
            let dt_name = g.ctx.ty_name(*dt_id);
            let mut items: Vec<String> = g.ctx.cp.datatypes.get(dt_id).map_or_default(|dt| {
                dt.ctors
                    .iter()
                    .filter(|c| !c.is_ghost)
                    .map(|c| format!("{dt_name}.{}()", py_ident(&c.name)))
                    .collect()
            });
            if items.is_empty() {
                let def = py_default(
                    g,
                    &Ty::Datatype {
                        id: *dt_id,
                        name: dt_name,
                        args: Vec::new(),
                    },
                )?;
                items.push(def);
            }
            Ok((format!("[{}]", items.join(", ")), Vec::new()))
        }
    }
}

/// What the loops do with the values that they find.
#[derive(Clone, Copy, PartialEq, Eq)]
enum PySearch {
    /// Use each value.
    All,
    /// Stop at the first value of a `:|` expression.
    Expression,
    /// Assign the variables of a `:|` statement and stop.
    Statement,
}

type PyDomainSteps = (Vec<DomainStep>, Vec<String>);

fn build_py_domain_steps(
    g: &mut PyGen<'_>,
    binders: &[(LocalId, String, Ty)],
    init_conjuncts: Vec<&TypedExpr>,
    kind: PySearch,
) -> Result<Option<PyDomainSteps>, String> {
    let extra = binders_type_constraints(g.ctx.cp, binders)?;
    let mut rem = init_conjuncts;
    rem.extend(extra.iter());
    let assign_existing = kind == PySearch::Statement;
    let is_search = kind != PySearch::All;
    let mut steps = Vec::with_capacity(binders.len() + 1);
    let limit = (is_search && search_needs_limit(g.ctx.cp, binders, &rem, &extra))
        .then(|| g.ctx.fresh_tmp("_limit"));
    if let Some(limit) = &limit {
        SearchLimit::order_conjuncts(&mut rem, &extra);
        steps.push(DomainStep {
            var: limit.clone(),
            iter_expr: "_dafny_search_limits()".to_owned(),
            filters: Vec::new(),
            assign_to: None,
        });
    }

    for (idx, (bid, bname, bty)) in binders.iter().enumerate() {
        let unbound: HashSet<LocalId> = binders[idx..].iter().map(|(id, _, _)| *id).collect();
        let Some((dom, next_rem)) =
            extract_binder_domain(&rem, *bid, bty, &unbound, g.ctx.cp, is_search)
        else {
            return Ok(None);
        };
        let later_unbound: HashSet<LocalId> =
            binders[idx + 1..].iter().map(|(id, _, _)| *id).collect();
        let cand_var = if assign_existing {
            g.ctx.fresh_tmp("_cand")
        } else {
            bname.clone()
        };
        let (mut iter_expr, mut filters) = py_domain_iter(g, &dom, bty, &cand_var)?;
        let (mut early, mut later) = split_binder_guards(next_rem, &extra, &later_unbound);
        if let Some(limit) = &limit {
            let (types, others) = split_type_guards(early, &extra);
            for f in std::mem::take(&mut filters) {
                iter_expr = format!("{cand_var} for {cand_var} in ({iter_expr}) if ({f})");
            }
            for e in types {
                let f = py_expr(g, e)?;
                iter_expr = format!("{bname} for {bname} in ({iter_expr}) if ({f})");
            }
            iter_expr = format!("_dafny_islice(({iter_expr}), {limit})");
            early = others;
        }
        if idx + 1 < binders.len() {
            for e in early {
                filters.push(py_expr(g, e)?);
            }
        } else {
            later.extend(early);
        }
        steps.push(DomainStep {
            var: cand_var,
            iter_expr,
            filters,
            assign_to: assign_existing.then(|| bname.clone()),
        });
        rem = later;
    }

    let rem_strs: Vec<String> = rem
        .iter()
        .map(|e| Ok(format!("({})", py_expr(g, e)?)))
        .collect::<Result<_, String>>()?;
    Ok(Some((steps, rem_strs)))
}

fn py_binder_info(g: &mut PyGen<'_>, binders: &[VarDeclHir]) -> Vec<(LocalId, String, Ty)> {
    binders
        .iter()
        .map(|b| (b.id, g.ctx.local_name(b), b.ty.clone()))
        .collect()
}

fn gen_clauses(steps: &[DomainStep], rem: &[String]) -> String {
    let mut parts = Vec::new();
    for s in steps {
        parts.push(format!("for {} in ({})", s.var, s.iter_expr));
        for f in &s.filters {
            parts.push(format!("if ({f})"));
        }
    }
    if !rem.is_empty() {
        parts.push(format!("if ({})", rem.join(" and ")));
    }
    parts.join(" ")
}

pub fn py_quantifier(
    g: &mut PyGen<'_>,
    kind: QuantKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &TypedExpr,
) -> Result<String, String> {
    let exec_binders = py_binder_info(g, binders);
    if exec_binders.is_empty() {
        return py_expr(g, body);
    }
    if let Some(coll) = empty_collection_quantifier(kind, binders, range, body) {
        return Ok(format!("(_dafny_len({}) == 0)", py_expr(g, coll)?));
    }
    let (conjs, check_expr) = quantifier_domain_parts(kind, range, body);
    let Some((steps, mut rem)) = build_py_domain_steps(g, &exec_binders, conjs, PySearch::All)?
    else {
        return Err(
            "unbounded quantifier expression is not supported in Python codegen".to_owned(),
        );
    };
    match (kind, check_expr) {
        (QuantKind::Forall, Some(b)) => {
            let bs = py_expr(g, b)?;
            let clauses = gen_clauses(&steps, &rem);
            Ok(format!("all(({bs}) {clauses})"))
        }
        (QuantKind::Forall, None) => Ok("True".to_owned()),
        (QuantKind::Exists, ce) => {
            if let Some(b) = ce {
                rem.push(format!("({})", py_expr(g, b)?));
            }
            let clauses = gen_clauses(&steps, &rem);
            Ok(format!("any(True {clauses})"))
        }
    }
}

pub fn py_comprehension(
    g: &mut PyGen<'_>,
    kind: CompKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: Option<&TypedExpr>,
    map_val: Option<&TypedExpr>,
) -> Result<String, String> {
    if matches!(kind, CompKind::Iset | CompKind::Imap) {
        return Err("infinite comprehension is not supported in Python codegen".to_owned());
    }
    let exec_binders = py_binder_info(g, binders);
    let is_map = matches!(kind, CompKind::Map);
    if exec_binders.is_empty() {
        return Ok(if is_map {
            "_DafnyMap()".to_owned()
        } else {
            "_DafnySet()".to_owned()
        });
    }
    let mut conjs = Vec::new();
    if let Some(r) = range {
        collect_conjuncts(r, &mut conjs);
    }
    let Some((steps, rem)) = build_py_domain_steps(g, &exec_binders, conjs, PySearch::All)? else {
        return Err(
            "unbounded set/map comprehension is not supported in Python codegen".to_owned(),
        );
    };
    let binder_key = || -> String {
        if exec_binders.len() == 1 {
            exec_binders[0].1.clone()
        } else {
            let names: Vec<&str> = exec_binders.iter().map(|(_, n, _)| n.as_str()).collect();
            format!("_dafny_tuple({})", names.join(", "))
        }
    };
    let clauses = gen_clauses(&steps, &rem);
    let elem = match term {
        Some(t) => py_expr(g, t)?,
        None => binder_key(),
    };
    if is_map {
        let v = match map_val {
            Some(e) => py_expr(g, e)?,
            None => "None".to_owned(),
        };
        Ok(format!("_DafnyMap.from_pairs((({elem}, {v}) {clauses}))"))
    } else {
        Ok(format!("_DafnySet.from_iter(({elem}) {clauses})"))
    }
}

pub fn py_let_such_that(
    g: &mut PyGen<'_>,
    vars: &[VarDeclHir],
    rhs: &[TypedExpr],
    body: &TypedExpr,
) -> Result<String, String> {
    let Some(pred) = rhs.first() else {
        return py_expr(g, body);
    };
    let exec_vars: Vec<(LocalId, String, Ty)> = vars
        .iter()
        .filter(|v| !v.is_ghost)
        .map(|v| (v.id, g.ctx.local_name(v), v.ty.clone()))
        .collect();
    if exec_vars.is_empty() {
        return py_expr(g, body);
    }
    let mut conjs = Vec::new();
    collect_conjuncts(pred, &mut conjs);
    let Some((steps, rem)) = build_py_domain_steps(g, &exec_vars, conjs, PySearch::Expression)?
    else {
        return Err(
            "executable let-such-that (`:|`) with unbounded domain is not supported in Python codegen"
                .to_owned(),
        );
    };
    let clauses = gen_clauses(&steps, &rem);
    let params: Vec<&str> = exec_vars.iter().map(|(_, n, _)| n.as_str()).collect();
    let bs = py_expr(g, body)?;
    if exec_vars.len() == 1 {
        Ok(format!(
            "(lambda {}: {bs})(_dafny_next_or_err(({} {clauses})))",
            params[0], params[0]
        ))
    } else {
        let tup = format!("({})", params.join(", "));
        let tmp = g.ctx.fresh_tmp("_lst");
        let args: Vec<String> = (0..exec_vars.len())
            .map(|i| format!("{tmp}[{i}]"))
            .collect();
        Ok(format!(
            "(lambda {tmp}: (lambda {}: {bs})({}))(_dafny_next_or_err(({tup} {clauses})))",
            params.join(", "),
            args.join(", ")
        ))
    }
}

fn open_py_steps(g: &mut PyGen<'_>, steps: &[DomainStep], rem: &[String]) -> usize {
    let mut depth = 0_usize;
    for s in steps {
        g.ctx.line(&format!("for {} in ({}):", s.var, s.iter_expr));
        g.ctx.indent();
        depth += 1;
        if let Some(target) = &s.assign_to {
            g.ctx.line(&format!("{target} = {}", s.var));
        }
        for f in &s.filters {
            g.ctx.line(&format!("if {f}:"));
            g.ctx.indent();
            depth += 1;
        }
    }
    if !rem.is_empty() {
        g.ctx.line(&format!("if {}:", rem.join(" and ")));
        g.ctx.indent();
        depth += 1;
    }
    depth
}

fn close_py_steps(g: &mut PyGen<'_>, depth: usize) {
    for _ in 0..depth {
        g.ctx.dedent();
    }
}

pub fn emit_py_such_that_stmt(
    g: &mut PyGen<'_>,
    vars: &[(LocalId, String, Ty)],
    pred: &TypedExpr,
) -> Result<(), String> {
    let mut conjs = Vec::new();
    collect_conjuncts(pred, &mut conjs);
    let Some((steps, rem)) = build_py_domain_steps(g, vars, conjs, PySearch::Statement)? else {
        return Err(
            "executable assign-such-that (`:|`) with unbounded domain is not supported in Python codegen"
                .to_owned(),
        );
    };
    let lbl = g.ctx.fresh_tmp("_st");
    g.ctx.line("try:");
    g.ctx.indent();
    let depth = open_py_steps(g, &steps, &rem);
    g.ctx.line(&format!("raise _PyBreak(\"{lbl}\")"));
    close_py_steps(g, depth);
    emit_py_except(g, "_PyBreak", "_b", &lbl);
    Ok(())
}

pub fn emit_py_forall(
    g: &mut PyGen<'_>,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &[TypedStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let binder_info = py_binder_info(g, binders);
    let mut conjs = Vec::new();
    if let Some(r) = range {
        collect_conjuncts(r, &mut conjs);
    }
    // A single field or array-element assignment collects every update before applying any.
    let bulk = unwrap_single_assign(body).and_then(|assign| match assign {
        (
            [target @ (TypedAssignLhs::Field { .. } | TypedAssignLhs::Index { .. })],
            [TypedAssignRhs::Expr(value)],
        ) => Some((target, value, g.ctx.fresh_tmp("_fa"))),
        _ => None,
    });
    let Some((steps, rem)) = build_py_domain_steps(g, &binder_info, conjs, PySearch::All)? else {
        return Err("unbounded `forall` statement is not supported in Python codegen".to_owned());
    };
    if let Some((target, value, fa)) = bulk {
        match target {
            TypedAssignLhs::Field {
                receiver, field, ..
            } => {
                g.ctx.line(&format!("{fa} = []"));
                let depth = open_py_steps(g, &steps, &rem);
                let rs = py_expr(g, receiver)?;
                let vs = py_expr(g, value)?;
                g.ctx.line(&format!("{fa}.append(({rs}, {vs}))"));
                close_py_steps(g, depth);
                let fname = py_ident(field);
                g.ctx.line(&format!("for _u in {fa}:"));
                g.ctx.indent();
                g.ctx.line(&format!("_u[0].{fname} = _u[1]"));
                g.ctx.dedent();
                return Ok(());
            }
            TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                g.ctx.line(&format!("{fa} = []"));
                let depth = open_py_steps(g, &steps, &rem);
                let rs = py_expr(g, receiver)?;
                let idxs = if indices.is_empty() {
                    vec!["0".to_owned()]
                } else {
                    py_exprs(g, indices)?
                };
                let vs = py_expr(g, value)?;
                g.ctx
                    .line(&format!("{fa}.append(({rs}, {}, {vs}))", idxs.join(", ")));
                close_py_steps(g, depth);
                let n = indices.len().max(1);
                let mut chain = String::new();
                for k in 1..=n {
                    use std::fmt::Write as _;
                    let _ = write!(chain, "[_u[{k}]]");
                }
                g.ctx.line(&format!("for _u in {fa}:"));
                g.ctx.indent();
                g.ctx.line(&format!("_u[0]{chain} = _u[{}]", n + 1));
                g.ctx.dedent();
                return Ok(());
            }
            TypedAssignLhs::Local(..) => {}
        }
    }
    let depth = open_py_steps(g, &steps, &rem);
    emit_py_block_body(g, body, all_returns)?;
    close_py_steps(g, depth);
    Ok(())
}
