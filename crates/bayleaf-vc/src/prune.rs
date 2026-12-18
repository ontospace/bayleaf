use std::collections::HashSet;

use bayleaf_boogie::{BoogieDecl, BoogieExpr, BoogieSort};

use crate::wp::VcPlan;

#[derive(Debug)]
pub struct PrunedDecls<'a> {
    pub decls: Vec<&'a BoogieDecl>,
}

#[must_use]
pub fn prune_decls<'a>(all_decls: &'a [BoogieDecl], plan: &VcPlan) -> PrunedDecls<'a> {
    let mut syms: HashSet<String> = HashSet::new();
    let mut tags: HashSet<String> = HashSet::new();

    for (_, sort) in &plan.dsa_vars {
        collect_sort(sort, &mut syms, &mut tags);
    }
    for (_, def_expr) in &plan.bool_defs {
        collect_expr(def_expr, &mut syms, &mut tags);
    }
    collect_expr(&plan.goal_formula, &mut syms, &mut tags);

    let mut included = vec![false; all_decls.len()];
    loop {
        let mut changed = false;
        for (idx, decl) in all_decls.iter().enumerate() {
            if included[idx] {
                continue;
            }
            let pull = match decl {
                BoogieDecl::Sort(name) => syms.contains(name) || tags.contains(name),
                BoogieDecl::Const { name, uses, .. } | BoogieDecl::Function { name, uses, .. } => {
                    syms.contains(name)
                        || tags.contains(name)
                        || uses.iter().any(|u| syms.contains(u) || tags.contains(u))
                }
                BoogieDecl::Axiom { uses, .. } => {
                    uses.iter().any(|u| syms.contains(u) || tags.contains(u))
                }
            };
            if pull {
                included[idx] = true;
                changed = true;
                match decl {
                    BoogieDecl::Sort(name) => {
                        syms.insert(name.clone());
                    }
                    BoogieDecl::Const {
                        name, sort, uses, ..
                    } => {
                        syms.insert(name.clone());
                        for u in uses {
                            tags.insert(u.clone());
                        }
                        collect_sort(sort, &mut syms, &mut tags);
                    }
                    BoogieDecl::Function {
                        name,
                        params,
                        ret,
                        body,
                        uses,
                    } => {
                        syms.insert(name.clone());
                        for u in uses {
                            tags.insert(u.clone());
                        }
                        for (_, s) in params {
                            collect_sort(s, &mut syms, &mut tags);
                        }
                        collect_sort(ret, &mut syms, &mut tags);
                        if let Some(b) = body {
                            collect_expr(b, &mut syms, &mut tags);
                        }
                    }
                    BoogieDecl::Axiom { expr, uses } => {
                        for u in uses {
                            tags.insert(u.clone());
                        }
                        collect_expr(expr, &mut syms, &mut tags);
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let decls = all_decls
        .iter()
        .enumerate()
        .filter_map(|(i, d)| included[i].then_some(d))
        .collect();
    PrunedDecls { decls }
}

fn mark_symbol_tags(sym: &str, syms: &mut HashSet<String>, tags: &mut HashSet<String>) {
    syms.insert(sym.to_owned());
    if sym.starts_with("Seq#") {
        tags.insert("Seq".to_owned());
    } else if sym.starts_with("Set#") {
        tags.insert("Set".to_owned());
    } else if sym.starts_with("MultiSet#") {
        tags.insert("MultiSet".to_owned());
    } else if sym.starts_with("Map#") || sym == "$IsMap" || sym == "Box_Map" || sym == "Unbox_Map" {
        tags.insert("Map".to_owned());
    } else if sym.starts_with("char#") {
        tags.insert("char".to_owned());
    } else if sym.starts_with("ORD#") {
        tags.insert("ORD".to_owned());
    } else if matches!(
        sym,
        "null"
            | "alloc"
            | "read"
            | "update"
            | "$HeapSucc"
            | "$IsGoodHeap"
            | "IndexField"
            | "IndexField_Inverse"
            | "Seq#FromArray"
            | "Box_Ref"
            | "Unbox_Ref"
    ) || sym.starts_with("_System.array")
    {
        tags.insert("Heap".to_owned());
    } else if sym == "$LZ" || sym == "$LS" || sym == "AsFuelBottom" {
        tags.insert("LayerType".to_owned());
    } else if sym == "$Alloc#SetRef" {
        tags.insert("Heap".to_owned());
        tags.insert("Set".to_owned());
    } else if sym == "$Alloc#SeqRef" {
        tags.insert("Heap".to_owned());
        tags.insert("Seq".to_owned());
    } else if let Some(dt_name) = sym.strip_prefix("$Alloc#") {
        tags.insert(dt_name.to_owned());
        tags.insert("Heap".to_owned());
    } else if sym.starts_with("is#") {
        tags.insert(sym.strip_prefix("is#").unwrap_or(sym).to_owned());
    }
}

fn collect_sort(sort: &BoogieSort, syms: &mut HashSet<String>, tags: &mut HashSet<String>) {
    match sort {
        BoogieSort::Seq => {
            tags.insert("Seq".to_owned());
        }
        BoogieSort::Set => {
            tags.insert("Set".to_owned());
        }
        BoogieSort::MultiSet => {
            tags.insert("MultiSet".to_owned());
        }
        BoogieSort::Map => {
            tags.insert("Map".to_owned());
        }
        BoogieSort::LayerType => {
            tags.insert("LayerType".to_owned());
        }
        BoogieSort::Char => {
            tags.insert("char".to_owned());
        }
        BoogieSort::Heap | BoogieSort::Field | BoogieSort::Ref => {
            tags.insert("Heap".to_owned());
        }
        BoogieSort::Named(s) => {
            syms.insert(s.clone());
        }
        _ => {}
    }
}

fn collect_expr(expr: &BoogieExpr, syms: &mut HashSet<String>, tags: &mut HashSet<String>) {
    match expr {
        BoogieExpr::Var(name) => mark_symbol_tags(name, syms, tags),
        BoogieExpr::App(name, args) => {
            mark_symbol_tags(name, syms, tags);
            for a in args {
                collect_expr(a, syms, tags);
            }
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e) => collect_expr(e, syms, tags),
        BoogieExpr::Binary(_, l, r) => {
            collect_expr(l, syms, tags);
            collect_expr(r, syms, tags);
        }
        BoogieExpr::Ite(c, t, e) => {
            collect_expr(c, syms, tags);
            collect_expr(t, syms, tags);
            collect_expr(e, syms, tags);
        }
        BoogieExpr::Select(a, i) => {
            collect_expr(a, syms, tags);
            collect_expr(i, syms, tags);
        }
        BoogieExpr::Store(a, i, v) => {
            collect_expr(a, syms, tags);
            collect_expr(i, syms, tags);
            collect_expr(v, syms, tags);
        }
        BoogieExpr::ConstArray(sort, val) => {
            collect_sort(sort, syms, tags);
            collect_expr(val, syms, tags);
        }
        BoogieExpr::Let(binds, body) => {
            for (_, v) in binds {
                collect_expr(v, syms, tags);
            }
            collect_expr(body, syms, tags);
        }
        BoogieExpr::Quant {
            vars,
            triggers,
            body,
            ..
        } => {
            for (_, s) in vars {
                collect_sort(s, syms, tags);
            }
            for tg in triggers {
                for t in tg {
                    collect_expr(t, syms, tags);
                }
            }
            collect_expr(body, syms, tags);
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _) => {}
    }
}
