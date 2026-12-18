use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MethodHir, NewtypeHir, ResolvedProgram,
    SubsetTypeHir, TraitHir, TypedAssignLhs, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind,
    VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::BinOp;

/// Target-neutral compiled representation of a resolved Dafny program (ghost items erased).
pub struct CompiledProgram<'a> {
    pub program: &'a ResolvedProgram,
    pub datatypes: HashMap<DefId, &'a DatatypeHir>,
    pub classes: HashMap<DefId, &'a ClassHir>,
    pub traits: HashMap<DefId, &'a TraitHir>,
    pub consts: HashMap<DefId, &'a ConstHir>,
    pub functions: HashMap<DefId, &'a FunctionHir>,
    pub methods: HashMap<DefId, &'a MethodHir>,
    pub newtypes: HashMap<DefId, &'a NewtypeHir>,
    pub subsets: HashMap<DefId, &'a SubsetTypeHir>,
    pub main_method: Option<&'a MethodHir>,
    pub test_methods: Vec<&'a MethodHir>,
}

impl<'a> CompiledProgram<'a> {
    #[must_use]
    pub fn build(program: &'a ResolvedProgram, test_filters: &[String]) -> Self {
        let datatypes: HashMap<DefId, &'a DatatypeHir> =
            program.datatypes.iter().map(|d| (d.id, d)).collect();
        let classes: HashMap<DefId, &'a ClassHir> =
            program.classes.iter().map(|c| (c.id, c)).collect();
        let traits: HashMap<DefId, &'a TraitHir> =
            program.traits.iter().map(|t| (t.id, t)).collect();
        let consts: HashMap<DefId, &'a ConstHir> =
            program.consts.iter().map(|c| (c.id, c)).collect();
        let functions: HashMap<DefId, &'a FunctionHir> =
            program.functions.iter().map(|f| (f.id, f)).collect();
        let methods: HashMap<DefId, &'a MethodHir> =
            program.methods.iter().map(|m| (m.id, m)).collect();
        let newtypes: HashMap<DefId, &'a NewtypeHir> =
            program.newtypes.iter().map(|n| (n.id, n)).collect();
        let subsets: HashMap<DefId, &'a SubsetTypeHir> =
            program.subsets.iter().map(|s| (s.id, s)).collect();

        let main_method = program
            .methods
            .iter()
            .find(|m| {
                !m.is_ghost && !m.is_included && m.name == "Main" && m.enclosing_datatype.is_none()
            })
            .or_else(|| {
                program
                    .methods
                    .iter()
                    .find(|m| !m.is_ghost && m.name == "Main" && m.enclosing_datatype.is_none())
            });

        let test_methods = program
            .methods
            .iter()
            .filter(|m| !m.is_ghost && !m.is_included && m.is_test)
            .filter(|m| {
                test_filters.is_empty()
                    || test_filters
                        .iter()
                        .any(|pat| m.full_name.contains(pat) || m.name.contains(pat))
            })
            .collect();

        Self {
            program,
            datatypes,
            classes,
            traits,
            consts,
            functions,
            methods,
            newtypes,
            subsets,
            main_method,
            test_methods,
        }
    }

    #[must_use]
    pub fn unwrap_ty<'b>(&self, mut ty: &'b Ty) -> &'b Ty {
        let mut depth = 0_usize;
        while depth < 16 {
            depth += 1;
            match ty {
                Ty::Ghost(inner) => ty = inner.as_ref(),
                Ty::Subset { base, .. } | Ty::Newtype { base, .. } => ty = base.as_ref(),
                other => return other,
            }
        }
        ty
    }
}

#[must_use]
pub fn is_ghost_stmt(stmt: &TypedStmt) -> bool {
    match &stmt.kind {
        TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Forall { .. }
        | TypedStmtKind::Opaque { .. } => true,
        TypedStmtKind::VarDecl { vars, .. } => !vars.is_empty() && vars.iter().all(|v| v.is_ghost),
        TypedStmtKind::Block(stmts) => !stmts.is_empty() && stmts.iter().all(is_ghost_stmt),
        _ => false,
    }
}

#[must_use]
pub fn sanitize_ident(raw: &str, reserved: &[&str]) -> String {
    let mut out = String::with_capacity(raw.len() + 2);
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        return "_id".to_owned();
    }
    if out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        out.insert(0, 'd');
    }
    if reserved.contains(&out.as_str()) {
        format!("d_{out}")
    } else {
        out
    }
}

#[must_use]
pub fn escape_string_lit(s: &str, rust_braces: bool) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => {
                if rust_braces {
                    out.push_str("\\0");
                } else {
                    out.push_str("\\u0000");
                }
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7F => {
                let code = c as u32;
                if rust_braces {
                    let _ = write!(out, "\\u{{{code:x}}}");
                } else {
                    let _ = write!(out, "\\u{code:04x}");
                }
            }
            c => out.push(c),
        }
    }
    out
}

#[must_use]
pub fn escape_char_lit(s: &str, rust_braces: bool) -> String {
    let ch = s.chars().next().unwrap_or('\0');
    match ch {
        '\\' => "\\\\".to_owned(),
        '\'' => "\\'".to_owned(),
        '"' => "\\\"".to_owned(),
        '\n' => "\\n".to_owned(),
        '\r' => "\\r".to_owned(),
        '\t' => "\\t".to_owned(),
        '\0' => {
            if rust_braces {
                "\\0".to_owned()
            } else {
                "\\u0000".to_owned()
            }
        }
        c if (c as u32) < 0x20 || c as u32 == 0x7F => {
            let code = c as u32;
            if rust_braces {
                format!("\\u{{{code:x}}}")
            } else {
                format!("\\u{code:04x}")
            }
        }
        c => c.to_string(),
    }
}

#[must_use]
pub fn method_is_compiled(m: &MethodHir) -> bool {
    !m.is_ghost && !m.is_included && (m.body.is_some() || !m.requires.is_empty() || m.is_test)
}

#[must_use]
pub fn func_is_compiled(f: &FunctionHir) -> bool {
    !f.is_included
        && (!f.is_ghost || f.by_method.is_some())
        && (f.body.is_some() || f.by_method.is_some())
}

#[must_use]
pub fn qual_type_name(module_path: &[String], name: &str) -> String {
    if module_path.is_empty() {
        name.to_owned()
    } else {
        format!("{}.{name}", module_path.join("."))
    }
}

pub fn disambiguate_top<S: std::hash::BuildHasher>(
    used: &mut HashSet<String, S>,
    clean: String,
    id: DefId,
) -> String {
    if clean == "dafny_Main" || used.insert(clean.clone()) {
        clean
    } else {
        let renamed = format!("{clean}_{}", id.0);
        used.insert(renamed.clone());
        renamed
    }
}

#[must_use]
pub fn ty_mentions_dt_id(cp: &CompiledProgram<'_>, ty: &Ty, dt_id: DefId) -> bool {
    match cp.unwrap_ty(ty) {
        Ty::Datatype { id, args, .. } => {
            *id == dt_id || args.iter().any(|a| ty_mentions_dt_id(cp, a, dt_id))
        }
        Ty::Seq(i) | Ty::Set(i) | Ty::ISet(i) | Ty::MultiSet(i) | Ty::Array { elem: i, .. } => {
            ty_mentions_dt_id(cp, i, dt_id)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_mentions_dt_id(cp, k, dt_id) || ty_mentions_dt_id(cp, v, dt_id)
        }
        Ty::Tuple(ts) => ts
            .iter()
            .filter(|t| !matches!(t, Ty::Ghost(_)))
            .any(|t| ty_mentions_dt_id(cp, t, dt_id)),
        Ty::Class { args, .. } | Ty::Trait { args, .. } => {
            args.iter().any(|a| ty_mentions_dt_id(cp, a, dt_id))
        }
        Ty::Arrow { params, ret, .. } => {
            params
                .iter()
                .filter(|p| !matches!(p, Ty::Ghost(_)))
                .any(|p| ty_mentions_dt_id(cp, p, dt_id))
                || ty_mentions_dt_id(cp, ret, dt_id)
        }
        _ => false,
    }
}

#[must_use]
pub fn compiled_tuple_indices(cp: &CompiledProgram<'_>, ty: &Ty) -> Option<Vec<usize>> {
    match cp.unwrap_ty(ty) {
        Ty::Tuple(ts) => Some(
            ts.iter()
                .enumerate()
                .filter_map(|(i, t)| (!matches!(t, Ty::Ghost(_))).then_some(i))
                .collect(),
        ),
        _ => None,
    }
}

#[must_use]
pub fn collect_ghost_locals(
    params: &[VarDeclHir],
    outs: &[VarDeclHir],
    stmts: &[TypedStmt],
) -> HashSet<LocalId> {
    fn visit_stmts(stmts: &[TypedStmt], out: &mut HashSet<LocalId>) {
        for s in stmts {
            match &s.kind {
                TypedStmtKind::Block(inner) | TypedStmtKind::Opaque { body: inner, .. } => {
                    visit_stmts(inner, out);
                }
                TypedStmtKind::VarDecl { vars, .. } => {
                    for v in vars {
                        if v.is_ghost {
                            out.insert(v.id);
                        }
                    }
                }
                TypedStmtKind::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    visit_stmts(then_branch, out);
                    if let Some(eb) = else_branch {
                        visit_stmts(std::slice::from_ref(eb.as_ref()), out);
                    }
                }
                TypedStmtKind::IfCase { cases } => {
                    for (_, body, _) in cases {
                        visit_stmts(body, out);
                    }
                }
                TypedStmtKind::While { body, .. } | TypedStmtKind::Forall { body, .. } => {
                    if let Some(b) = body {
                        visit_stmts(b, out);
                    }
                }
                TypedStmtKind::For { var, body, .. } => {
                    if var.is_ghost {
                        out.insert(var.id);
                    }
                    if let Some(b) = body {
                        visit_stmts(b, out);
                    }
                }
                TypedStmtKind::Match { cases, .. } => {
                    for c in cases {
                        visit_stmts(&c.body, out);
                    }
                }
                TypedStmtKind::Label { stmt, .. } => {
                    visit_stmts(std::slice::from_ref(stmt.as_ref()), out);
                }
                _ => {}
            }
        }
    }

    let mut out = HashSet::new();
    for v in params.iter().chain(outs.iter()) {
        if v.is_ghost {
            out.insert(v.id);
        }
    }
    visit_stmts(stmts, &mut out);
    out
}

#[must_use]
pub fn is_ghost_lhs<S: std::hash::BuildHasher>(
    cp: &CompiledProgram<'_>,
    ghost_locals: &HashSet<LocalId, S>,
    lhs: &TypedAssignLhs,
) -> bool {
    match lhs {
        TypedAssignLhs::Local(id, _, _, _) => ghost_locals.contains(id),
        TypedAssignLhs::Field {
            receiver,
            owner,
            field,
            ..
        } => {
            let cid = owner.or_else(|| match cp.unwrap_ty(&receiver.ty) {
                Ty::Class { id, .. } => Some(*id),
                _ => None,
            });
            cid.is_some_and(|id| {
                cp.classes
                    .get(&id)
                    .is_some_and(|cls| cls.fields.iter().any(|f| f.name == *field && f.is_ghost))
            })
        }
        TypedAssignLhs::Index { .. } => false,
    }
}

/// Extract a membership domain (`x in coll`) for `local_id` from a `SuchThat` predicate,
/// returning `(coll_expr, remaining_conjuncts)`.
#[must_use]
pub fn extract_such_that_domain(
    pred: &TypedExpr,
    local_id: LocalId,
) -> Option<(&TypedExpr, Vec<&TypedExpr>)> {
    fn collect_conjuncts<'a>(expr: &'a TypedExpr, out: &mut Vec<&'a TypedExpr>) {
        if let TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } = &expr.kind
        {
            collect_conjuncts(left, out);
            collect_conjuncts(right, out);
        } else {
            out.push(expr);
        }
    }

    let mut conjuncts = Vec::new();
    collect_conjuncts(pred, &mut conjuncts);
    for (idx, c) in conjuncts.iter().enumerate() {
        let domain = match &c.kind {
            TypedExprKind::Binary {
                op: BinOp::In,
                left,
                right,
            } if matches!(left.kind, TypedExprKind::Local(id, _) if id == local_id) => {
                Some(right.as_ref())
            }
            TypedExprKind::ChainedRel { first, ops }
                if ops.len() == 1
                    && ops[0].0 == BinOp::In
                    && matches!(first.kind, TypedExprKind::Local(id, _) if id == local_id) =>
            {
                Some(&ops[0].1)
            }
            _ => None,
        };
        if let Some(dom) = domain {
            let rem = conjuncts
                .into_iter()
                .enumerate()
                .filter_map(|(i, e)| (i != idx).then_some(e))
                .collect();
            return Some((dom, rem));
        }
    }
    None
}
