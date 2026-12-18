use std::collections::HashMap;
use std::fmt::Write as _;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MethodHir, ResolvedProgram, TypedStmt,
    TypedStmtKind,
};
use bayleaf_resolve::types::{DefId, Ty};

/// Target-neutral compiled representation of a resolved Dafny program (ghost items erased).
pub struct CompiledProgram<'a> {
    pub program: &'a ResolvedProgram,
    pub datatypes: HashMap<DefId, &'a DatatypeHir>,
    pub classes: HashMap<DefId, &'a ClassHir>,
    pub functions: HashMap<DefId, &'a FunctionHir>,
    pub methods: HashMap<DefId, &'a MethodHir>,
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
        let functions: HashMap<DefId, &'a FunctionHir> =
            program.functions.iter().map(|f| (f.id, f)).collect();
        let methods: HashMap<DefId, &'a MethodHir> =
            program.methods.iter().map(|m| (m.id, m)).collect();

        let main_method = program
            .methods
            .iter()
            .find(|m| {
                !m.is_ghost
                    && !m.is_included
                    && m.body.is_some()
                    && m.name == "Main"
                    && m.enclosing_datatype.is_none()
            })
            .or_else(|| {
                program.methods.iter().find(|m| {
                    !m.is_ghost
                        && m.body.is_some()
                        && m.name == "Main"
                        && m.enclosing_datatype.is_none()
                })
            });

        let test_methods = program
            .methods
            .iter()
            .filter(|m| !m.is_ghost && !m.is_included && m.body.is_some() && m.is_test)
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
            functions,
            methods,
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
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Forall { .. }
        | TypedStmtKind::Opaque { .. } => true,
        TypedStmtKind::VarDecl { vars, .. } => vars.iter().all(|v| v.is_ghost),
        TypedStmtKind::Block(stmts) => stmts.iter().all(is_ghost_stmt),
        TypedStmtKind::Label { stmt, .. } => is_ghost_stmt(stmt),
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

/// Escape a Go rune literal (double quote `"` must NOT be backslash-escaped in Go rune literals).
#[must_use]
pub fn escape_go_rune_lit(s: &str) -> String {
    let ch = s.chars().next().unwrap_or('\0');
    if ch == '"' {
        "\"".to_owned()
    } else {
        escape_char_lit(s, false)
    }
}

#[must_use]
pub fn const_is_compiled(c: &ConstHir) -> bool {
    !c.is_ghost && c.init.is_some()
}

#[must_use]
pub fn method_is_compiled(m: &MethodHir) -> bool {
    !m.is_ghost && m.body.is_some()
}

#[must_use]
pub fn func_is_compiled(f: &FunctionHir) -> bool {
    (!f.is_ghost || f.by_method.is_some()) && (f.body.is_some() || f.by_method.is_some())
}

#[must_use]
pub fn qual_type_name(module_path: &[String], name: &str) -> String {
    if module_path.is_empty() {
        name.to_owned()
    } else {
        format!("{}.{name}", module_path.join("."))
    }
}
