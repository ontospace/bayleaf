use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Write as _;

use bayleaf_core::regex::Regex;
use bayleaf_core::{Diagnostic, FileId, GeneralTraits, SourceMap, Span};
use bayleaf_resolve::datatypes::DatatypeRules;
use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeCtorHir, DatatypeHir, FieldHir, FunctionHir, MethodHir, NewtypeHir,
    ResolvedProgram, SubsetTypeHir, TraitHir, TypeParamHir, TypedAssignLhs, TypedAssignRhs,
    TypedExpr, TypedExprKind, TypedMatchCaseExpr, TypedPattern, TypedStmt, TypedStmtKind,
    TypedWitness, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::{BinOp, QuantKind, UnOp};

use crate::common::{collect_def_refs, collect_expr_refs};
use crate::outline::Outline;
use crate::test_main::qualified_name;
use crate::visit::for_each_child;

/// The source files, and how the program shows their names.
#[derive(Clone, Copy)]
pub struct SourceNames<'a> {
    pub map: &'a SourceMap,
    pub use_basename: bool,
    pub show_snippets: bool,
    pub verbose: bool,
}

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
    pub optimize_erasable_datatype_wrappers: bool,
    pub unicode_char: bool,
    pub(crate) pure_lambdas: OnceCell<HashSet<LocalId>>,
    /// The source files, if known, to give the location of a halt.
    pub sources: Option<SourceNames<'a>>,
    /// For each trait function and method, the members of other types that override it.
    pub overrides: HashMap<DefId, Vec<DefId>>,
    /// The members of the modules and types that Dafny does not compile. The generated code has
    /// them only if other code uses them.
    pub uncompiled: HashSet<DefId>,
    /// The abstract modules and the replaceable modules.
    abstract_modules: HashSet<Vec<String>>,
    pub(crate) datatype_rules: DatatypeRules,
}

impl<'a> CompiledProgram<'a> {
    /// Whether the generated code has the types of the module. A refining module has its own copies
    /// of the types of an abstract module.
    #[must_use]
    pub fn has_types_of(&self, module_path: &[String]) -> bool {
        !self.abstract_modules.contains(module_path)
    }

    /// Whether the generated code has the member `id` also if no code uses it.
    #[must_use]
    pub fn is_always_emitted(&self, id: DefId, is_included: bool) -> bool {
        !is_included && !self.uncompiled.contains(&id)
    }

    #[must_use]
    pub fn build(program: &'a ResolvedProgram, test_filters: &[String]) -> Self {
        Self::build_with_options(
            program,
            test_filters,
            true,
            GeneralTraits::Legacy,
            &Outline::default(),
        )
    }

    #[must_use]
    pub fn build_with_options(
        program: &'a ResolvedProgram,
        test_filters: &[String],
        optimize_erasable_datatype_wrappers: bool,
        general_traits: GeneralTraits,
        outline: &Outline,
    ) -> Self {
        let mut datatypes: HashMap<DefId, &'a DatatypeHir> =
            program.datatypes.iter().map(|d| (d.id, d)).collect();
        let mut classes: HashMap<DefId, &'a ClassHir> =
            program.classes.iter().map(|c| (c.id, c)).collect();
        let mut traits: HashMap<DefId, &'a TraitHir> =
            program.traits.iter().map(|t| (t.id, t)).collect();
        let mut consts: HashMap<DefId, &'a ConstHir> =
            program.consts.iter().map(|c| (c.id, c)).collect();
        let mut functions: HashMap<DefId, &'a FunctionHir> =
            program.functions.iter().map(|f| (f.id, f)).collect();
        let mut methods: HashMap<DefId, &'a MethodHir> =
            program.methods.iter().map(|m| (m.id, m)).collect();
        let mut newtypes: HashMap<DefId, &'a NewtypeHir> =
            program.newtypes.iter().map(|n| (n.id, n)).collect();
        let mut subsets: HashMap<DefId, &'a SubsetTypeHir> =
            program.subsets.iter().map(|s| (s.id, s)).collect();

        for (from, to) in &program.replaced_defs {
            replace_def(&mut datatypes, *from, *to);
            replace_def(&mut classes, *from, *to);
            replace_def(&mut traits, *from, *to);
            replace_def(&mut consts, *from, *to);
            replace_def(&mut functions, *from, *to);
            replace_def(&mut methods, *from, *to);
            replace_def(&mut newtypes, *from, *to);
            replace_def(&mut subsets, *from, *to);
        }

        let main_start = outline.main_method();
        let main_method = program.methods.iter().find(|m| {
            main_start.map_or_else(
                // The caller gave no outline.
                || outline.modules.is_empty() && m.name == "Main" && m.body.is_some(),
                |start| (m.span.file, m.span.start) == start,
            )
        });

        let test_filters: Vec<Regex> = (test_filters.iter())
            .filter_map(|pattern| Regex::new(pattern).ok())
            .collect();
        let mut test_methods: Vec<&MethodHir> = program
            .methods
            .iter()
            .filter(|m| !m.is_ghost && m.body.is_some() && m.is_test)
            .filter(|m| {
                test_filters.is_empty() || {
                    let name = qualified_name(program, m);
                    test_filters.iter().any(|pattern| pattern.is_match(&name))
                }
            })
            .collect();
        // Dafny compiles the default module last, and the members of a module before its types.
        let mut modules: Vec<&[String]> =
            outline.modules.iter().map(|m| m.path.as_slice()).collect();
        for m in &test_methods {
            if !modules.contains(&m.module_path.as_slice()) {
                modules.push(&m.module_path);
            }
        }
        test_methods.sort_by_key(|m| {
            let module = modules.iter().position(|p| *p == m.module_path.as_slice());
            (
                m.module_path.is_empty(),
                module,
                m.enclosing_datatype.is_some(),
                m.is_included,
            )
        });

        let datatype_rules = DatatypeRules::for_compilation(program, general_traits, |id| {
            (subsets.get(&id)).is_some_and(|s| matches!(s.witness, TypedWitness::Expr(_)))
        });
        let mut compiled = Self {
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
            optimize_erasable_datatype_wrappers,
            unicode_char: true,
            pure_lambdas: OnceCell::new(),
            sources: None,
            overrides: HashMap::new(),
            uncompiled: HashSet::new(),
            abstract_modules: (outline.modules.iter())
                .filter(|m| m.is_abstract)
                .map(|m| m.path.clone())
                .collect(),
            datatype_rules,
        };
        compiled.overrides = compute_overrides(&compiled);
        compiled.uncompiled = uncompiled_members(&compiled, outline);
        compiled
    }

    /// The text of an error. Without the source files, the error has no location.
    #[must_use]
    pub fn render(&self, error: &Diagnostic) -> String {
        let error = (error.clone()).with_refining_module(&self.program.refining_modules);
        self.sources.map_or_else(
            || format!("(0,-1): Error: {}", error.message),
            |s| {
                let text = if s.verbose {
                    error.render_verbose(s.map, s.use_basename, s.show_snippets)
                } else {
                    error.render(s.map, s.use_basename, s.show_snippets)
                };
                // Only a snippet has an empty line after it.
                let lines = if s.show_snippets {
                    &text
                } else {
                    text.trim_end()
                };
                lines.to_owned()
            },
        )
    }

    /// The text `file(line,col)` for a location.
    #[must_use]
    pub fn location(&self, span: Span) -> String {
        let prefix = self.halt_prefix(span);
        prefix.strip_suffix(": ").unwrap_or(&prefix).to_owned()
    }

    /// The `file(line,col): ` text that Dafny puts before the message of a halt.
    #[must_use]
    pub fn halt_prefix(&self, span: Span) -> String {
        self.sources
            .and_then(|s| Some((s.map.get(span.file)?, s.use_basename)))
            .map_or_else(String::new, |(file, use_basename)| {
                let at = file.line_col(span.start);
                let path = file.display_path(use_basename);
                format!("{path}({},{}): ", at.line, at.col_zero_based)
            })
    }

    /// The halt prefix for the first token of the first source file.
    #[must_use]
    pub fn first_token_prefix(&self) -> String {
        let file = FileId(0);
        let start = (self.sources.and_then(|s| s.map.get(file)))
            .map_or(0, |f| crate::target_limits::first_token_offset(&f.text));
        self.halt_prefix(Span {
            file,
            start,
            end: start,
        })
    }

    #[must_use]
    pub fn unwrap_ty<'b>(&self, mut ty: &'b Ty) -> &'b Ty
    where
        'a: 'b,
    {
        let mut depth = 0_usize;
        while depth < 16 {
            depth += 1;
            match ty {
                Ty::Ghost(inner) => ty = inner.as_ref(),
                Ty::Subset { base, .. } | Ty::Newtype { base, .. } => ty = base.as_ref(),
                Ty::Opaque { id, .. } => {
                    if let Some(concrete) = self.program.refined_opaque_tys.get(id) {
                        ty = concrete;
                    } else {
                        return ty;
                    }
                }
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
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Opaque { .. } => true,
        TypedStmtKind::Forall { body, .. } => {
            body.as_deref().is_none_or(|b| b.iter().all(is_ghost_stmt))
        }
        TypedStmtKind::VarDecl { vars, .. } => vars.iter().all(|v| v.is_ghost),
        TypedStmtKind::Block(stmts) => stmts.iter().all(is_ghost_stmt),
        TypedStmtKind::Label { stmt: inner, .. } => is_ghost_stmt(inner),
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
    match s.chars().next().unwrap_or('\0') {
        '\'' => "\\'".to_owned(),
        c => escape_string_lit(c.encode_utf8(&mut [0; 4]), rust_braces),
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
pub fn func_is_callable(cp: &CompiledProgram<'_>, f: &FunctionHir) -> bool {
    func_is_compiled(f)
        || (!f.is_ghost
            && f.enclosing_datatype
                .is_some_and(|oid| cp.traits.contains_key(&oid)))
}

#[must_use]
pub fn qual_type_name(module_path: &[String], name: &str) -> String {
    if module_path.is_empty() {
        name.to_owned()
    } else {
        format!("{}.{name}", module_path.join("."))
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
                Ty::Class { id, .. } | Ty::Trait { id, .. } => Some(*id),
                _ => None,
            });
            let has_ghost_field =
                |fields: &[FieldHir]| fields.iter().any(|f| f.name == *field && f.is_ghost);
            cid.is_some_and(|id| {
                (cp.classes.get(&id)).is_some_and(|cls| has_ghost_field(&cls.fields))
                    || (cp.traits.get(&id)).is_some_and(|tr| has_ghost_field(&tr.fields))
                    || (collect_transitive_traits(cp, id, &[]).iter())
                        .any(|(tr, _)| has_ghost_field(&tr.fields))
            })
        }
        TypedAssignLhs::Index { .. } => false,
    }
}

/// How Dafny shows a value in `print` or in the message of a halt.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrintForm {
    /// The characters of a string.
    Text,
    /// A sequence of characters whose static type does not show it: `['a', 'b']`.
    MaybeCharacters,
    Value,
}

fn is_abstract(ty: &Ty) -> bool {
    matches!(ty, Ty::TypeParam { .. } | Ty::Opaque { .. })
}

/// Dafny decides from the static type `ty`. With `erase`, a wrapper datatype has the type of its
/// field; Dafny looks through wrappers in `print`, but only in some targets in a halt.
#[must_use]
pub fn print_form(cp: &CompiledProgram<'_>, ty: &Ty, erase: bool) -> PrintForm {
    match cp.unwrap_ty(ty) {
        Ty::Seq(elem) if matches!(cp.unwrap_ty(elem), Ty::Char) => PrintForm::Text,
        Ty::Seq(elem) if is_abstract(cp.unwrap_ty(elem)) => PrintForm::MaybeCharacters,
        ty if is_abstract(ty) => PrintForm::MaybeCharacters,
        Ty::Datatype { id, args, .. } => {
            let wrapper = (cp.datatypes.get(id)).filter(|dt| is_erasable_wrapper_dt(cp, dt));
            let Some(wrapper) = wrapper else {
                return PrintForm::Value;
            };
            let ctor = wrapper.ctors.iter().find(|c| !c.is_ghost);
            let field = ctor.and_then(|c| c.params.iter().find(|p| !p.is_ghost));
            match field {
                Some(field) if erase => {
                    let params = wrapper.type_params.iter().map(|tp| tp.id);
                    let map: HashMap<u32, Ty> = params.zip(args.iter().cloned()).collect();
                    print_form(cp, &subst_ty_params(&field.ty, &map), erase)
                }
                _ => PrintForm::MaybeCharacters,
            }
        }
        _ => PrintForm::Value,
    }
}

#[must_use]
pub fn is_erasable_wrapper_dt(cp: &CompiledProgram<'_>, dt: &DatatypeHir) -> bool {
    if !cp.optimize_erasable_datatype_wrappers || dt.is_codatatype || !dt.extends.is_empty() {
        return false;
    }
    let has_compiled_const = cp
        .program
        .consts
        .iter()
        .any(|c| !c.is_ghost && !c.is_static && c.enclosing_type == Some(dt.id));
    if has_compiled_const {
        return false;
    }
    let compiled_ctors: Vec<_> = dt.ctors.iter().filter(|c| !c.is_ghost).collect();
    if compiled_ctors.len() != 1 {
        return false;
    }
    let non_ghost_params: Vec<_> = compiled_ctors[0]
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .collect();
    non_ghost_params.len() == 1 && !ty_mentions_dt_id(cp, &non_ghost_params[0].ty, dt.id)
}

#[must_use]
pub fn is_instance_ref_const<'a>(cp: &CompiledProgram<'a>, id: DefId) -> Option<&'a ConstHir> {
    let c = cp.consts.get(&id).copied()?;
    if !c.is_ghost
        && !c.is_static
        && c.enclosing_type.is_some_and(|eid| {
            cp.classes.contains_key(&eid)
                || cp.traits.contains_key(&eid)
                || (cp.datatypes.contains_key(&eid) && !should_emit_top_const_base(cp, c))
        })
    {
        Some(c)
    } else {
        None
    }
}

#[must_use]
pub fn is_compiled_noop<S: std::hash::BuildHasher>(
    cp: &CompiledProgram<'_>,
    ghost_locals: &HashSet<LocalId, S>,
    stmt: &TypedStmt,
) -> bool {
    if is_ghost_stmt(stmt) {
        return true;
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => stmts.iter().all(|s| is_compiled_noop(cp, ghost_locals, s)),
        TypedStmtKind::Assign { lhs, .. } => lhs.iter().all(|l| is_ghost_lhs(cp, ghost_locals, l)),
        TypedStmtKind::MethodCall { method, .. } => {
            cp.methods.get(method).is_some_and(|m| m.is_ghost)
        }
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            then_branch
                .iter()
                .all(|s| is_compiled_noop(cp, ghost_locals, s))
                && else_branch
                    .as_deref()
                    .is_none_or(|e| is_compiled_noop(cp, ghost_locals, e))
        }
        TypedStmtKind::While { body, .. }
        | TypedStmtKind::For { body, .. }
        | TypedStmtKind::Forall { body, .. } => body
            .as_deref()
            .is_none_or(|b| b.iter().all(|s| is_compiled_noop(cp, ghost_locals, s))),
        TypedStmtKind::Label { stmt: inner, .. } => is_compiled_noop(cp, ghost_locals, inner),
        _ => false,
    }
}

#[must_use]
pub fn tail_call_rewrite_args<S: std::hash::BuildHasher>(
    cp: &CompiledProgram<'_>,
    ghost_locals: &HashSet<LocalId, S>,
    self_id: DefId,
    ret_ids: &[LocalId],
    outs: &[TypedAssignLhs],
    called_method: DefId,
    tail: &[TypedStmt],
) -> bool {
    if called_method != self_id || !tail.iter().all(|s| is_compiled_noop(cp, ghost_locals, s)) {
        return false;
    }
    let non_ghost_outs: Vec<LocalId> = outs
        .iter()
        .filter(|l| !is_ghost_lhs(cp, ghost_locals, l))
        .filter_map(|l| match l {
            TypedAssignLhs::Local(id, ..) => Some(*id),
            _ => None,
        })
        .collect();
    non_ghost_outs == ret_ids
}

#[must_use]
pub fn expr_mentions_any_local<S: std::hash::BuildHasher>(
    expr: &TypedExpr,
    ids: &HashSet<LocalId, S>,
) -> bool {
    if ids.is_empty() {
        return false;
    }
    match &expr.kind {
        TypedExprKind::Local(id, _) => ids.contains(id),
        TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Cardinality(inner)
        | TypedExprKind::TupleIndex {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDiscriminator {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDestructor {
            receiver: inner, ..
        }
        | TypedExprKind::MultiSetFrom(inner)
        | TypedExprKind::MapMember {
            receiver: inner, ..
        }
        | TypedExprKind::RealFloor(inner)
        | TypedExprKind::FieldRead {
            receiver: inner, ..
        }
        | TypedExprKind::ArrayLength {
            receiver: inner, ..
        }
        | TypedExprKind::Cast { expr: inner, .. }
        | TypedExprKind::IsType { expr: inner, .. }
        | TypedExprKind::Old { expr: inner, .. }
        | TypedExprKind::Fresh { expr: inner, .. }
        | TypedExprKind::ConstRef(_, _, Some(inner), _) => expr_mentions_any_local(inner, ids),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => expr_mentions_any_local(left, ids) || expr_mentions_any_local(right, ids),
        TypedExprKind::ChainedRel { first, ops } => {
            expr_mentions_any_local(first, ids)
                || ops.iter().any(|(_, r)| expr_mentions_any_local(r, ids))
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::Unchanged { exprs: xs, .. }
        | TypedExprKind::DatatypeCtor { args: xs, .. } => {
            xs.iter().any(|x| expr_mentions_any_local(x, ids))
        }
        TypedExprKind::MapDisplay { entries, .. } => entries
            .iter()
            .any(|(k, v)| expr_mentions_any_local(k, ids) || expr_mentions_any_local(v, ids)),
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            receiver
                .as_deref()
                .is_some_and(|r| expr_mentions_any_local(r, ids))
                || args.iter().any(|a| expr_mentions_any_local(a, ids))
        }
        TypedExprKind::Apply { callee, args } => {
            expr_mentions_any_local(callee, ids)
                || args.iter().any(|a| expr_mentions_any_local(a, ids))
        }
        TypedExprKind::Index { receiver, indices } => {
            expr_mentions_any_local(receiver, ids)
                || indices.iter().any(|i| expr_mentions_any_local(i, ids))
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_mentions_any_local(cond, ids)
                || expr_mentions_any_local(then_branch, ids)
                || expr_mentions_any_local(else_branch, ids)
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            let shadowed: HashSet<LocalId> = ids
                .iter()
                .copied()
                .filter(|id| !vars.iter().any(|v| v.id == *id))
                .collect();
            rhs.iter().any(|r| expr_mentions_any_local(r, ids))
                || expr_mentions_any_local(body, &shadowed)
        }
        _ => false,
    }
}

pub enum BinderDomain<'a> {
    /// The one value that an equality permits.
    Exact(Cow<'a, TypedExpr>),
    Collection(&'a TypedExpr),
    Subsets {
        superset: &'a TypedExpr,
        strict: bool,
    },
    IntRange {
        lo: Cow<'a, TypedExpr>,
        lo_inc: bool,
        hi: Cow<'a, TypedExpr>,
        hi_inc: bool,
    },
    IntFrom {
        lo: Cow<'a, TypedExpr>,
        lo_inc: bool,
    },
    IntUpTo {
        hi: Cow<'a, TypedExpr>,
        hi_inc: bool,
    },
    IntUnbounded,
    Bool,
    Char,
    BitVec(u32),
    NullaryDatatype(DefId),
}

pub fn collect_conjuncts<'a>(expr: &'a TypedExpr, out: &mut Vec<&'a TypedExpr>) {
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

fn is_binder_local(mut expr: &TypedExpr, bid: LocalId) -> bool {
    while let TypedExprKind::Cast { expr: inner, .. } = &expr.kind {
        expr = inner;
    }
    matches!(expr.kind, TypedExprKind::Local(id, _) if id == bid)
}

#[must_use]
#[allow(clippy::too_many_lines)]
pub fn extract_binder_domain<'a, S: std::hash::BuildHasher>(
    conjuncts: &[&'a TypedExpr],
    var_id: LocalId,
    var_ty: &Ty,
    unbound: &HashSet<LocalId, S>,
    cp: &CompiledProgram<'_>,
    allow_unbounded: bool,
) -> Option<(BinderDomain<'a>, Vec<&'a TypedExpr>)> {
    fn collect_atoms<'a>(e: &'a TypedExpr, out: &mut Vec<(BinOp, &'a TypedExpr, &'a TypedExpr)>) {
        match &e.kind {
            TypedExprKind::Binary {
                op: BinOp::And,
                left,
                right,
            } => {
                collect_atoms(left, out);
                collect_atoms(right, out);
            }
            TypedExprKind::Binary { op, left, right } => out.push((*op, left, right)),
            TypedExprKind::ChainedRel { first, ops } => {
                let mut prev = first.as_ref();
                for (op, rhs) in ops {
                    out.push((*op, prev, rhs));
                    prev = rhs;
                }
            }
            _ => {}
        }
    }

    let mut atoms = Vec::new();
    for (idx, c) in conjuncts.iter().enumerate() {
        if let TypedExprKind::Binary {
            op: BinOp::In,
            left,
            right,
        } = &c.kind
            && is_binder_local(left, var_id)
            && !expr_mentions_any_local(right, unbound)
        {
            // The domain implies this conjunct only; each other `in` is still a filter.
            let mut rem = conjuncts.to_vec();
            rem.remove(idx);
            return Some((BinderDomain::Collection(right), rem));
        }
        collect_atoms(c, &mut atoms);
    }

    let unwrapped = cp.unwrap_ty(var_ty);
    let is_integer = |ty: &Ty| matches!(cp.unwrap_ty(ty), Ty::Int | Ty::Nat);
    for (op, lhs, rhs) in &atoms {
        if *op == BinOp::Eq
            && let Some((value, _)) = solve_for(cp, lhs, rhs, var_id, unbound)
            && (cp.unwrap_ty(&value.ty) == unwrapped
                || is_integer(&value.ty) && is_integer(unwrapped))
        {
            return Some((BinderDomain::Exact(value), conjuncts.to_vec()));
        }
    }
    if matches!(unwrapped, Ty::Set(_) | Ty::ISet(_)) {
        for (op, lhs, rhs) in &atoms {
            let candidate = match op {
                BinOp::Le | BinOp::Lt
                    if is_binder_local(lhs, var_id) && !expr_mentions_any_local(rhs, unbound) =>
                {
                    Some((*rhs, *op == BinOp::Lt))
                }
                BinOp::Ge | BinOp::Gt
                    if is_binder_local(rhs, var_id) && !expr_mentions_any_local(lhs, unbound) =>
                {
                    Some((*lhs, *op == BinOp::Gt))
                }
                _ => None,
            };
            if let Some((superset, strict)) = candidate
                && matches!(cp.unwrap_ty(&superset.ty), Ty::Set(_) | Ty::ISet(_))
            {
                return Some((
                    BinderDomain::Subsets { superset, strict },
                    conjuncts.to_vec(),
                ));
            }
        }
    }
    if matches!(unwrapped, Ty::Bool) {
        return Some((BinderDomain::Bool, conjuncts.to_vec()));
    }
    if matches!(unwrapped, Ty::Char) {
        return Some((BinderDomain::Char, conjuncts.to_vec()));
    }
    if let Ty::BitVec(w) = unwrapped {
        // Dafny has no search over bit vectors for `:|`.
        if allow_unbounded {
            return None;
        }
        if *w <= 20 {
            return Some((BinderDomain::BitVec(*w), conjuncts.to_vec()));
        }
    }
    if let Ty::Datatype { id, .. } = unwrapped
        && let Some(dt) = cp.datatypes.get(id)
        && !dt.ctors.is_empty()
        && dt
            .ctors
            .iter()
            .all(|c| c.is_ghost || c.params.iter().all(|p| p.is_ghost))
    {
        return Some((BinderDomain::NullaryDatatype(*id), conjuncts.to_vec()));
    }
    if matches!(unwrapped, Ty::Int | Ty::Nat | Ty::Ordinal | Ty::BitVec(_)) {
        let mut edges: Vec<BoundEdge<'a>> = Vec::new();
        for (op, l, r) in atoms {
            let (strict, small, large) = match op {
                BinOp::Lt => (true, l, r),
                BinOp::Le => (false, l, r),
                BinOp::Gt => (true, r, l),
                BinOp::Ge => (false, r, l),
                _ => continue,
            };
            // `x + 1 < y` is a bound of `x` too.
            edges.push(match solve_for(cp, small, large, var_id, unbound) {
                Some((value, true)) => (Cow::Borrowed(binder_side(small, var_id)), strict, value),
                Some((value, false)) => (value, strict, Cow::Borrowed(binder_side(large, var_id))),
                None => (Cow::Borrowed(small), strict, Cow::Borrowed(large)),
            });
        }
        // A search with `:|` needs no upper or lower bound, so Dafny does not look for bounds
        // through other variables there.
        let hops = if allow_unbounded { 0 } else { 4 };
        let lo = find_bound(&edges, var_id, unbound, true, hops);
        let hi = find_bound(&edges, var_id, unbound, false, hops);
        match (lo, hi) {
            (Some((lo_e, lo_strict)), Some((hi_e, hi_strict))) => {
                return Some((
                    BinderDomain::IntRange {
                        lo: lo_e,
                        lo_inc: !lo_strict,
                        hi: hi_e,
                        hi_inc: !hi_strict,
                    },
                    conjuncts.to_vec(),
                ));
            }
            (Some((lo_e, lo_strict)), None) if allow_unbounded => {
                return Some((
                    BinderDomain::IntFrom {
                        lo: lo_e,
                        lo_inc: !lo_strict,
                    },
                    conjuncts.to_vec(),
                ));
            }
            (None, Some((hi_e, hi_strict))) if allow_unbounded => {
                return Some((
                    BinderDomain::IntUpTo {
                        hi: hi_e,
                        hi_inc: !hi_strict,
                    },
                    conjuncts.to_vec(),
                ));
            }
            (None, None) if allow_unbounded => {
                return Some((BinderDomain::IntUnbounded, conjuncts.to_vec()));
            }
            _ => {}
        }
    }
    None
}

/// Splits the conjuncts that remain after a binder gets its domain into those to test now and those
/// to test when the `later` binders have values.
///
/// The type constraints come first because the other conjuncts can be well-formed only for values of
/// the binder's type. For the same reason, a conjunct never moves in front of one that precedes it.
#[must_use]
pub fn split_binder_guards<'a, S: std::hash::BuildHasher>(
    remaining: Vec<&'a TypedExpr>,
    type_constraints: &[TypedExpr],
    later: &HashSet<LocalId, S>,
) -> (Vec<&'a TypedExpr>, Vec<&'a TypedExpr>) {
    let (types, conjuncts): (Vec<_>, Vec<_>) = remaining
        .into_iter()
        .partition(|c| type_constraints.iter().any(|t| std::ptr::eq(t, *c)));
    let (mut deferred, mut now): (Vec<_>, Vec<_>) = types
        .into_iter()
        .partition(|c| expr_mentions_any_local(c, later));
    let first_deferred = conjuncts
        .iter()
        .position(|c| expr_mentions_any_local(c, later))
        .unwrap_or(conjuncts.len());
    let (head, tail) = conjuncts.split_at(first_deferred);
    now.extend(head);
    deferred.extend(tail);
    (now, deferred)
}

/// The target's code for a search with a limit. `$l` is the limit and `$c` counts down one loop.
pub struct SearchSyntax {
    pub start: &'static str,
    pub count: &'static str,
    pub check: &'static str,
}

/// Adds Dafny's limit to the loops of a `:|` search.
///
/// An endless inner loop would never give the outer loops their next value. For that reason each
/// loop tries only 5 values at first, and the search starts again with twice as many.
pub struct SearchLimit {
    var: String,
    syntax: &'static SearchSyntax,
}

impl SearchLimit {
    pub fn start(var: String, syntax: &'static SearchSyntax, opens: &mut Vec<String>) -> Self {
        opens.push(syntax.start.replace("$l", &var));
        Self { var, syntax }
    }

    /// Puts the type constraints first, because Dafny takes a bound from the type if there is one.
    pub fn order_conjuncts<'a>(
        conjuncts: &mut Vec<&'a TypedExpr>,
        type_constraints: &'a [TypedExpr],
    ) {
        conjuncts.rotate_right(type_constraints.len());
    }

    /// `loop_start` is the index in `opens` of the loop to limit, and `opens` ends in its body.
    pub fn count(&self, counter: &str, loop_start: usize, opens: &mut Vec<String>) {
        let text = |template: &str| template.replace("$l", &self.var).replace("$c", counter);
        opens.insert(loop_start, text(self.syntax.count));
        opens.push(text(self.syntax.check));
    }
}

/// Whether Dafny limits the loops of a search: it has more than one variable, and one is unbounded.
#[must_use]
pub fn search_needs_limit(
    cp: &CompiledProgram<'_>,
    binders: &[(LocalId, String, Ty)],
    conjuncts: &[&TypedExpr],
    type_constraints: &[TypedExpr],
) -> bool {
    if binders.len() < 2 {
        return false;
    }
    let mut rem = conjuncts.to_vec();
    let mut unbounded = false;
    for (idx, (id, _, ty)) in binders.iter().enumerate() {
        let unbound: HashSet<LocalId> = binders[idx..].iter().map(|b| b.0).collect();
        let later: HashSet<LocalId> = binders[idx + 1..].iter().map(|b| b.0).collect();
        let Some((domain, next)) = extract_binder_domain(&rem, *id, ty, &unbound, cp, true) else {
            return false;
        };
        unbounded |= matches!(
            domain,
            BinderDomain::IntFrom { .. }
                | BinderDomain::IntUpTo { .. }
                | BinderDomain::IntUnbounded
        );
        rem = split_binder_guards(next, type_constraints, &later).1;
    }
    unbounded
}

/// Splits `guards` into type constraints, which Dafny tests before it counts a value, and others.
#[must_use]
pub fn split_type_guards<'a>(
    guards: Vec<&'a TypedExpr>,
    type_constraints: &[TypedExpr],
) -> (Vec<&'a TypedExpr>, Vec<&'a TypedExpr>) {
    guards
        .into_iter()
        .partition(|c| type_constraints.iter().any(|t| std::ptr::eq(t, *c)))
}

type BoundEdge<'a> = (Cow<'a, TypedExpr>, bool, Cow<'a, TypedExpr>);

/// Removes the terms that Dafny moves to the other side of a comparison, down to the binder.
fn binder_side(mut expr: &TypedExpr, var_id: LocalId) -> &TypedExpr {
    let only_var = HashSet::from([var_id]);
    while let TypedExprKind::Binary {
        op: op @ (BinOp::Add | BinOp::Sub),
        left,
        right,
    } = &expr.kind
    {
        expr = match (op, expr_mentions_any_local(left, &only_var)) {
            (_, true) => left,
            (BinOp::Add, false) => right,
            _ => break,
        };
    }
    expr
}

/// Solves a comparison of `left` and `right` for the binder: `x + a == b` gives `b - a`.
///
/// The flag tells whether the binder is in `left`. There is no solution if the binder is on both
/// sides, or if the result needs a variable that has no value yet.
fn solve_for<'a, S: std::hash::BuildHasher>(
    cp: &CompiledProgram<'_>,
    left: &'a TypedExpr,
    right: &'a TypedExpr,
    var_id: LocalId,
    unbound: &HashSet<LocalId, S>,
) -> Option<(Cow<'a, TypedExpr>, bool)> {
    let only_var = HashSet::from([var_id]);
    let in_left = expr_mentions_any_local(left, &only_var);
    if in_left == expr_mentions_any_local(right, &only_var) {
        return None;
    }
    let (mut side, other) = if in_left {
        (left, right)
    } else {
        (right, left)
    };
    let mut value = Cow::Borrowed(other);
    while let TypedExprKind::Binary {
        op: op @ (BinOp::Add | BinOp::Sub),
        left: a,
        right: b,
    } = &side.kind
    {
        // Integers only: the result of a subtraction can be outside of a `newtype`.
        if !matches!(cp.unwrap_ty(&side.ty), Ty::Int | Ty::Nat) {
            return None;
        }
        let in_a = expr_mentions_any_local(a, &only_var);
        let (rest, term, inverse) = match op {
            _ if in_a && expr_mentions_any_local(b, &only_var) => return None,
            BinOp::Add if in_a => (a, b, BinOp::Sub),
            BinOp::Add => (b, a, BinOp::Sub),
            _ if in_a => (a, b, BinOp::Add),
            _ => return None,
        };
        value = Cow::Owned(TypedExpr {
            span: side.span,
            ty: Ty::Int,
            kind: TypedExprKind::Binary {
                op: inverse,
                left: Box::new(value.into_owned()),
                right: term.clone(),
            },
        });
        side = rest;
    }
    let is_binder = matches!(side.kind, TypedExprKind::Local(id, _) if id == var_id);
    (is_binder && !expr_mentions_any_local(&value, unbound)).then_some((value, in_left))
}

/// The value of an integer literal.
fn literal_value(expr: &TypedExpr) -> Option<i128> {
    match &expr.kind {
        TypedExprKind::IntLit(text) => text.replace('_', "").parse().ok(),
        TypedExprKind::Cast { expr, .. } => literal_value(expr),
        _ => None,
    }
}

/// Finds the bound that Dafny uses: the first one, or the tightest one if all are literals.
fn find_bound<'a, S: std::hash::BuildHasher>(
    edges: &[BoundEdge<'a>],
    var_id: LocalId,
    unbound: &HashSet<LocalId, S>,
    find_lower: bool,
    max_hops: usize,
) -> Option<(Cow<'a, TypedExpr>, bool)> {
    // Prefer a direct bound to a bound through other locals.
    let mut best: Option<(&Cow<'a, TypedExpr>, bool)> = None;
    for (l, strict, r) in edges {
        let (binder, bound) = if find_lower { (r, l) } else { (l, r) };
        if !is_binder_local(binder, var_id) || expr_mentions_any_local(bound, unbound) {
            continue;
        }
        // Dafny writes `x > 3` as `x >= 3 + 1` and `x <= 3` as `x < 3 + 1`: not literals.
        let literal = |e: &TypedExpr, strict: bool| {
            (strict != find_lower).then(|| literal_value(e)).flatten()
        };
        let is_better = best.is_none_or(|(old, old_strict)| {
            let values = (literal(old, old_strict), literal(bound, *strict));
            matches!(values, (Some(old), Some(new)) if if find_lower { new > old } else { new < old })
        });
        if is_better {
            best = Some((bound, *strict));
        }
    }
    if let Some((bound, strict)) = best {
        return Some((bound.clone(), strict));
    }
    let mut visited = HashSet::from([var_id]);
    let mut frontier = vec![(var_id, false)];
    for _ in 0..max_hops {
        let mut next = Vec::new();
        for (cur_id, cur_strict) in frontier {
            for (l, strict, r) in edges {
                let (end, bound) = if find_lower { (r, l) } else { (l, r) };
                if !matches!(end.kind, TypedExprKind::Local(id, _) if id == cur_id) {
                    continue;
                }
                let strict = cur_strict || *strict;
                if !expr_mentions_any_local(bound, unbound) {
                    return Some((bound.clone(), strict));
                }
                if let TypedExprKind::Local(id, _) = bound.kind
                    && visited.insert(id)
                {
                    next.push((id, strict));
                }
            }
        }
        if next.is_empty() {
            break;
        }
        frontier = next;
    }
    None
}

#[must_use]
pub fn expr_has_tail_fn_call(expr: &TypedExpr, self_id: DefId) -> bool {
    match &expr.kind {
        TypedExprKind::FunctionCall { func, .. } => *func == self_id,
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            expr_has_tail_fn_call(then_branch, self_id)
                || expr_has_tail_fn_call(else_branch, self_id)
        }
        TypedExprKind::Match { cases, .. } => cases
            .iter()
            .any(|c| expr_has_tail_fn_call(&c.body, self_id)),
        TypedExprKind::Let { body, .. } => expr_has_tail_fn_call(body, self_id),
        _ => false,
    }
}

#[must_use]
pub fn stmts_have_tail_self_call<S: std::hash::BuildHasher>(
    cp: &CompiledProgram<'_>,
    ghost_locals: &HashSet<LocalId, S>,
    self_id: DefId,
    ret_ids: &[LocalId],
    stmts: &[TypedStmt],
) -> bool {
    let Some(last_idx) = stmts
        .iter()
        .rposition(|s| !is_compiled_noop(cp, ghost_locals, s))
    else {
        return false;
    };
    let tail = &stmts[last_idx + 1..];
    match &stmts[last_idx].kind {
        TypedStmtKind::MethodCall { method, outs, .. } => {
            tail_call_rewrite_args(cp, ghost_locals, self_id, ret_ids, outs, *method, tail)
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            tail_fn_assign_call(cp, ghost_locals, self_id, ret_ids, lhs, rhs).is_some()
        }
        TypedStmtKind::Block(inner) => {
            stmts_have_tail_self_call(cp, ghost_locals, self_id, ret_ids, inner)
        }
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            stmts_have_tail_self_call(cp, ghost_locals, self_id, ret_ids, then_branch)
                || else_branch.as_deref().is_some_and(|eb| {
                    stmts_have_tail_self_call(
                        cp,
                        ghost_locals,
                        self_id,
                        ret_ids,
                        std::slice::from_ref(eb),
                    )
                })
        }
        TypedStmtKind::IfCase { cases } => cases
            .iter()
            .any(|(_, b, _)| stmts_have_tail_self_call(cp, ghost_locals, self_id, ret_ids, b)),
        TypedStmtKind::Match { cases, .. } => cases
            .iter()
            .any(|c| stmts_have_tail_self_call(cp, ghost_locals, self_id, ret_ids, &c.body)),
        TypedStmtKind::Label { stmt: inner, .. } => stmts_have_tail_self_call(
            cp,
            ghost_locals,
            self_id,
            ret_ids,
            std::slice::from_ref(inner.as_ref()),
        ),
        _ => false,
    }
}

#[must_use]
pub fn quantifier_domain_parts<'a>(
    kind: QuantKind,
    range: Option<&'a TypedExpr>,
    body: &'a TypedExpr,
) -> (Vec<&'a TypedExpr>, Option<&'a TypedExpr>) {
    range.map_or_else(
        || {
            if kind == QuantKind::Forall
                && let TypedExprKind::Binary {
                    op: BinOp::Implies,
                    left,
                    right,
                } = &body.kind
            {
                let mut c = Vec::new();
                collect_conjuncts(left, &mut c);
                (c, Some(right.as_ref()))
            } else if kind == QuantKind::Exists {
                let mut c = Vec::new();
                collect_conjuncts(body, &mut c);
                (c, None)
            } else {
                (Vec::new(), Some(body))
            }
        },
        |r| {
            let mut c = Vec::new();
            collect_conjuncts(r, &mut c);
            (c, Some(body))
        },
    )
}

/// Returns `Some(coll)` when `forall x :: !(x in coll)` or `forall x :: x !in coll`
/// reduces directly to testing emptiness of `coll`.
#[must_use]
pub fn empty_collection_quantifier<'a>(
    kind: QuantKind,
    binders: &[VarDeclHir],
    range: Option<&'a TypedExpr>,
    body: &'a TypedExpr,
) -> Option<&'a TypedExpr> {
    if kind != QuantKind::Forall || range.is_some() || binders.len() != 1 {
        return None;
    }
    let bid = binders[0].id;
    let (mem, expected_op) = match &body.kind {
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr,
        } => (&expr.kind, BinOp::In),
        other => (other, BinOp::NotIn),
    };
    if let TypedExprKind::Binary { op, left, right } = mem
        && *op == expected_op
        && matches!(&left.kind, TypedExprKind::Local(id, _) if *id == bid)
        && !expr_mentions_any_local(right, &HashSet::from([bid]))
    {
        Some(right.as_ref())
    } else {
        None
    }
}

/// Collects the declarations that the default value of `ty` uses.
fn collect_default_value_refs(
    cp: &CompiledProgram<'_>,
    ty: &Ty,
    visited: &mut HashSet<DefId>,
    out: &mut VecDeque<DefId>,
) {
    match ty {
        Ty::Subset { id, base, .. } | Ty::Newtype { id, base, .. } => {
            let witness = (cp.subsets.get(id).map(|s| &s.witness))
                .or_else(|| cp.newtypes.get(id).map(|n| &n.witness));
            if let Some(TypedWitness::Expr(w)) = witness {
                collect_expr_refs(w, out);
            } else {
                collect_default_value_refs(cp, base, visited, out);
            }
        }
        Ty::Tuple(elems) => {
            for e in elems {
                collect_default_value_refs(cp, e, visited, out);
            }
        }
        Ty::Datatype { id, args, .. } if visited.insert(*id) => {
            for a in args {
                collect_default_value_refs(cp, a, visited, out);
            }
            let ctor = (cp.datatypes.get(id)).and_then(|dt| choose_grounding_ctor(cp, dt));
            for p in ctor.iter().flat_map(|c| &c.params) {
                collect_default_value_refs(cp, &p.ty, visited, out);
            }
        }
        _ => {}
    }
}

#[must_use]
pub fn order_emitted_top_consts<'a, S: std::hash::BuildHasher>(
    cp: &CompiledProgram<'a>,
    reachable: &HashSet<DefId, S>,
) -> Vec<&'a ConstHir> {
    /// Puts the constants that the code of `id` reads, also through calls, before `id` itself.
    fn visit<'a>(
        cp: &CompiledProgram<'a>,
        id: DefId,
        by_id: &HashMap<DefId, &'a ConstHir>,
        visited: &mut HashSet<DefId>,
        ordered: &mut Vec<&'a ConstHir>,
    ) {
        if !visited.insert(id) {
            return;
        }
        let mut deps = VecDeque::new();
        if let Some(c) = cp.consts.get(&id)
            && c.init.is_none()
        {
            collect_default_value_refs(cp, &c.ty, &mut HashSet::new(), &mut deps);
        }
        collect_def_refs(cp, id, &mut deps);
        for dep in deps {
            visit(cp, dep, by_id, visited, ordered);
        }
        if let Some(c) = by_id.get(&id) {
            ordered.push(c);
        }
    }

    let top_consts: Vec<&ConstHir> = cp
        .program
        .consts
        .iter()
        .filter(|c| {
            should_emit_top_const_base(cp, c)
                && (cp.is_always_emitted(c.id, c.is_included) || reachable.contains(&c.id))
        })
        .collect();
    let by_id: HashMap<DefId, &ConstHir> = top_consts.iter().map(|c| (c.id, *c)).collect();
    let mut visited = HashSet::new();
    let mut ordered = Vec::with_capacity(top_consts.len());
    for c in top_consts {
        visit(cp, c.id, &by_id, &mut visited, &mut ordered);
    }
    ordered
}

#[must_use]
#[allow(clippy::too_many_lines)]
pub fn expr_uses_this(e: &TypedExpr) -> bool {
    match &e.kind {
        TypedExprKind::This => true,
        TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Cardinality(inner)
        | TypedExprKind::TupleIndex {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDiscriminator {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDestructor {
            receiver: inner, ..
        }
        | TypedExprKind::MultiSetFrom(inner)
        | TypedExprKind::MapMember {
            receiver: inner, ..
        }
        | TypedExprKind::RealFloor(inner)
        | TypedExprKind::FieldRead {
            receiver: inner, ..
        }
        | TypedExprKind::ArrayLength {
            receiver: inner, ..
        }
        | TypedExprKind::Cast { expr: inner, .. }
        | TypedExprKind::IsType { expr: inner, .. }
        | TypedExprKind::StmtExpr { expr: inner, .. }
        | TypedExprKind::ConstRef(_, _, Some(inner), _) => expr_uses_this(inner),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => expr_uses_this(left) || expr_uses_this(right),
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => xs.iter().any(expr_uses_this),
        TypedExprKind::Index { receiver, indices } => {
            expr_uses_this(receiver) || indices.iter().any(expr_uses_this)
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => expr_uses_this(receiver) || expr_uses_this(index) || expr_uses_this(value),
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            expr_uses_this(receiver)
                || start.as_deref().is_some_and(expr_uses_this)
                || end.as_deref().is_some_and(expr_uses_this)
        }
        TypedExprKind::MapDisplay { entries, .. } => entries
            .iter()
            .any(|(k, v)| expr_uses_this(k) || expr_uses_this(v)),
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => expr_uses_this(receiver) || updates.iter().any(|(_, v)| expr_uses_this(v)),
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            receiver.as_deref().is_some_and(expr_uses_this) || args.iter().any(expr_uses_this)
        }
        TypedExprKind::Apply { callee, args } => {
            expr_uses_this(callee) || args.iter().any(expr_uses_this)
        }
        TypedExprKind::Let { rhs, body, .. } => {
            rhs.iter().any(expr_uses_this) || expr_uses_this(body)
        }
        TypedExprKind::Match { scrutinee, cases } => {
            expr_uses_this(scrutinee) || cases.iter().any(|c| expr_uses_this(&c.body))
        }
        TypedExprKind::Lambda { body, .. } => expr_uses_this(body),
        TypedExprKind::Quantifier { range, body, .. } => {
            range.as_deref().is_some_and(expr_uses_this) || expr_uses_this(body)
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => {
            range.as_deref().is_some_and(expr_uses_this)
                || term.as_deref().is_some_and(expr_uses_this)
                || map_val.as_deref().is_some_and(expr_uses_this)
        }
        TypedExprKind::ChainedRel { first, ops } => {
            expr_uses_this(first) || ops.iter().any(|(_, r)| expr_uses_this(r))
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            dims.iter().any(expr_uses_this) || init.as_deref().is_some_and(expr_uses_this)
        }
        TypedExprKind::NewObject { args, .. } => args.iter().any(expr_uses_this),
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => expr_uses_this(cond) || expr_uses_this(then_branch) || expr_uses_this(else_branch),
        _ => false,
    }
}

fn should_emit_top_const_base(cp: &CompiledProgram<'_>, c: &ConstHir) -> bool {
    if c.is_ghost {
        return false;
    }
    c.enclosing_type.is_none()
        || c.is_static
        || (c.enclosing_type.is_some_and(|eid| {
            cp.datatypes
                .get(&eid)
                .is_some_and(|dt| dt.type_params.is_empty())
        }) && !c.init.as_ref().is_some_and(expr_uses_this))
}

#[must_use]
pub fn collect_class_traits<'a>(cp: &CompiledProgram<'a>, cls: &ClassHir) -> Vec<&'a TraitHir> {
    fn visit<'a>(
        cp: &CompiledProgram<'a>,
        tid: DefId,
        visited: &mut HashSet<DefId>,
        out: &mut Vec<&'a TraitHir>,
    ) {
        if !visited.insert(tid) {
            return;
        }
        let Some(tr) = cp.traits.get(&tid).copied() else {
            return;
        };
        for ext in &tr.extends {
            if let Ty::Trait { id, .. } = cp.unwrap_ty(ext) {
                visit(cp, *id, visited, out);
            }
        }
        out.push(tr);
    }

    let mut visited = HashSet::new();
    let mut out = Vec::new();
    for ext in &cls.extends {
        if let Ty::Trait { id, .. } = cp.unwrap_ty(ext) {
            visit(cp, *id, &mut visited, &mut out);
        }
    }
    out
}

/// Counts outer `Ty::Arrow` wrappers after unwrapping subsets/newtypes/ghost.
#[must_use]
pub fn arrow_depth<'a, 'b>(cp: &CompiledProgram<'a>, mut ty: &'b Ty) -> usize
where
    'a: 'b,
{
    let mut depth = 0_usize;
    while let Ty::Arrow { ret, .. } = cp.unwrap_ty(ty) {
        depth += 1;
        ty = ret.as_ref();
    }
    depth
}

/// Unwraps trivial single-statement blocks to expose a single `Assign` statement.
#[must_use]
pub fn unwrap_single_assign(stmts: &[TypedStmt]) -> Option<(&[TypedAssignLhs], &[TypedAssignRhs])> {
    if stmts.len() != 1 {
        return None;
    }
    match &stmts[0].kind {
        TypedStmtKind::Assign { lhs, rhs } => Some((lhs.as_slice(), rhs.as_slice())),
        TypedStmtKind::Block(inner) => unwrap_single_assign(inner),
        _ => None,
    }
}

/// Detects `ret := f(args...)` tail self-calls inside `by method` function bodies.
#[must_use]
pub fn tail_fn_assign_call<'a, S: std::hash::BuildHasher>(
    cp: &CompiledProgram<'_>,
    ghost_locals: &HashSet<LocalId, S>,
    self_id: DefId,
    ret_ids: &[LocalId],
    lhs: &[TypedAssignLhs],
    rhs: &'a [TypedAssignRhs],
) -> Option<(Option<&'a TypedExpr>, &'a [TypedExpr])> {
    let mut non_ghost: Vec<(&TypedAssignLhs, &'a TypedAssignRhs)> = lhs
        .iter()
        .zip(rhs.iter())
        .filter(|(l, _)| !is_ghost_lhs(cp, ghost_locals, l))
        .collect();
    if non_ghost.len() != 1 || ret_ids.len() != 1 {
        return None;
    }
    let (l, r) = non_ghost.pop()?;
    let TypedAssignLhs::Local(lid, ..) = l else {
        return None;
    };
    if *lid != ret_ids[0] {
        return None;
    }
    let TypedAssignRhs::Expr(TypedExpr {
        kind:
            TypedExprKind::FunctionCall {
                func,
                receiver,
                args,
                ..
            },
        ..
    }) = r
    else {
        return None;
    };
    if *func != self_id {
        return None;
    }
    Some((receiver.as_deref(), args.as_slice()))
}

/// Formats the Dafny display label for a datatype constructor (`Module.Dt.Ctor` or `Dt.Ctor`).
#[must_use]
pub fn dt_ctor_display_name(dt: &DatatypeHir, ctor: &DatatypeCtorHir) -> String {
    if ctor.is_ghost {
        // Such a value exists only as the default value, which is `null` in Dafny's code.
        return "null".to_owned();
    }
    let ctor_name = &ctor.name;
    dt.module_path.last().map_or_else(
        || format!("{}.{ctor_name}", dt.name),
        |last| format!("{last}.{}.{ctor_name}", dt.name),
    )
}

/// Uses the declaration `to` for `from`, which is in a replaced module.
fn replace_def<T>(defs: &mut HashMap<DefId, &T>, from: DefId, to: DefId) {
    if let Some(new) = defs.get(&to).copied() {
        defs.insert(from, new);
    }
}

/// Finds the members of the modules and types that Dafny does not compile.
fn uncompiled_members(cp: &CompiledProgram<'_>, outline: &Outline) -> HashSet<DefId> {
    let mut modules: HashSet<&[String]> = HashSet::new();
    let mut types: HashSet<(&[String], &str)> = HashSet::new();
    for module in &outline.modules {
        if !module.is_compiled {
            modules.insert(&module.path);
        }
        let uncompiled = module.types.iter().filter(|t| !t.is_compiled);
        types.extend(uncompiled.map(|t| (module.path.as_slice(), t.name.as_str())));
    }
    if modules.is_empty() && types.is_empty() {
        return HashSet::new();
    }
    let type_name = |id: DefId| {
        let class = cp.classes.get(&id).map(|c| c.name.as_str());
        let datatype = || cp.datatypes.get(&id).map(|d| d.name.as_str());
        let newtype = || cp.newtypes.get(&id).map(|n| n.name.as_str());
        let trait_name = || cp.traits.get(&id).map(|t| t.name.as_str());
        class.or_else(datatype).or_else(newtype).or_else(trait_name)
    };
    let functions = cp.program.functions.iter();
    let methods = cp.program.methods.iter();
    let consts = cp.program.consts.iter();
    functions
        .map(|f| (f.id, &f.module_path, f.enclosing_datatype))
        .chain(methods.map(|m| (m.id, &m.module_path, m.enclosing_datatype)))
        .chain(consts.map(|c| (c.id, &c.module_path, c.enclosing_type)))
        .filter(|(_, path, owner)| {
            let owner = owner.and_then(type_name);
            modules.contains(path.as_slice())
                || owner.is_some_and(|name| types.contains(&(path.as_slice(), name)))
        })
        .map(|(id, _, _)| id)
        .collect()
}

/// Maps each trait function and method to the members that override it.
fn compute_overrides(cp: &CompiledProgram<'_>) -> HashMap<DefId, Vec<DefId>> {
    let program = cp.program;
    let owners = (program.classes.iter())
        .map(|c| (c.id, &c.functions, &c.methods))
        .chain((program.traits.iter()).map(|t| (t.id, &t.functions, &t.methods)))
        .chain((program.datatypes.iter()).map(|d| (d.id, &d.functions, &d.methods)))
        .chain((program.newtypes.iter()).map(|n| (n.id, &n.functions, &n.methods)));
    let mut overrides: HashMap<DefId, Vec<DefId>> = HashMap::new();
    for (owner, functions, methods) in owners {
        if owner_extends(cp, owner).is_empty() {
            continue;
        }
        let mut members: HashMap<&str, DefId> = HashMap::new();
        for id in functions {
            if let Some(f) = cp.functions.get(id).filter(|f| !f.is_static) {
                members.insert(&f.name, *id);
            }
        }
        for id in methods {
            if let Some(m) = cp.methods.get(id).filter(|m| !m.is_static) {
                members.insert(&m.name, *id);
            }
        }
        for (tr, _) in collect_transitive_traits(cp, owner, &[]) {
            let inherited = (tr.functions.iter())
                .filter_map(|id| cp.functions.get(id).map(|f| (*id, f.name.as_str())))
                .chain(
                    (tr.methods.iter())
                        .filter_map(|id| cp.methods.get(id).map(|m| (*id, m.name.as_str()))),
                );
            for (id, name) in inherited {
                if let Some(own) = members.get(name) {
                    overrides.entry(id).or_default().push(*own);
                }
            }
        }
    }
    overrides
}

/// The compiled constructor that Dafny uses for the default value of `dt`.
///
/// There is none if Dafny uses a ghost constructor.
#[must_use]
pub fn choose_grounding_ctor<'a>(
    cp: &CompiledProgram<'_>,
    dt: &'a DatatypeHir,
) -> Option<&'a DatatypeCtorHir> {
    grounding_ctor(cp, dt).filter(|c| !c.is_ghost)
}

/// The constructor that Dafny uses for the default value of `dt`.
///
/// A ghost constructor has no compiled fields. Dafny's default is `null` then, but a program can
/// still call the members of that value. The generated code uses an instance that prints as `null`.
#[must_use]
pub fn grounding_ctor<'a>(
    cp: &CompiledProgram<'_>,
    dt: &'a DatatypeHir,
) -> Option<&'a DatatypeCtorHir> {
    cp.datatype_rules.usable_grounding_ctor(dt)
}

fn collect_pat_bound_locals(pat: &TypedPattern, out: &mut HashSet<LocalId>) {
    match pat {
        TypedPattern::Wildcard(..) | TypedPattern::Lit(_) => {}
        TypedPattern::Var(v) => {
            out.insert(v.id);
        }
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                collect_pat_bound_locals(a, out);
            }
        }
        TypedPattern::Or { left, .. } => collect_pat_bound_locals(left, out),
    }
}

fn push_free_local(
    id: LocalId,
    name: &str,
    bound: &HashSet<LocalId>,
    seen: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, String)>,
) {
    if !bound.contains(&id) && seen.insert(id) {
        out.push((id, name.to_owned()));
    }
}

#[allow(clippy::too_many_lines)]
fn collect_free_locals_rec(
    expr: &TypedExpr,
    bound: &HashSet<LocalId>,
    seen: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, String)>,
) {
    match &expr.kind {
        TypedExprKind::Local(id, name) => push_free_local(*id, name, bound, seen, out),
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. }
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Assigned(e)
        | TypedExprKind::ConstRef(_, _, Some(e), _) => collect_free_locals_rec(e, bound, seen, out),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            collect_free_locals_rec(left, bound, seen, out);
            collect_free_locals_rec(right, bound, seen, out);
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            for e in [receiver.as_ref(), index.as_ref(), value.as_ref()] {
                collect_free_locals_rec(e, bound, seen, out);
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_free_locals_rec(receiver, bound, seen, out);
            for e in start.as_deref().into_iter().chain(end.as_deref()) {
                collect_free_locals_rec(e, bound, seen, out);
            }
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_free_locals_rec(first, bound, seen, out);
            for (_, r) in ops {
                collect_free_locals_rec(r, bound, seen, out);
            }
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::Unchanged { exprs: xs, .. }
        | TypedExprKind::DatatypeCtor { args: xs, .. }
        | TypedExprKind::NewObject { args: xs, .. } => {
            for x in xs {
                collect_free_locals_rec(x, bound, seen, out);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_free_locals_rec(receiver, bound, seen, out);
            for (_, v) in updates {
                collect_free_locals_rec(v, bound, seen, out);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                collect_free_locals_rec(d, bound, seen, out);
            }
            if let Some(i) = init {
                collect_free_locals_rec(i, bound, seen, out);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_free_locals_rec(k, bound, seen, out);
                collect_free_locals_rec(v, bound, seen, out);
            }
        }
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            if let Some(r) = receiver {
                collect_free_locals_rec(r, bound, seen, out);
            }
            for a in args {
                collect_free_locals_rec(a, bound, seen, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_free_locals_rec(callee, bound, seen, out);
            for a in args {
                collect_free_locals_rec(a, bound, seen, out);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_free_locals_rec(receiver, bound, seen, out);
            for i in indices {
                collect_free_locals_rec(i, bound, seen, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            for e in [cond.as_ref(), then_branch.as_ref(), else_branch.as_ref()] {
                collect_free_locals_rec(e, bound, seen, out);
            }
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            for e in [k.as_ref(), left.as_ref(), right.as_ref()] {
                collect_free_locals_rec(e, bound, seen, out);
            }
        }
        TypedExprKind::Let {
            vars,
            is_such_that,
            rhs,
            body,
            ..
        } => {
            let mut inner = bound.clone();
            for v in vars {
                inner.insert(v.id);
            }
            let rhs_bound = if *is_such_that { &inner } else { bound };
            for r in rhs {
                collect_free_locals_rec(r, rhs_bound, seen, out);
            }
            collect_free_locals_rec(body, &inner, seen, out);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_free_locals_rec(scrutinee, bound, seen, out);
            for c in cases {
                let mut inner = bound.clone();
                collect_pat_bound_locals(&c.pattern, &mut inner);
                collect_free_locals_rec(&c.body, &inner, seen, out);
            }
        }
        TypedExprKind::Lambda { params, body, .. } => {
            let mut inner = bound.clone();
            inner.extend(params.iter().map(|p| p.id));
            collect_free_locals_rec(body, &inner, seen, out);
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            ..
        } => {
            let mut inner = bound.clone();
            inner.extend(binders.iter().map(|b| b.id));
            for e in range.as_deref().into_iter().chain([body.as_ref()]) {
                collect_free_locals_rec(e, &inner, seen, out);
            }
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            ..
        } => {
            let mut inner = bound.clone();
            inner.extend(binders.iter().map(|b| b.id));
            let parts = range.as_deref().into_iter().chain(term.as_deref());
            for e in parts.chain(map_val.as_deref()) {
                collect_free_locals_rec(e, &inner, seen, out);
            }
        }
        _ => {}
    }
}

/// Collects free local variables in deterministic encounter order, excluding `bound`.
#[must_use]
pub fn collect_free_locals<S: std::hash::BuildHasher>(
    expr: &TypedExpr,
    bound: &HashSet<LocalId, S>,
) -> Vec<(LocalId, String)> {
    let init_bound: HashSet<LocalId> = bound.iter().copied().collect();
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    collect_free_locals_rec(expr, &init_bound, &mut seen, &mut out);
    out
}

/// Rebuilds `kind` with `rec` applied to each direct subexpression of the forms that can occur in
/// refinement constraints; other forms are cloned unchanged.
#[allow(clippy::too_many_lines)]
fn map_subexprs(kind: &TypedExprKind, rec: &dyn Fn(&TypedExpr) -> TypedExpr) -> TypedExprKind {
    let boxed = |e: &TypedExpr| Box::new(rec(e));
    let all = |es: &[TypedExpr]| es.iter().map(rec).collect::<Vec<_>>();
    match kind {
        TypedExprKind::Unary { op, expr } => TypedExprKind::Unary {
            op: *op,
            expr: boxed(expr),
        },
        TypedExprKind::Binary { op, left, right } => TypedExprKind::Binary {
            op: *op,
            left: boxed(left),
            right: boxed(right),
        },
        TypedExprKind::ChainedRel { first, ops } => TypedExprKind::ChainedRel {
            first: boxed(first),
            ops: ops.iter().map(|(op, r)| (*op, rec(r))).collect(),
        },
        TypedExprKind::Cast { expr, to } => TypedExprKind::Cast {
            expr: boxed(expr),
            to: to.clone(),
        },
        TypedExprKind::IsType { expr, target } => TypedExprKind::IsType {
            expr: boxed(expr),
            target: target.clone(),
        },
        TypedExprKind::FunctionCall {
            at_label,
            func,
            owner_args,
            type_args,
            receiver,
            prefix_k,
            args,
        } => TypedExprKind::FunctionCall {
            at_label: at_label.clone(),
            func: *func,
            owner_args: owner_args.clone(),
            type_args: type_args.clone(),
            receiver: receiver.as_deref().map(boxed),
            prefix_k: prefix_k.as_deref().map(boxed),
            args: args.iter().map(rec).collect(),
        },
        TypedExprKind::Apply { callee, args } => TypedExprKind::Apply {
            callee: boxed(callee),
            args: args.iter().map(rec).collect(),
        },
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => TypedExprKind::If {
            cond: boxed(cond),
            then_branch: boxed(then_branch),
            else_branch: boxed(else_branch),
        },
        TypedExprKind::Cardinality(e) => TypedExprKind::Cardinality(boxed(e)),
        TypedExprKind::RealFloor(e) => TypedExprKind::RealFloor(boxed(e)),
        TypedExprKind::Index { receiver, indices } => TypedExprKind::Index {
            receiver: boxed(receiver),
            indices: indices.iter().map(rec).collect(),
        },
        TypedExprKind::FieldRead {
            receiver,
            owner,
            field,
        } => TypedExprKind::FieldRead {
            receiver: boxed(receiver),
            owner: *owner,
            field: field.clone(),
        },
        TypedExprKind::TupleIndex { receiver, index } => TypedExprKind::TupleIndex {
            receiver: boxed(receiver),
            index: *index,
        },
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => TypedExprKind::DatatypeDiscriminator {
            receiver: boxed(receiver),
            datatype: *datatype,
            ctor_idx: *ctor_idx,
        },
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => TypedExprKind::DatatypeDestructor {
            receiver: boxed(receiver),
            datatype: *datatype,
            field_name: field_name.clone(),
        },
        TypedExprKind::ConstRef(id, name, receiver, owner_args) => TypedExprKind::ConstRef(
            *id,
            name.clone(),
            receiver.as_deref().map(boxed),
            owner_args.clone(),
        ),
        TypedExprKind::Tuple(xs) => TypedExprKind::Tuple(all(xs)),
        TypedExprKind::SeqDisplay(xs) => TypedExprKind::SeqDisplay(all(xs)),
        TypedExprKind::MultiSetDisplay(xs) => TypedExprKind::MultiSetDisplay(all(xs)),
        TypedExprKind::MultiSetFrom(e) => TypedExprKind::MultiSetFrom(boxed(e)),
        TypedExprKind::SetDisplay { is_iset, elems } => TypedExprKind::SetDisplay {
            is_iset: *is_iset,
            elems: all(elems),
        },
        TypedExprKind::SeqComprehension { len, init } => TypedExprKind::SeqComprehension {
            len: boxed(len),
            init: boxed(init),
        },
        TypedExprKind::MapDisplay { is_imap, entries } => TypedExprKind::MapDisplay {
            is_imap: *is_imap,
            entries: entries.iter().map(|(k, v)| (rec(k), rec(v))).collect(),
        },
        TypedExprKind::MapMember { receiver, member } => TypedExprKind::MapMember {
            receiver: boxed(receiver),
            member: *member,
        },
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            type_args,
            args,
        } => TypedExprKind::DatatypeCtor {
            datatype: *datatype,
            ctor_idx: *ctor_idx,
            type_args: type_args.clone(),
            args: all(args),
        },
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => TypedExprKind::DatatypeUpdate {
            receiver: boxed(receiver),
            datatype: *datatype,
            updates: updates.iter().map(|(n, v)| (n.clone(), rec(v))).collect(),
        },
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => TypedExprKind::IndexUpdate {
            receiver: boxed(receiver),
            index: boxed(index),
            value: boxed(value),
        },
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => TypedExprKind::Slice {
            receiver: boxed(receiver),
            start: start.as_deref().map(boxed),
            end: end.as_deref().map(boxed),
        },
        TypedExprKind::ArrayLength { receiver, dim } => TypedExprKind::ArrayLength {
            receiver: boxed(receiver),
            dim: *dim,
        },
        TypedExprKind::Let {
            is_ghost,
            vars,
            is_such_that,
            rhs,
            body,
        } => TypedExprKind::Let {
            is_ghost: *is_ghost,
            vars: vars.clone(),
            is_such_that: *is_such_that,
            rhs: all(rhs),
            body: boxed(body),
        },
        TypedExprKind::Match { scrutinee, cases } => TypedExprKind::Match {
            scrutinee: boxed(scrutinee),
            cases: (cases.iter())
                .map(|c| TypedMatchCaseExpr {
                    pattern: c.pattern.clone(),
                    body: rec(&c.body),
                    span: c.span,
                })
                .collect(),
        },
        TypedExprKind::StmtExpr { stmt, expr } => TypedExprKind::StmtExpr {
            stmt: stmt.clone(),
            expr: boxed(expr),
        },
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            reads_star,
            body,
        } => TypedExprKind::Lambda {
            params: params.clone(),
            requires: requires.clone(),
            reads: reads.clone(),
            reads_star: *reads_star,
            body: boxed(body),
        },
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            triggers,
        } => TypedExprKind::SetComprehension {
            kind: *kind,
            binders: binders.clone(),
            range: range.as_deref().map(boxed),
            term: term.as_deref().map(boxed),
            map_val: map_val.as_deref().map(boxed),
            triggers: triggers.clone(),
        },
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            triggers,
            has_induction,
            induction_disabled,
            no_split,
            allow_matching_loop,
            no_matching_loop_rewrite,
            no_auto_triggers,
        } => TypedExprKind::Quantifier {
            kind: *kind,
            binders: binders.clone(),
            range: range.as_deref().map(boxed),
            body: boxed(body),
            triggers: triggers.clone(),
            has_induction: *has_induction,
            induction_disabled: *induction_disabled,
            no_split: *no_split,
            allow_matching_loop: *allow_matching_loop,
            no_matching_loop_rewrite: *no_matching_loop_rewrite,
            no_auto_triggers: *no_auto_triggers,
        },
        // The other kinds have no subexpressions or cannot occur in a compilable constraint.
        other => other.clone(),
    }
}

fn subst_expr_local(
    expr: &TypedExpr,
    from_id: LocalId,
    to_id: LocalId,
    to_name: &str,
) -> TypedExpr {
    let kind = match &expr.kind {
        TypedExprKind::Local(id, _) if *id == from_id => {
            TypedExprKind::Local(to_id, to_name.to_owned())
        }
        other => map_subexprs(other, &|e| subst_expr_local(e, from_id, to_id, to_name)),
    };
    TypedExpr {
        kind,
        ty: expr.ty.clone(),
        span: expr.span,
    }
}

/// Whether all parts of `expr` have a meaning in compiled code.
pub fn expr_is_compilable(cp: &CompiledProgram<'_>, expr: &TypedExpr) -> bool {
    let is_ghost_member = match &expr.kind {
        TypedExprKind::FunctionCall { func, .. } => {
            (cp.functions.get(func)).is_some_and(|f| !func_is_callable(cp, f))
        }
        TypedExprKind::ConstRef(id, _, _, _) => cp.consts.get(id).is_some_and(|c| c.is_ghost),
        TypedExprKind::Old { .. }
        | TypedExprKind::Fresh { .. }
        | TypedExprKind::Allocated(_)
        | TypedExprKind::Unchanged { .. }
        | TypedExprKind::PrefixEq { .. }
        | TypedExprKind::ArrowRequires { .. }
        | TypedExprKind::ArrowReads { .. } => true,
        _ => false,
    };
    let mut ok = !is_ghost_member;
    for_each_child(expr, &mut |e| ok = ok && expr_is_compilable(cp, e));
    ok
}

#[must_use]
pub fn subst_ty_params<S: std::hash::BuildHasher>(ty: &Ty, map: &HashMap<u32, Ty, S>) -> Ty {
    if map.is_empty() {
        return ty.clone();
    }
    match ty {
        Ty::TypeParam { id, .. } => map.get(id).cloned().unwrap_or_else(|| ty.clone()),
        Ty::Opaque { .. } => ty.clone(),
        _ => ty.map_children(&mut |child| subst_ty_params(child, map)),
    }
}

fn subst_expr_ty_params(expr: &TypedExpr, map: &HashMap<u32, Ty>) -> TypedExpr {
    if map.is_empty() {
        return expr.clone();
    }
    let mut kind = map_subexprs(&expr.kind, &|e| subst_expr_ty_params(e, map));
    match &mut kind {
        TypedExprKind::Cast { to: ty, .. } | TypedExprKind::IsType { target: ty, .. } => {
            *ty = subst_ty_params(ty, map);
        }
        TypedExprKind::FunctionCall { type_args, .. } => {
            for ty in type_args {
                *ty = subst_ty_params(ty, map);
            }
        }
        _ => {}
    }
    TypedExpr {
        kind,
        ty: subst_ty_params(&expr.ty, map),
        span: expr.span,
    }
}

/// The constraints that a run-time test of a newtype or subset type must check for local `bid`.
///
/// # Errors
/// Returns an error if a constraint has a ghost part, because the test cannot be compiled then.
pub fn binder_type_constraints(
    cp: &CompiledProgram<'_>,
    bid: LocalId,
    bname: &str,
    bty: &Ty,
) -> Result<Vec<TypedExpr>, String> {
    let check = |name: &str, c: &TypedExpr| {
        if expr_is_compilable(cp, c) {
            Ok(())
        } else {
            Err(format!(
                "the constraint of type '{name}' is not compilable, so the type cannot be tested at run time"
            ))
        }
    };
    let mut levels: Vec<Vec<TypedExpr>> = Vec::new();
    let mut cur: Option<Ty> = Some(bty.clone());
    let mut depth = 0_usize;
    while let Some(ty) = cur
        && depth < 16
    {
        depth += 1;
        let mut out = Vec::new();
        match &ty {
            Ty::Newtype { id, base, .. } => {
                if let Some(nt) = cp.newtypes.get(id).copied()
                    && let Some((bv, constraint)) = nt.binder.as_ref().zip(nt.constraint.as_ref())
                {
                    let mut conjs = Vec::new();
                    collect_conjuncts(constraint, &mut conjs);
                    for c in conjs {
                        if !matches!(c.kind, TypedExprKind::BoolLit(true)) {
                            check(&nt.name, c)?;
                            out.push(subst_expr_local(c, bv.id, bid, bname));
                        }
                    }
                }
                cur = Some(base.as_ref().clone());
            }
            Ty::Subset { id, args, base, .. } => {
                let mut tp_map = HashMap::new();
                if let Some(sub) = cp.subsets.get(id).copied() {
                    for (tp, arg) in sub.type_params.iter().zip(args.iter()) {
                        tp_map.insert(tp.id, arg.clone());
                    }
                    let mut conjs = Vec::new();
                    collect_conjuncts(&sub.constraint, &mut conjs);
                    for c in conjs {
                        if !matches!(c.kind, TypedExprKind::BoolLit(true)) {
                            check(&sub.name, c)?;
                            let s1 = subst_expr_local(c, sub.binder.id, bid, bname);
                            out.push(subst_expr_ty_params(&s1, &tp_map));
                        }
                    }
                }
                cur = Some(subst_ty_params(base.as_ref(), &tp_map));
            }
            Ty::Nat | Ty::Ordinal => {
                let sp = bayleaf_core::Span::dummy();
                out.push(TypedExpr {
                    kind: TypedExprKind::Binary {
                        op: BinOp::Le,
                        left: Box::new(TypedExpr {
                            kind: TypedExprKind::IntLit("0".to_owned()),
                            ty: Ty::Int,
                            span: sp,
                        }),
                        right: Box::new(TypedExpr {
                            kind: TypedExprKind::Local(bid, bname.to_owned()),
                            ty: ty.clone(),
                            span: sp,
                        }),
                    },
                    ty: Ty::Bool,
                    span: sp,
                });
                cur = None;
            }
            _ => cur = None,
        }
        levels.push(out);
    }
    // A constraint can be well-formed only for values of the base type, so test the base first.
    Ok(levels.into_iter().rev().flatten().collect())
}

/// The type constraints of all `binders`.
///
/// # Errors
/// Returns an error if a constraint is not compilable.
pub fn binders_type_constraints(
    cp: &CompiledProgram<'_>,
    binders: &[(LocalId, String, Ty)],
) -> Result<Vec<TypedExpr>, String> {
    let mut out = Vec::new();
    for (id, name, ty) in binders {
        out.extend(binder_type_constraints(cp, *id, name, ty)?);
    }
    Ok(out)
}

/// Returns the type parameters declared by a class, trait, datatype, newtype, or subset type.
#[must_use]
pub fn owner_type_params<'a>(cp: &'a CompiledProgram<'a>, oid: DefId) -> &'a [TypeParamHir] {
    if let Some(cls) = cp.classes.get(&oid) {
        &cls.type_params
    } else if let Some(tr) = cp.traits.get(&oid) {
        &tr.type_params
    } else if let Some(dt) = cp.datatypes.get(&oid) {
        &dt.type_params
    } else if let Some(nt) = cp.newtypes.get(&oid) {
        &nt.type_params
    } else if let Some(sub) = cp.subsets.get(&oid) {
        &sub.type_params
    } else {
        &[]
    }
}

/// Returns whether a member enclosed in `oid` accepts prepended enclosing auto-init RTD args.
#[must_use]
pub fn enclosing_takes_tp_args(cp: &CompiledProgram<'_>, oid: DefId, is_static: bool) -> bool {
    (is_static || cp.datatypes.contains_key(&oid))
        && owner_type_params(cp, oid).iter().any(|tp| tp.is_auto_init)
}

fn owner_extends<'a>(cp: &'a CompiledProgram<'a>, oid: DefId) -> &'a [Ty] {
    if let Some(cls) = cp.classes.get(&oid) {
        &cls.extends
    } else if let Some(tr) = cp.traits.get(&oid) {
        &tr.extends
    } else if let Some(dt) = cp.datatypes.get(&oid) {
        &dt.extends
    } else if let Some(nt) = cp.newtypes.get(&oid) {
        &nt.extends
    } else {
        &[]
    }
}

/// Collects all transitively extended traits together with their instantiated type arguments.
#[must_use]
pub fn collect_transitive_traits<'a>(
    cp: &'a CompiledProgram<'a>,
    oid: DefId,
    owner_args: &[Ty],
) -> Vec<(&'a TraitHir, Vec<Ty>)> {
    fn visit<'a>(
        cp: &'a CompiledProgram<'a>,
        cur_id: DefId,
        cur_args: &[Ty],
        visited: &mut HashSet<DefId>,
        out: &mut Vec<(&'a TraitHir, Vec<Ty>)>,
    ) {
        let tps = owner_type_params(cp, cur_id);
        let subst: Vec<(u32, Ty)> = tps
            .iter()
            .map(|tp| tp.id)
            .zip(cur_args.iter().cloned())
            .collect();
        for ext in owner_extends(cp, cur_id) {
            if let Ty::Trait { id, args, .. } = cp.unwrap_ty(ext) {
                let Some(tr) = cp.traits.get(id).copied() else {
                    continue;
                };
                let actual: Vec<Ty> = if subst.is_empty() {
                    args.clone()
                } else {
                    args.iter().map(|a| a.substitute_params(&subst)).collect()
                };
                if visited.insert(tr.id) {
                    visit(cp, tr.id, &actual, visited, out);
                    out.push((tr, actual));
                }
            }
        }
    }

    let mut visited = HashSet::new();
    let mut out = Vec::new();
    visit(cp, oid, owner_args, &mut visited, &mut out);
    out
}

/// The compiled instance constants that `owner` inherits from its traits, with the trait and the
/// type arguments of the trait.
#[must_use]
pub fn collect_inherited_consts<'a>(
    cp: &'a CompiledProgram<'a>,
    owner: DefId,
    owner_args: &[Ty],
) -> Vec<(&'a ConstHir, &'a TraitHir, Vec<Ty>)> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for (tr, args) in collect_transitive_traits(cp, owner, owner_args) {
        for c in &cp.program.consts {
            if !c.is_ghost
                && !c.is_static
                && c.enclosing_type == Some(tr.id)
                && seen.insert(c.name.as_str())
            {
                out.push((c, tr, args.clone()));
            }
        }
    }
    out
}

/// Matches each type in `pats` against the corresponding type in `concretes` to populate a type-parameter mapping.
fn extract_ty_param_slice<S: std::hash::BuildHasher>(
    cp: &CompiledProgram<'_>,
    pats: &[Ty],
    concretes: &[Ty],
    out: &mut HashMap<u32, Ty, S>,
) {
    for (a, b) in pats.iter().zip(concretes.iter()) {
        extract_ty_param_map(cp, a, b, out);
    }
}

/// Matches a parameterized `pat` type against `concrete` to populate a type-parameter mapping.
pub fn extract_ty_param_map<S: std::hash::BuildHasher>(
    cp: &CompiledProgram<'_>,
    pat: &Ty,
    concrete: &Ty,
    out: &mut HashMap<u32, Ty, S>,
) {
    let pat = pat.unwrap_ghost();
    let concrete = concrete.unwrap_ghost();
    if let Ty::TypeParam { id, .. } = pat {
        out.entry(*id).or_insert_with(|| concrete.clone());
        return;
    }
    match (pat, concrete) {
        (Ty::Seq(a), Ty::Seq(b))
        | (Ty::Set(a), Ty::Set(b))
        | (Ty::ISet(a), Ty::ISet(b))
        | (Ty::MultiSet(a), Ty::MultiSet(b)) => extract_ty_param_map(cp, a, b, out),
        (Ty::Map(ak, av), Ty::Map(bk, bv)) | (Ty::IMap(ak, av), Ty::IMap(bk, bv)) => {
            extract_ty_param_map(cp, ak, bk, out);
            extract_ty_param_map(cp, av, bv, out);
        }
        (Ty::Tuple(as_), Ty::Tuple(bs)) => extract_ty_param_slice(cp, as_, bs, out),
        (
            Ty::Arrow {
                params: ap,
                ret: ar,
                ..
            },
            Ty::Arrow {
                params: bp,
                ret: br,
                ..
            },
        ) => {
            extract_ty_param_slice(cp, ap, bp, out);
            extract_ty_param_map(cp, ar, br, out);
        }
        _ => extract_ty_param_nominal(cp, pat, concrete, out),
    }
}

fn extract_ty_param_nominal<S: std::hash::BuildHasher>(
    cp: &CompiledProgram<'_>,
    pat: &Ty,
    concrete: &Ty,
    out: &mut HashMap<u32, Ty, S>,
) {
    match (pat, concrete) {
        (
            Ty::Datatype {
                id: aid, args: aa, ..
            },
            Ty::Datatype {
                id: bid, args: ba, ..
            },
        )
        | (
            Ty::Class {
                id: aid, args: aa, ..
            },
            Ty::Class {
                id: bid, args: ba, ..
            },
        )
        | (
            Ty::Trait {
                id: aid, args: aa, ..
            },
            Ty::Trait {
                id: bid, args: ba, ..
            },
        )
        | (
            Ty::Subset {
                id: aid, args: aa, ..
            },
            Ty::Subset {
                id: bid, args: ba, ..
            },
        ) if aid == bid => {
            extract_ty_param_slice(cp, aa, ba, out);
        }
        (
            Ty::Trait {
                id: tid, args: ta, ..
            },
            Ty::Class {
                id: cid, args: ca, ..
            },
        ) => {
            if let Some((_, tr_args)) = collect_transitive_traits(cp, *cid, ca)
                .into_iter()
                .find(|(tr, _)| tr.id == *tid)
            {
                extract_ty_param_slice(cp, ta, &tr_args, out);
            }
        }
        (
            Ty::Array {
                elem: ae, dims: ad, ..
            },
            Ty::Array {
                elem: be, dims: bd, ..
            },
        ) if ad == bd => extract_ty_param_map(cp, ae, be, out),
        (
            Ty::Newtype {
                id: aid, base: ab, ..
            },
            Ty::Newtype {
                id: bid, base: bb, ..
            },
        ) if aid == bid => extract_ty_param_map(cp, ab, bb, out),
        _ => {
            let pu = cp.unwrap_ty(pat);
            let cu = cp.unwrap_ty(concrete);
            if !std::ptr::eq(pu, pat) || !std::ptr::eq(cu, concrete) {
                extract_ty_param_map(cp, pu, cu, out);
            }
        }
    }
}

/// Infers the type arguments for enclosing type `oid` from `receiver` or member signature pairs.
#[must_use]
pub fn infer_enclosing_type_args(
    cp: &CompiledProgram<'_>,
    oid: DefId,
    receiver: Option<&TypedExpr>,
    pat_pairs: &[(&Ty, &Ty)],
) -> Vec<Ty> {
    let tps = owner_type_params(cp, oid);
    if tps.is_empty() {
        return Vec::new();
    }
    if let Some(rec) = receiver {
        match cp.unwrap_ty(&rec.ty) {
            Ty::Datatype { id, args, .. }
            | Ty::Class { id, args, .. }
            | Ty::Trait { id, args, .. }
                if *id == oid =>
            {
                return args.clone();
            }
            Ty::Datatype { id, args, .. }
            | Ty::Class { id, args, .. }
            | Ty::Trait { id, args, .. } => {
                if let Some((_, tr_args)) = collect_transitive_traits(cp, *id, args)
                    .into_iter()
                    .find(|(tr, _)| tr.id == oid)
                {
                    return tr_args;
                }
            }
            _ => {}
        }
    }
    let mut map = HashMap::new();
    for &(pat, conc) in pat_pairs {
        extract_ty_param_map(cp, pat, conc, &mut map);
    }
    tps.iter()
        .map(|tp| {
            map.get(&tp.id).cloned().unwrap_or_else(|| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
        })
        .collect()
}
