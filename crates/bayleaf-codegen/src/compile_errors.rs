//! The errors that Dafny reports when it compiles a program for any target, in Dafny's order.
//!
//! Dafny has three groups of errors. It reports the errors of the shared part and continues. A
//! backend stops at the first feature that it does not support. The Rust backend has a second pass
//! with its own errors, which runs only if the first pass did not stop.

// `{:main}` is a Dafny attribute.
#![allow(clippy::literal_string_with_formatting_args)]

use std::collections::{HashMap, HashSet};

use bayleaf_core::{Diagnostic, FileId, Span};
use bayleaf_resolve::hir::{
    FunctionHir, MethodHir, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind, TypedVarInit,
    TypedWitness, VarDeclHir,
};
use bayleaf_resolve::model::datatypes::{DefaultValue, DefaultValues, has_default};
use bayleaf_resolve::types::{DefId, Ty};
use bayleaf_resolve::validate::visitor::{HirVisitor, walk_expr, walk_stmt};

use crate::common::is_ghost_stmt_in;
use crate::dast::{CompiledProgram, collect_conjuncts, extract_binder_domain};
use crate::forall_order::forall_assignment;
use crate::outline::{Member, MemberKind, ModuleOutline, Outline, Place, TypeKind, TypeOutline};
use crate::target_limits::{feature_error, find_symbol, index_bracket, type_word, unsupported};
use crate::{CodegenOptions, Target};

const ABORTED: &str = "Translation was aborted because errors were found";
const RUST_NEEDS_DETERMINISM: &str = "(0,-1): Error: Unsupported Invalid Operation: The Rust compiler requires `--enforce-determinism`";

/// How the error of a backend takes part in the order of errors.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Pass {
    /// Dafny stops at the first of these errors.
    First,
    /// Dafny's Rust backend reports the first of these errors if the first pass did not stop.
    Second,
    /// As `Second`, but it replaces the errors before it.
    SecondOverride,
}

/// A construct that a backend of Dafny refuses.
#[derive(Debug, Clone)]
pub struct Refusal {
    pub pass: Pass,
    /// Where the construct is. This decides the order, also if the message has another position.
    pub at: Span,
    pub message: String,
}

/// An error of the shared part.
struct Finding {
    order: (Place, u8, u32),
    message: String,
}

/// The parts of the work on one declaration, in Dafny's order.
const EMIT: u8 = 0;
const MISSING_BODY: u8 = 1;
const VISIT: u8 = 2;

/// Selects the generated code, or the errors that Dafny reports in place of it.
///
/// # Errors
/// Returns Dafny's messages, or the message of the generator if it failed for another reason.
pub fn finish(
    cp: &CompiledProgram<'_>,
    opts: &CodegenOptions,
    generated: Result<String, String>,
    mut refusals: Vec<Refusal>,
) -> Result<String, String> {
    let target = opts.target;
    let outline = &*opts.outline.emitted_by(target);
    refusals.extend(outline_refusals(cp, outline, target));
    let order = |r: &Refusal| (outline.place(r.at), EMIT, r.at.start);
    // The sort is stable: errors at one location keep the order of the generator.
    refusals.sort_by_key(order);
    let first = refusals.iter().find(|r| r.pass == Pass::First);

    let mut findings = shared_errors(cp, outline);
    let has_unbound = generated
        .as_ref()
        .is_err_and(|message| message.contains("such-that (`:|`) with unbounded domain"));
    if has_unbound || target == Target::Rs {
        findings.extend(such_that_errors(cp, outline, target == Target::Rs));
    }
    findings.sort_by_key(|f| f.order);
    if let Some(first) = first {
        let end = order(first);
        findings.retain(|f| f.order < end);
    }

    let mut messages = Vec::new();
    if !opts.test_mode {
        // `dafny test` makes its own main method.
        messages.extend(opts.outline.main_errors(cp).iter().map(|d| cp.render(d)));
    }
    if matches!(target, Target::Cs | Target::Java) {
        messages.extend(size_limits(cp));
    }
    messages.extend(findings.into_iter().map(|f| f.message));
    let second = refusals.iter().fold(None, |found, r| match r.pass {
        Pass::First => found,
        Pass::Second => found.or(Some(r)),
        Pass::SecondOverride => Some(r),
    });
    if let Some(refusal) = first.or(second) {
        messages.push(refusal.message.clone());
    } else if target == Target::Rs
        && !opts.enforce_determinism
        && (generated.is_ok() || !messages.is_empty())
    {
        messages.push(RUST_NEEDS_DETERMINISM.to_owned());
    } else if !messages.is_empty() {
        messages.push(ABORTED.to_owned());
    }
    if messages.is_empty() {
        return generated;
    }
    Err(messages.join("\n"))
}

/// The refusals that depend on declarations only.
fn outline_refusals(cp: &CompiledProgram<'_>, outline: &Outline, target: Target) -> Vec<Refusal> {
    let mut found = Vec::new();
    let mut refuse = |pass, at, message| found.push(Refusal { pass, at, message });
    for module in outline.modules.iter().filter(|m| m.is_compiled) {
        if let Some(at) = module.at {
            match (target, module.extern_args.as_slice()) {
                (Target::Rs, args) if args.len() >= 2 => {
                    // The second pass looks at the attribute after the declarations of the module.
                    let last = module.last_location().unwrap_or(at);
                    let message = if args.len() == 2 {
                        "Externs on modules can only have 1 string argument".to_owned()
                    } else {
                        let count = args.len();
                        format!("{{:extern}} supports only 0, 1 or 2 attributes, got {count}")
                    };
                    refuse(Pass::SecondOverride, last, unsupported(cp, None, &message));
                }
                (Target::Go, [Some(name)]) if name.chars().all(|c| c == '_') => {
                    let first = module.first_location().unwrap_or(at);
                    let message = "Cannot have a package name with only underscores:";
                    refuse(
                        Pass::First,
                        first,
                        format!("(0,-1): Error: {message} {name}"),
                    );
                }
                _ => {}
            }
        }
        for (ty, member) in module.compiled_members() {
            let is_static = member.is_static || ty.is_none();
            if member.is_synthesized && is_static && !member.has_body && target != Target::Cs {
                let at = (target != Target::Py).then_some(member.at);
                let name = "Method synthesis";
                refuse(Pass::First, member.at, feature_error(cp, target, at, name));
            }
            if target == Target::Rs
                && member.kind == MemberKind::Field
                && ty.is_some_and(|t| t.kind == TypeKind::Trait)
                && !member.is_ghost_field
            {
                let message = unsupported(cp, Some(member.at), "<i>Create Getter Setter</i>");
                refuse(Pass::First, member.at, message);
            }
        }
        for ty in module.types.iter().filter(|t| t.is_compiled) {
            if ty.kind == TypeKind::Iterator && matches!(target, Target::Rs | Target::Java) {
                refuse(
                    Pass::First,
                    ty.at,
                    feature_error(cp, target, Some(ty.at), "Iterators"),
                );
            }
            // Dafny skips abstract types and type synonyms.
            if let Some(at) = ty.contravariant
                && target == Target::Rs
                && !matches!(ty.kind, TypeKind::Abstract | TypeKind::Synonym)
            {
                let message = unsupported(cp, Some(at), "Contravariance");
                refuse(Pass::First, ty.at, message);
            }
        }
    }
    found
}

/// C# and Java have types for tuples, functions and arrays up to a size only.
fn size_limits(cp: &CompiledProgram<'_>) -> Vec<String> {
    const MAX_TUPLE: usize = 20;
    const MAX_ARITY: usize = 16;
    let mut sizes = Sizes::default();
    sizes.program(cp);
    let mut errors = Vec::new();
    let error = |at, what: &str| feature_error(cp, Target::Cs, at, what);
    if let Some((_, at)) = sizes.widest_tuple.filter(|(size, _)| *size > MAX_TUPLE) {
        errors.push(error(Some(at), "Tuples with more than 20 arguments"));
    }
    // Each array type also has a function type for its initializer.
    if sizes.arity.max(sizes.dims) > MAX_ARITY {
        errors.push(error(None, "Arrow types with more than 16 arguments"));
    }
    if sizes.dims > MAX_ARITY {
        errors.push(error(None, "Arrays with more than 16 dimensions"));
    }
    errors
}

#[derive(Default)]
struct Sizes {
    widest_tuple: Option<(usize, Span)>,
    arity: usize,
    dims: usize,
}

/// The location of a tuple type in a declaration, from the offset `start`.
fn tuple_type(cp: &CompiledProgram<'_>, start: u32, declaration: Span) -> Span {
    let file = cp.sources.and_then(|s| s.map.get(declaration.file));
    let at = file.and_then(|f| {
        let colon = find_symbol(&f.text, start, ":")?;
        find_symbol(&f.text, colon, "(")
    });
    at.map_or(declaration, |at| Span::new(declaration.file, at, at + 1))
}

impl Sizes {
    fn program(&mut self, cp: &CompiledProgram<'_>) {
        for f in &cp.program.functions {
            for p in &f.params {
                self.ty(&p.ty, Some(tuple_type(cp, p.span.start, p.span)));
            }
            let end = f.params.last().map_or(f.span.start, |p| p.span.end);
            self.ty(&f.return_ty, Some(tuple_type(cp, end, f.span)));
            f.body.iter().for_each(|e| self.visit_expr(e));
            f.by_method
                .iter()
                .flatten()
                .for_each(|s| self.visit_stmt(s));
        }
        for m in &cp.program.methods {
            for p in m.params.iter().chain(&m.returns) {
                self.ty(&p.ty, Some(tuple_type(cp, p.span.start, p.span)));
            }
            m.body.iter().flatten().for_each(|s| self.visit_stmt(s));
        }
        for c in &cp.program.consts {
            self.ty(&c.ty, Some(tuple_type(cp, c.span.start, c.span)));
            c.init.iter().for_each(|e| self.visit_expr(e));
        }
        for dt in &cp.program.datatypes {
            for field in dt.ctors.iter().flat_map(|c| &c.params) {
                self.ty(&field.ty, Some(tuple_type(cp, dt.span.start, dt.span)));
            }
        }
        let classes = cp.program.classes.iter().flat_map(|c| &c.fields);
        for field in classes.chain(cp.program.traits.iter().flat_map(|t| &t.fields)) {
            self.ty(
                &field.ty,
                Some(tuple_type(cp, field.span.start, field.span)),
            );
        }
    }

    fn ty(&mut self, ty: &Ty, at: Option<Span>) {
        match ty {
            Ty::Tuple(items) => {
                let size = items.iter().filter(|t| !matches!(t, Ty::Ghost(_))).count();
                if let Some(at) = at
                    && self.widest_tuple.is_none_or(|(widest, _)| size > widest)
                {
                    self.widest_tuple = Some((size, at));
                }
                for item in items {
                    self.ty(item, at);
                }
            }
            Ty::Arrow { params, ret, .. } => {
                self.arity = self.arity.max(params.len());
                for param in params {
                    self.ty(param, at);
                }
                self.ty(ret, at);
            }
            Ty::Array { dims, elem, .. } => {
                self.dims = self.dims.max(*dims);
                self.ty(elem, at);
            }
            Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Ghost(t) => {
                self.ty(t, at);
            }
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.ty(k, at);
                self.ty(v, at);
            }
            Ty::Datatype { args, .. }
            | Ty::Subset { args, .. }
            | Ty::Class { args, .. }
            | Ty::Trait { args, .. } => args.iter().for_each(|t| self.ty(t, at)),
            _ => {}
        }
    }
}

impl HirVisitor for Sizes {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        // A tuple type in the type of another expression is also in a declaration or an operand.
        let is_tuple = matches!(expr.kind, TypedExprKind::Tuple(_));
        let at = keyword(expr.span, "(");
        self.ty(&expr.ty, is_tuple.then_some(at));
        walk_expr(self, expr);
    }

    fn visit_var_decl(&mut self, var: &VarDeclHir) {
        self.ty(&var.ty, None);
    }
}

/// The errors that Dafny reports for each target, except those of `:|`.
fn shared_errors(cp: &CompiledProgram<'_>, outline: &Outline) -> Vec<Finding> {
    let bodies = Bodies::new(cp);
    let mut found = Vec::new();
    for (m, module) in outline.modules.iter().enumerate() {
        if !module.is_compiled {
            continue;
        }
        // An inherited declaration has no location in this module.
        let related = |is_inherited: bool| module.at.filter(|_| is_inherited);
        let mut add = |order, at, message: &str, inherited| {
            let mut error = Diagnostic::error(at, message);
            if let Some(module) = related(inherited) {
                error = error.with_related(module, "refining module");
            }
            let message = cp.render(&error);
            found.push(Finding { order, message });
        };
        for (i, member) in module.members.iter().enumerate() {
            member_errors(
                cp,
                &bodies,
                module,
                (None, member),
                Place(m, 0, i + 1),
                &mut add,
            );
        }
        for (t, ty) in module.types.iter().enumerate() {
            if !ty.is_compiled {
                continue;
            }
            let place = Place(m, t + 1, 0);
            let name = module.full_name(Some(ty), None);
            if ty.kind == TypeKind::Abstract {
                if !ty.is_extern {
                    let text = "cannot be compiled; perhaps make it a type synonym or use :extern.";
                    let message = format!("Abstract type ('{name}') {text}");
                    add((place, MISSING_BODY, 0), ty.at, &message, ty.is_inherited);
                }
                continue;
            }
            if ty.kind == TypeKind::Iterator && !ty.has_body {
                let message = format!("iterator {name} has no body");
                add((place, MISSING_BODY, 0), ty.at, &message, ty.is_inherited);
            }
            for (i, member) in ty.members.iter().enumerate() {
                let place = Place(m, t + 1, i + 1);
                member_errors(cp, &bodies, module, (Some(ty), member), place, &mut add);
            }
        }
    }
    found
}

/// Adds an error with its order, location and text, and whether the declaration is inherited.
type AddError<'a> = dyn FnMut((Place, u8, u32), Span, &str, bool) + 'a;

fn member_errors(
    cp: &CompiledProgram<'_>,
    bodies: &Bodies<'_>,
    module: &ModuleOutline,
    (ty, member): (Option<&TypeOutline>, &Member),
    place: Place,
    add: &mut AddError<'_>,
) {
    let key = (member.at.file, member.start);
    let is_ghost = match member.kind {
        MemberKind::Function => bodies.functions.get(&key).is_none_or(|f| f.is_ghost),
        MemberKind::Method => bodies.methods.get(&key).is_none_or(|m| m.is_ghost),
        MemberKind::Field | MemberKind::Const => true,
    };
    let is_virtual = ty.is_some_and(|t| t.kind == TypeKind::Trait) && !member.is_static;
    let what = match member.kind {
        MemberKind::Method => "Method",
        _ => "Function",
    };
    let name = module.full_name(ty, Some(member));
    let message = if member.kind == MemberKind::Method && member.is_synthesized {
        let is_static = member.is_static || ty.is_none();
        let has_result = bodies
            .methods
            .get(&key)
            .is_some_and(|m| !m.returns.is_empty());
        (!is_static || member.has_body || !has_result).then(|| {
            format!("{what} {name} is annotated with :synthesize but is not static, has a body, or does not return anything")
        })
    } else if is_ghost {
        (member.kind == MemberKind::Function && member.is_test)
            .then(|| format!("{what} {name} must be compiled to use the {{:test}} attribute"))
    } else {
        // `function F ...` in a refining module has the body of the refined module.
        let has_body = member.has_body
            || match member.kind {
                MemberKind::Method => bodies.methods.get(&key).is_some_and(|m| m.body.is_some()),
                _ => (bodies.functions.get(&key))
                    .is_some_and(|f| f.body.is_some() || f.by_method.is_some()),
            };
        (!is_virtual && !has_body && !member.is_extern)
            .then(|| format!("{what} {name} has no body so it cannot be compiled"))
    };
    if let Some(message) = message {
        add(
            (place, MISSING_BODY, 0),
            member.at,
            &message,
            member.is_inherited,
        );
    }

    let mut visitor = BodyErrors {
        cp,
        in_compiled_code: !is_ghost,
        arrays: Vec::new(),
        loops: Vec::new(),
        such_that: None,
        is_rust: false,
    };
    if let Some(f) = bodies.functions.get(&key) {
        f.body.iter().for_each(|e| visitor.visit_expr(e));
        f.by_method
            .iter()
            .flatten()
            .for_each(|s| visitor.visit_stmt(s));
    }
    if let Some(m) = bodies.methods.get(&key) {
        m.body.iter().flatten().for_each(|s| visitor.visit_stmt(s));
    }
    for (stage, errors) in [(EMIT, visitor.arrays), (VISIT, visitor.loops)] {
        for (at, message) in errors {
            add((place, stage, at.start), at, message, member.is_inherited);
        }
    }
}

/// The resolved functions and methods by the start of their declarations.
struct Bodies<'a> {
    functions: HashMap<(FileId, u32), &'a FunctionHir>,
    methods: HashMap<(FileId, u32), &'a MethodHir>,
}

impl<'a> Bodies<'a> {
    fn new(cp: &CompiledProgram<'a>) -> Self {
        let functions = cp.program.functions.iter();
        let methods = cp.program.methods.iter();
        Self {
            functions: functions
                .map(|f| ((f.span.file, f.span.start), f))
                .collect(),
            methods: methods.map(|m| ((m.span.file, m.span.start), m)).collect(),
        }
    }
}

const NO_LOOP_BODY: &str = "a loop without a body cannot be compiled";

/// The keyword at the start of a statement or an expression.
#[must_use]
pub fn keyword(span: Span, word: &str) -> Span {
    let len = u32::try_from(word.len()).unwrap_or(1);
    Span::new(span.file, span.start, span.start.saturating_add(len))
}

/// The location of `:|` in a statement.
fn such_that_operator(cp: &CompiledProgram<'_>, stmt: &TypedStmt) -> Span {
    let text = cp.sources.and_then(|s| s.map.get(stmt.span.file));
    text.and_then(|f| find_symbol(&f.text, stmt.span.start, ":|"))
        .map_or(stmt.span, |start| {
            Span::new(stmt.span.file, start, start.saturating_add(2))
        })
}

/// Finds the statements that Dafny cannot compile.
struct BodyErrors<'a, 'b> {
    cp: &'b CompiledProgram<'a>,
    in_compiled_code: bool,
    /// Assignments to large arrays.
    arrays: Vec<(Span, &'static str)>,
    /// Loops without a body. Dafny also reports those in ghost code.
    loops: Vec<(Span, &'static str)>,
    /// The searches with a variable that has no bound, if they are of interest.
    such_that: Option<Vec<(Span, String)>>,
    /// Dafny's Rust backend makes a search from a `match` without cases.
    is_rust: bool,
}

impl HirVisitor for BodyErrors<'_, '_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        if let TypedExprKind::Let {
            is_ghost: false,
            is_such_that: true,
            vars,
            rhs,
            ..
        } = &expr.kind
            && self.in_compiled_code
            && let [predicate] = rhs.as_slice()
        {
            let what = "this let-such-that expression";
            self.search(|_| keyword(expr.span, "var"), what, vars, predicate);
        }
        if let TypedExprKind::Match { scrutinee, cases } = &expr.kind
            && cases.is_empty()
            && self.is_rust
            && self.in_compiled_code
            && !matches!(
                self.cp.unwrap_ty(&scrutinee.ty),
                Ty::Datatype { .. } | Ty::Tuple(_)
            )
            && let Some(found) = &mut self.such_that
        {
            let message = no_bound("this let-such-that expression", "x");
            found.push((keyword(expr.span, "match"), message));
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        let was_compiled = self.in_compiled_code;
        self.in_compiled_code &= !is_ghost_stmt_in(self.cp, stmt);
        match &stmt.kind {
            TypedStmtKind::Forall { body: None, .. } => {
                let message = "a forall statement without a body cannot be compiled";
                self.loops.push((stmt.span, message));
            }
            TypedStmtKind::While { body: None, .. } => {
                self.loops.push((keyword(stmt.span, "while"), NO_LOOP_BODY));
            }
            TypedStmtKind::For { body: None, .. } => self.loops.push((stmt.span, NO_LOOP_BODY)),
            TypedStmtKind::Forall {
                binders,
                range,
                body: Some(body),
                ..
            } if self.in_compiled_code => {
                if let Some(assignment) = forall_assignment(binders, range.as_ref(), body)
                    && let Some((array, at)) = assignment.array_with_dims_over(6)
                    && !assignment.is_sequential(self.cp)
                {
                    let message = "compiler currently does not support assignments to more-than-6-dimensional arrays in forall statements";
                    self.arrays
                        .push((index_bracket(self.cp, array, at), message));
                }
            }
            TypedStmtKind::VarDecl {
                vars,
                init: Some(TypedVarInit::SuchThat { predicate, .. }),
            } if self.in_compiled_code => {
                let what = "this assign-such-that statement";
                let at = |cp: &CompiledProgram<'_>| {
                    let operator = such_that_operator(cp, stmt);
                    Span::new(operator.file, operator.start, stmt.span.end)
                };
                self.search(at, what, vars, predicate);
            }
            TypedStmtKind::AssignSuchThat { lhs, predicate } if self.in_compiled_code => {
                let vars: Vec<VarDeclHir> = lhs.iter().filter_map(local_target).collect();
                let what = "this assign-such-that statement";
                self.search(|cp| such_that_operator(cp, stmt), what, &vars, predicate);
            }
            _ => {}
        }
        walk_stmt(self, stmt);
        self.in_compiled_code = was_compiled;
    }
}

fn local_target(lhs: &bayleaf_resolve::hir::TypedAssignLhs) -> Option<VarDeclHir> {
    match lhs {
        bayleaf_resolve::hir::TypedAssignLhs::Local(id, name, ty, span) => Some(VarDeclHir {
            id: *id,
            name: name.clone(),
            ty: ty.clone(),
            is_ghost: false,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: None,
            span: *span,
        }),
        _ => None,
    }
}

impl BodyErrors<'_, '_> {
    fn search(
        &mut self,
        at: impl Fn(&CompiledProgram<'_>) -> Span,
        what: &str,
        vars: &[VarDeclHir],
        predicate: &TypedExpr,
    ) {
        let Some(found) = &mut self.such_that else {
            return;
        };
        let mut conjuncts = Vec::new();
        collect_conjuncts(predicate, &mut conjuncts);
        for (i, var) in vars.iter().enumerate() {
            let unbound: HashSet<_> = vars.iter().skip(i).map(|v| v.id).collect();
            let domain =
                extract_binder_domain(&conjuncts, var.id, &var.ty, &unbound, self.cp, true);
            if domain.is_none() {
                found.push((at(self.cp), no_bound(what, &var.name)));
            }
        }
    }
}

fn no_bound(what: &str, variable: &str) -> String {
    format!(
        "{what} is too advanced for the current compiler; Dafny's heuristics cannot find any bound for variable '{variable}'"
    )
}

/// The searches with a variable that has no bound.
fn such_that_errors(cp: &CompiledProgram<'_>, outline: &Outline, is_rust: bool) -> Vec<Finding> {
    let mut visitor = BodyErrors {
        cp,
        in_compiled_code: true,
        arrays: Vec::new(),
        loops: Vec::new(),
        such_that: Some(Vec::new()),
        is_rust,
    };
    for f in cp.program.functions.iter().filter(|f| !f.is_ghost) {
        f.body.iter().for_each(|e| visitor.visit_expr(e));
        f.by_method
            .iter()
            .flatten()
            .for_each(|s| visitor.visit_stmt(s));
    }
    for m in cp.program.methods.iter().filter(|m| !m.is_ghost) {
        m.body.iter().flatten().for_each(|s| visitor.visit_stmt(s));
    }
    for c in cp.program.consts.iter().filter(|c| !c.is_ghost) {
        c.init.iter().for_each(|e| visitor.visit_expr(e));
    }
    (visitor.such_that.unwrap_or_default().into_iter())
        .map(|(at, message)| Finding {
            order: (outline.place(at), EMIT, at.start),
            message: cp.render(&Diagnostic::error(at, message)),
        })
        .collect()
}

/// The method that Dafny runs.
#[derive(Default)]
struct MainChoice<'o> {
    method: Option<(Option<&'o TypeOutline>, &'o Member)>,
    /// The other methods that could be the main method.
    others: Vec<&'o Member>,
    /// The method has the attribute `{:main}`.
    is_marked: bool,
}

impl Outline {
    fn main_choice(&self) -> MainChoice<'_> {
        let choose = |select: fn(&Member) -> bool, is_marked| {
            let mut methods = self.methods(select).map(|(_, ty, m)| (ty, m));
            methods.next().map(|method| MainChoice {
                method: Some(method),
                others: methods.map(|(_, m)| m).collect(),
                is_marked,
            })
        };
        choose(|m| m.is_main, true)
            .or_else(|| choose(|m| m.name == "Main" && !m.is_constructor, false))
            .unwrap_or_default()
    }

    /// The start of the method that Dafny runs.
    #[must_use]
    pub fn main_method(&self) -> Option<(FileId, u32)> {
        let choice = self.main_choice();
        choice.method.map(|(_, m)| (m.at.file, m.start))
    }

    /// The errors for a main method that Dafny does not permit.
    pub fn main_errors(&self, cp: &CompiledProgram<'_>) -> Vec<Diagnostic> {
        let mut errors = Vec::new();
        let choice = self.main_choice();
        let Some((ty, main)) = choice.method else {
            return errors;
        };
        let module_of = |member: &Member| {
            let is_same = |m: &Member| std::ptr::eq(m, member);
            self.methods(is_same)
                .next()
                .and_then(|(module, _, _)| module.at)
        };
        for other in &choice.others {
            let more = if choice.is_marked {
                "More than one method is marked {:main}".to_owned()
            } else {
                "More than one method is declared as 'Main'".to_owned()
            };
            let first = cp.location(main.at);
            let message = format!("{more}. First declaration appeared at {first}.");
            let mut error = Diagnostic::error(other.at, message);
            if let Some(module) = module_of(other).filter(|_| other.is_inherited) {
                error = error.with_related(module, "refining module");
            }
            errors.push(error);
        }
        if !choice.others.is_empty() {
            return errors;
        }
        let method = (cp.program.methods.iter())
            .find(|m| (m.span.file, m.span.start) == (main.at.file, main.start));
        if let Some(reason) = method.and_then(|m| not_permitted(cp, ty, m, choice.is_marked)) {
            let subject = if choice.is_marked {
                "This method marked {:main}"
            } else {
                "This method 'Main'"
            };
            let message = format!("{subject} is not permitted as a main method ({reason}).");
            errors.push(Diagnostic::error(main.at, message));
        }
        errors
    }
}

/// The reason why a method cannot be the main method.
fn not_permitted(
    cp: &CompiledProgram<'_>,
    ty: Option<&TypeOutline>,
    m: &MethodHir,
    is_marked: bool,
) -> Option<String> {
    const NO_VALUE: &str =
        "the method is not static and the enclosing type does not support auto-initialization";
    let reason = |text: &str| Some(text.to_owned());
    if m.is_ghost {
        return reason("the method is ghost");
    }
    if !m.type_params.is_empty() {
        return reason("the method has type parameters");
    }
    if let Some(ty) = ty {
        if ty.kind == TypeKind::Abstract {
            return reason("the enclosing type is an abstract type");
        }
        if !m.is_static {
            match ty.kind {
                TypeKind::Trait => return reason(NO_VALUE),
                TypeKind::Class | TypeKind::Iterator => {
                    if ty.members.iter().any(|m| m.is_constructor) {
                        let text =
                            "the method is not static and the enclosing class has constructors";
                        return reason(text);
                    }
                }
                _ => {
                    let owner = m.this_param.as_ref().map(|this| &this.ty);
                    if owner.is_some_and(|t| !has_default(cp, t, DefaultValue::Compiled)) {
                        return reason(NO_VALUE);
                    }
                }
            }
        }
    }
    let mut params = m.params.iter().filter(|p| !p.is_ghost);
    if let Some(param) = params.next() {
        if params.next().is_some() {
            return reason("the method has two or more non-ghost parameters");
        }
        let is_strings = match cp.unwrap_ty(&param.ty) {
            Ty::Seq(item) => match cp.unwrap_ty(item) {
                Ty::Seq(c) => matches!(cp.unwrap_ty(c), Ty::Char),
                _ => false,
            },
            _ => false,
        };
        if !is_strings {
            let ty = &param.ty;
            let text = "the method's non-ghost argument type should be an seq<string>, got";
            return Some(format!("{text} {ty}"));
        }
    }
    if m.returns.iter().any(|r| !r.is_ghost) {
        return reason("the method has non-ghost out parameters");
    }
    if is_marked {
        return None;
    }
    if !m.requires.is_empty() {
        return reason("the method has requires clauses");
    }
    if !m.modifies.is_empty() {
        return reason("the method has modifies clauses");
    }
    None
}

impl DefaultValues for CompiledProgram<'_> {
    fn rules(&self) -> &bayleaf_resolve::model::datatypes::DatatypeRules {
        &self.datatype_rules
    }

    fn datatype(&self, id: DefId) -> Option<&bayleaf_resolve::hir::DatatypeHir> {
        self.datatypes.get(&id).copied()
    }

    /// Dafny takes `bool` for each type parameter.
    fn declared(&self, ty: &Ty) -> DefaultValue {
        let witness = match ty {
            Ty::TypeParam { .. } => return DefaultValue::Compiled,
            Ty::Newtype { id, .. } => self.newtypes.get(id).map(|nt| &nt.witness),
            Ty::Subset { id, .. } => self.subsets.get(id).map(|s| &s.witness),
            _ => return DefaultValue::None,
        };
        match witness {
            Some(TypedWitness::Star) => DefaultValue::None,
            _ => DefaultValue::Compiled,
        }
    }
}

impl ModuleOutline {
    /// The members of the types that Dafny compiles and the members outside types.
    fn compiled_members(&self) -> impl Iterator<Item = (Option<&TypeOutline>, &Member)> {
        let types = (self.types.iter()).filter(|t| t.is_compiled && t.kind != TypeKind::Abstract);
        let in_types = types.flat_map(|t| t.members.iter().map(move |m| (Some(t), m)));
        self.members.iter().map(|m| (None, m)).chain(in_types)
    }

    fn first_location(&self) -> Option<Span> {
        let member = self.members.iter().find(|m| !m.is_inherited);
        member
            .map(|m| m.at)
            .or_else(|| self.types.first().map(|t| t.at))
    }

    fn last_location(&self) -> Option<Span> {
        let Some(ty) = self.types.iter().rfind(|t| !t.is_inherited) else {
            return (self.members.iter().rfind(|m| !m.is_inherited)).map(|m| m.at);
        };
        let member = ty.members.iter().rfind(|m| !m.is_inherited);
        Some(member.map_or(ty.at, |m| m.at))
    }
}

/// The error for the type `name`. `from` is the variable or the declaration with the type.
#[must_use]
pub fn type_name_error(cp: &CompiledProgram<'_>, from: Span, name: &str, class: &str) -> String {
    let file = cp.sources.and_then(|s| s.map.get(from.file));
    let (at, class) = match file.map(|f| type_word(&f.text, from.start, name)) {
        // The declaration names the type by a synonym.
        Some(Some((start, end, false))) => (Some((start, end)), "UserDefinedType"),
        Some(Some((start, end, true))) => (Some((start, end)), class),
        _ => (None, class),
    };
    let what = format!("<i>Type name for {name} (Microsoft.Dafny.{class})</i>");
    unsupported(
        cp,
        at.map(|(start, end)| Span::new(from.file, start, end)),
        &what,
    )
}
