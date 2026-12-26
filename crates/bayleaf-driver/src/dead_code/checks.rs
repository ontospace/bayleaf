//! The checks that Dafny's `FirstPass` does before it looks for dead code.

use std::collections::{HashMap, HashSet};

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_resolve::hir::{
    ResolvedProgram, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind, TypedWitness,
};
use bayleaf_resolve::types::{DefId, Ty};
use bayleaf_resolve::validate::{HirVisitor, walk_expr, walk_stmt};
use bayleaf_syntax::{
    Attribute, Expr, Ident, LoadedUnit, MethodKind, Param, TopDecl, TypeExpr, TypeSynonymRhs,
};

use super::DEFAULT_TIME_LIMIT;
use super::rewrite::{ENTRY, INLINE, Tokens, has_attr};

pub(super) struct Finding {
    pub(super) is_error: bool,
    /// `None` if the finding is about the whole program.
    pub(super) at: Option<Span>,
    pub(super) message: String,
}

/// The kind of the type that declares a member.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    Module,
    Class,
    Trait,
    Other,
}

struct Member<'a> {
    attrs: &'a [Attribute],
    params: &'a [Param],
    name: Option<&'a Ident>,
    /// The position of the name, or of the keyword `constructor` if there is no name.
    at: Span,
    span: Span,
    owner: Owner,
    is_function: bool,
    is_constructor: bool,
}

/// What the checks need to know about the declarations of the source files.
#[derive(Default)]
struct Declarations<'a> {
    members: Vec<Member<'a>>,
    types: HashMap<Span, &'a TopDecl>,
    synonyms: HashMap<&'a str, &'a TypeExpr>,
}

impl<'a> Declarations<'a> {
    fn collect(&mut self, decls: &'a [TopDecl], owner: Owner, tokens: &Tokens) {
        // Dafny visits the members of a module before its types.
        for decl in decls {
            let member = match decl {
                TopDecl::Method(m) => Member {
                    attrs: &m.attrs,
                    params: &m.params,
                    name: m.name.as_ref(),
                    at: m
                        .name
                        .as_ref()
                        .map_or_else(|| tokens.first(m.span), |n| n.span),
                    span: m.span,
                    owner,
                    is_function: false,
                    is_constructor: m.kind == MethodKind::Constructor,
                },
                TopDecl::Function(f) => Member {
                    attrs: &f.attrs,
                    params: &f.params,
                    name: Some(&f.name),
                    at: f.name.span,
                    span: f.span,
                    owner,
                    is_function: true,
                    is_constructor: false,
                },
                _ => continue,
            };
            self.members.push(member);
        }
        for decl in decls {
            let (span, members, owner) = match decl {
                TopDecl::Module(m) => {
                    self.collect(&m.decls, Owner::Module, tokens);
                    continue;
                }
                TopDecl::Class(d) => (d.span, &d.members, Owner::Class),
                TopDecl::Trait(d) => (d.span, &d.members, Owner::Trait),
                TopDecl::Datatype(d) => (d.span, &d.members, Owner::Other),
                TopDecl::Newtype(d) => (d.span, &d.members, Owner::Other),
                TopDecl::TypeDecl(d) => {
                    if let Some(TypeSynonymRhs::Synonym(rhs)) = &d.rhs {
                        self.synonyms.insert(&d.name.name, rhs);
                    }
                    (d.span, &d.members, Owner::Other)
                }
                _ => continue,
            };
            self.types.insert(span, decl);
            self.collect(members, owner, tokens);
        }
    }
}

pub(super) fn check(
    units: &[LoadedUnit],
    program: &ResolvedProgram,
    opts: &DafnyOptions,
    tokens: &Tokens,
) -> Vec<Finding> {
    let mut declarations = Declarations::default();
    let mut checker = Checker {
        program,
        tokens,
        findings: Vec::new(),
        considered: HashSet::new(),
        types: HashMap::new(),
        synonyms: HashMap::new(),
    };
    let mut is_wrapped = true;
    for unit in units {
        let decls = &unit.program.decls;
        is_wrapped &= !decls.iter().any(|d| {
            matches!(
                d,
                TopDecl::Class(_)
                    | TopDecl::Trait(_)
                    | TopDecl::Method(_)
                    | TopDecl::Function(_)
                    | TopDecl::Const(_)
            )
        });
        declarations.collect(decls, Owner::Module, tokens);
    }
    if !is_wrapped {
        checker.report(
            true,
            None,
            "Program is not wrapped in a module. Put your code inside \"module M {}\" or equivalent"
                .to_owned(),
        );
    }
    let members = &declarations.members;
    if !members.iter().any(|m| has_attr(m.attrs, ENTRY)) {
        checker.report(
            true,
            None,
            format!("Cannot find a method or function annotated with {{:{ENTRY}}}"),
        );
    }
    checker.types = declarations.types;
    checker.synonyms = declarations.synonyms;
    checker.unreachable_inlines(members);
    checker.inline_attributes(members);
    checker.input_types(members);
    checker.time_limits(members, opts);
    checker.findings
}

struct Checker<'a> {
    program: &'a ResolvedProgram,
    tokens: &'a Tokens,
    findings: Vec<Finding>,
    /// The type expressions that are already checked.
    considered: HashSet<Span>,
    types: HashMap<Span, &'a TopDecl>,
    synonyms: HashMap<&'a str, &'a TypeExpr>,
}

impl<'a> Checker<'a> {
    fn report(&mut self, is_error: bool, at: Option<Span>, message: String) {
        self.findings.push(Finding {
            is_error,
            at,
            message,
        });
    }

    fn unreachable_inlines(&mut self, members: &[Member<'_>]) {
        let mut id_of: HashMap<Span, DefId> = HashMap::new();
        let mut calls: HashMap<DefId, HashSet<DefId>> = HashMap::new();
        for m in &self.program.methods {
            let mut called = Calls::default();
            m.body.iter().flatten().for_each(|s| called.visit_stmt(s));
            id_of.insert(m.span, m.id);
            calls.insert(m.id, called.0);
        }
        for f in &self.program.functions {
            let mut called = Calls::default();
            if let Some(stmts) = &f.by_method {
                for stmt in stmts {
                    called.visit_stmt(stmt);
                }
            } else if let Some(body) = &f.body {
                called.visit_expr(body);
            }
            id_of.insert(f.span, f.id);
            calls.insert(f.id, called.0);
        }
        let ids = |attr: &str| -> HashSet<DefId> {
            let marked = members.iter().filter(|m| has_attr(m.attrs, attr));
            marked.filter_map(|m| id_of.get(&m.span).copied()).collect()
        };
        let inline = ids(INLINE);
        let mut reachable = ids(ENTRY);
        let mut to_visit: Vec<DefId> = reachable.iter().copied().collect();
        while let Some(next) = to_visit.pop() {
            for callee in calls.get(&next).into_iter().flatten() {
                if inline.contains(callee) && reachable.insert(*callee) {
                    to_visit.push(*callee);
                }
            }
        }
        for m in members.iter().filter(|m| has_attr(m.attrs, INLINE)) {
            if id_of.get(&m.span).is_none_or(|id| reachable.contains(id)) {
                continue;
            }
            let message = if m.is_constructor {
                format!(
                    "Found a {{:{INLINE}}}-annotated declaration that is neither a method nor a function"
                )
            } else {
                format!(
                    "{} {} will not be inlined because it is not reachable from any of the {{:{ENTRY}}}-annotated methods or functions",
                    if m.is_function { "Function" } else { "Method" },
                    m.name.map_or("", |n| &n.name)
                )
            };
            self.report(false, Some(m.at), message);
        }
    }

    fn inline_attributes(&mut self, members: &[Member<'_>]) {
        for m in members {
            let Some(attr) = m.attrs.iter().find(|a| a.name == INLINE) else {
                continue;
            };
            if inline_limit(attr).is_some() {
                continue;
            }
            let methods = self.program.methods.iter().map(|x| (x.span, &x.full_name));
            let functions = self
                .program
                .functions
                .iter()
                .map(|x| (x.span, &x.full_name));
            let name = methods.chain(functions).find(|(span, _)| *span == m.span);
            let message = format!(
                "{{:{INLINE}}} attribute on the {} method/function can only take one argument, which must be a positive integer specifying the recursion unrolling limit (absence of such an argument or 1 means no unrolling)",
                name.map_or("", |(_, name)| name)
            );
            self.report(true, Some(m.at), message);
            return;
        }
    }

    fn input_types(&mut self, members: &[Member<'a>]) {
        for m in members.iter().filter(|m| has_attr(m.attrs, ENTRY)) {
            let support = match m.owner {
                Owner::Trait => "does not support trait, array, or iterator types",
                Owner::Class => "does not fully support class types",
                Owner::Module | Owner::Other => "",
            };
            if !support.is_empty() {
                self.report(
                    false,
                    Some(m.at),
                    format!(
                        "Test Generation {support} as receivers of {{:{ENTRY}}}-annotated methods.\nConsider writing a wrapper method that creates a receiver and passes on the arguments to it"
                    ),
                );
            }
            if m.is_constructor {
                continue;
            }
            let program = self.program;
            let methods = program.methods.iter().map(|x| (x.span, &x.params));
            let functions = program.functions.iter().map(|x| (x.span, &x.params));
            let params = methods.chain(functions).find(|(span, _)| *span == m.span);
            let entry = m.name.map_or("", |n| &n.name);
            let resolved = params.into_iter().flat_map(|(_, p)| p);
            for (param, var) in m.params.iter().zip(resolved) {
                if let Some(expr) = &param.ty {
                    self.input_type(expr, &var.ty, entry);
                }
            }
        }
    }

    /// Check `expr`, which resolves to `ty`, and the types that its declaration mentions.
    #[allow(clippy::too_many_lines)]
    fn input_type(&mut self, expr: &'a TypeExpr, ty: &Ty, entry: &str) {
        if !self.considered.insert(expr.span()) {
            return;
        }
        let at = Some(self.position(expr));
        let advice = format!(
            "Consider modelling values of type {} with a datatype and passing them as input to {{:{ENTRY}}} annotated method/function {entry}",
            type_name(ty)
        );
        let no_witness = format!(
            "Cannot find witness for type {ty}. Please consider adding a witness to the declaration"
        );
        let program = self.program;
        let named = match expr {
            TypeExpr::Named { path, .. } => path.last(),
            _ => None,
        };
        match ty.unwrap_ghost() {
            _ if named.is_some_and(|n| self.synonyms.contains_key(n.name.as_str())) => {
                let rhs = named.and_then(|n| self.synonyms.get(n.name.as_str()).copied());
                if let Some(rhs) = rhs {
                    self.input_type(rhs, ty, entry);
                }
            }
            Ty::Opaque { .. } | Ty::Array { .. } | Ty::Trait { .. } | Ty::Object { .. } => {
                self.report(
                    true,
                    at,
                    format!("Test Generation does not support abstract types, array types, and trait types as inputs.\n{advice}"),
                );
            }
            Ty::Class { id, .. } => {
                if let Some(class) = program.classes.iter().find(|c| c.id == *id)
                    && let Some(TopDecl::Class(decl)) = self.types.get(&class.span).copied()
                {
                    self.class_fields(&decl.members, &class.fields, entry);
                }
                self.report(
                    false,
                    at,
                    format!(
                        "Test Generation does not fully support class types as inputs.\n{advice}"
                    ),
                );
            }
            Ty::Arrow { .. } => self.report(
                false,
                at,
                format!(
                    "Test Generation does not fully support function types as inputs.\n{advice}"
                ),
            ),
            Ty::Nat => self.report(false, at, no_witness),
            Ty::Newtype { id, base, .. } => {
                let newtype = program.newtypes.iter().find(|n| n.id == *id);
                if newtype.is_some_and(|n| !matches!(n.witness, TypedWitness::Expr(_))) {
                    self.report(false, at, no_witness);
                }
                if let Some(TopDecl::Newtype(decl)) =
                    newtype.and_then(|n| self.types.get(&n.span)).copied()
                    && let Some(base_expr) = &decl.base
                {
                    self.input_type(base_expr, base, entry);
                }
            }
            Ty::Subset { id, base, .. } => {
                let subset = program.subsets.iter().find(|s| s.id == *id);
                if subset.is_some_and(|s| !matches!(s.witness, TypedWitness::Expr(_))) {
                    self.report(false, at, no_witness);
                }
                if let Some(TopDecl::TypeDecl(decl)) =
                    subset.and_then(|s| self.types.get(&s.span)).copied()
                    && let Some(TypeSynonymRhs::Subset {
                        base: Some(base_expr),
                        ..
                    }) = &decl.rhs
                {
                    self.input_type(base_expr, base, entry);
                }
            }
            Ty::Datatype { id, .. } => {
                let Some(datatype) = program.datatypes.iter().find(|d| d.id == *id) else {
                    return;
                };
                if datatype.is_codatatype {
                    self.report(
                        false,
                        at,
                        format!("Test Generation has not been properly tested with co-inductive datatypes.\n{advice}"),
                    );
                }
                if let Some(TopDecl::Datatype(decl)) = self.types.get(&datatype.span).copied() {
                    for (ctor, resolved) in decl.ctors.iter().zip(&datatype.ctors) {
                        for (param, field) in ctor.params.iter().zip(&resolved.params) {
                            if let Some(expr) = &param.ty {
                                self.input_type(expr, &field.ty, entry);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        self.type_args(expr, ty, entry);
    }

    fn class_fields(
        &mut self,
        members: &'a [TopDecl],
        fields: &[bayleaf_resolve::hir::FieldHir],
        entry: &str,
    ) {
        for member in members {
            let named: Vec<(&Ident, Option<&TypeExpr>)> = match member {
                TopDecl::Field(f) => f.names.iter().map(|(n, t)| (n, t.as_ref())).collect(),
                TopDecl::Const(c) => vec![(&c.name, c.ty.as_ref())],
                _ => continue,
            };
            for (name, expr) in named {
                let field = fields.iter().find(|f| f.name == name.name);
                let constant = self.program.consts.iter().find(|c| c.name == name.name);
                let ty = field.map(|f| &f.ty).or_else(|| constant.map(|c| &c.ty));
                if let (Some(expr), Some(ty)) = (expr, ty) {
                    self.input_type(expr, ty, entry);
                }
            }
        }
    }

    fn type_args(&mut self, expr: &'a TypeExpr, ty: &Ty, entry: &str) {
        let resolved: Vec<&Ty> = match ty.unwrap_ghost() {
            Ty::Seq(a) | Ty::Set(a) | Ty::ISet(a) | Ty::MultiSet(a) => vec![a],
            Ty::Array { elem, .. } => vec![elem],
            Ty::Map(a, b) | Ty::IMap(a, b) => vec![a, b],
            Ty::Tuple(args)
            | Ty::Datatype { args, .. }
            | Ty::Subset { args, .. }
            | Ty::Opaque { args, .. }
            | Ty::Class { args, .. }
            | Ty::Trait { args, .. } => args.iter().collect(),
            Ty::Arrow { params, ret, .. } => params.iter().chain([&**ret]).collect(),
            _ => return,
        };
        let written: Vec<&TypeExpr> = match expr {
            TypeExpr::Named { args, .. } => args.iter().collect(),
            TypeExpr::Tuple { elems, .. } => elems.iter().collect(),
            TypeExpr::Arrow { params, ret, .. } => params.iter().chain([&**ret]).collect(),
            TypeExpr::Primitive(..) | TypeExpr::Infer(_) => return,
        };
        for (expr, ty) in written.into_iter().zip(resolved) {
            self.input_type(expr, ty, entry);
        }
    }

    /// Dafny reports a function type at its arrow, and a qualified name at its last part.
    fn position(&self, expr: &TypeExpr) -> Span {
        match expr {
            TypeExpr::Arrow { ret, .. } => {
                let ret = ret.span();
                self.tokens.last(Span {
                    end: ret.start,
                    ..ret
                })
            }
            TypeExpr::Named { path, span, .. } => path.last().map_or(*span, |n| n.span),
            other => self.tokens.first(other.span()),
        }
    }

    fn time_limits(&mut self, members: &[Member<'_>], opts: &DafnyOptions) {
        let given = opts.verification_time_limit.unwrap_or(DEFAULT_TIME_LIMIT);
        let mut max = if given == 0 {
            DEFAULT_TIME_LIMIT
        } else {
            given
        };
        let mut slowest = None;
        for m in members {
            let attr = m.attrs.iter().find(|a| a.name == "timeLimit");
            if let Some(limit) = attr.and_then(|a| a.args.first()).and_then(int_literal)
                && limit > max
            {
                max = limit;
                slowest = Some(m);
            }
        }
        if let Some(m) = slowest {
            let name = m.name.map_or("_ctor", |n| &n.name);
            self.report(
                false,
                Some(m.at),
                format!(
                    "Method/function {name} is annotated with {{:timeLimit {max}}} but test generation is called with --verification-time-limit:{given}.\nConsider increasing the time limit for test generation"
                ),
            );
        }
    }
}

/// Dafny writes one parameter of a function type without parentheses.
fn type_name(ty: &Ty) -> String {
    match ty {
        Ty::Arrow { params, .. }
            if let [param] = params.as_slice()
                && !matches!(param, Ty::Arrow { .. } | Ty::Tuple(_)) =>
        {
            let text = ty.to_string();
            let param = param.to_string();
            text.replacen(&format!("({param})"), &param, 1)
        }
        _ => ty.to_string(),
    }
}

fn int_literal(e: &Expr) -> Option<u64> {
    match e {
        Expr::IntLit(digits, _) => digits.replace('_', "").parse().ok(),
        _ => None,
    }
}

/// How often a recursive call is inlined, or `None` if the attribute is not correct.
pub(super) fn inline_limit(attr: &Attribute) -> Option<usize> {
    match attr.args.as_slice() {
        [] => Some(1),
        [limit] => int_literal(limit)
            .filter(|n| (1..=u64::from(u32::MAX)).contains(n))
            .and_then(|n| usize::try_from(n).ok()),
        _ => None,
    }
}

#[derive(Default)]
struct Calls(HashSet<DefId>);

impl HirVisitor for Calls {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        if let TypedExprKind::FunctionCall { func, .. } = &expr.kind {
            self.0.insert(*func);
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        if let TypedStmtKind::MethodCall { method, .. } = &stmt.kind {
            self.0.insert(*method);
        }
        walk_stmt(self, stmt);
    }
}
