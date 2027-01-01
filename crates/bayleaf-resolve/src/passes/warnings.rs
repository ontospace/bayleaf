//! The warnings of Dafny about members without a proof, loops without a body, and values of `old`.

use std::collections::{BTreeMap, HashMap, HashSet};

use bayleaf_core::{Diagnostic, FileId, Span};
use bayleaf_syntax::{
    ArrowKind, Attribute, BinOp, BlockStmt, Expr, FunctionDecl, FunctionKind, LoadedUnit,
    MethodDecl, MethodKind, SpecClause, Stmt, TypeCharacteristic, TypeParam, UnOp,
};

use crate::model::hir::{
    FieldHir, FunctionHir, MethodHir, SpecClauseHir, TypedDecreases, TypedExpr, TypedExprKind,
    TypedStmt, TypedStmtKind, VarDeclHir,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, LocalId, Ty};
use crate::model::visitor::{HirVisitor, PatternVars, guard_vars, walk_expr, walk_stmt};
use crate::passes::decl_resolve::attr_bool;
use crate::passes::null_flow::NullFlow;

/// Does the declaration have `{:name}`, or `@AtName`?
fn has_attribute(attrs: &[Attribute], name: &str, at_name: &str) -> bool {
    (attrs.iter()).any(|attr| attr.name == if attr.is_at_attr { at_name } else { name })
}

fn is_axiom(attrs: &[Attribute]) -> bool {
    has_attribute(attrs, "axiom", "Axiom")
}

/// A function or a method, for the warnings about its contract.
struct Callable<'a> {
    attrs: &'a [Attribute],
    /// The kind in the messages about the whole member.
    kind: &'static str,
    specs: &'a [SpecClause],
    has_body: bool,
    is_static: bool,
    owner: Option<DefId>,
    module: usize,
    inputs: Vec<&'a Ty>,
    outputs: Vec<&'a Ty>,
    span: Span,
}

/// Warns about each `(==)` of a ghost member: only compiled code needs it.
fn warn_equality_params(ctx: &mut ResolverCtx, kind: &str, name: &str, params: &[TypeParam]) {
    let is_equality = |c: &TypeCharacteristic| matches!(c, TypeCharacteristic::Equality);
    for param in params {
        if param.characteristics.iter().any(is_equality) {
            let tp = &param.name;
            ctx.warning(tp.span, format!("type parameter {} of ghost {kind} {name} is declared (==), which is unnecessary because the {kind} doesn't contain any compiled code", tp.name));
        }
    }
}

pub fn warn_function(ctx: &mut ResolverCtx, module: usize, decl: &FunctionDecl, f: &FunctionHir) {
    let kind = match decl.kind {
        FunctionKind::Function | FunctionKind::FunctionMethod => "function",
        FunctionKind::Predicate | FunctionKind::PredicateMethod => "predicate",
        FunctionKind::LeastPredicate => "least predicate",
        FunctionKind::GreatestPredicate => "greatest predicate",
        FunctionKind::TwostateFunction => "twostate function",
        FunctionKind::TwostatePredicate => "twostate predicate",
    };
    let needs_axiom = warn_callable(
        ctx,
        &Callable {
            attrs: &decl.attrs,
            kind,
            specs: &decl.specs,
            has_body: decl.body.is_some(),
            is_static: f.is_static,
            owner: f.enclosing_datatype,
            module,
            inputs: f.params.iter().map(|param| &param.ty).collect(),
            outputs: vec![&f.return_ty],
            span: decl.name.span,
        },
    );
    if needs_axiom {
        warn_bodyless(ctx, "function", decl.span, &decl.specs);
    }
    if f.is_ghost {
        warn_equality_params(ctx, kind, &decl.name.name, &decl.type_params);
    }
}

pub fn warn_method(ctx: &mut ResolverCtx, module: usize, decl: &MethodDecl, m: &MethodHir) {
    let kind = match decl.kind {
        MethodKind::Method => "method",
        MethodKind::Lemma => "lemma",
        MethodKind::Constructor => "constructor",
        MethodKind::LeastLemma => "least lemma",
        MethodKind::GreatestLemma => "greatest lemma",
        MethodKind::TwostateLemma => "twostate lemma",
    };
    let types = |vars: &'_ [VarDeclHir]| vars.iter().map(|var| var.ty.clone()).collect::<Vec<_>>();
    let (inputs, outputs) = (types(&m.params), types(&m.returns));
    let callable = Callable {
        attrs: &decl.attrs,
        kind,
        specs: &decl.specs,
        has_body: decl.body.is_some(),
        is_static: m.is_static,
        owner: m.enclosing_datatype,
        module,
        inputs: inputs.iter().collect(),
        outputs: outputs.iter().collect(),
        span: decl.name.as_ref().map_or(decl.span, |name| name.span),
    };
    if warn_callable(ctx, &callable) {
        warn_bodyless(ctx, "method", decl.span, &decl.specs);
    }
    if m.is_ghost
        && let Some(name) = &decl.name
    {
        warn_equality_params(ctx, kind, &name.name, &decl.type_params);
    }
    if m.is_ghost && decl.body.is_some() && m.returns.is_empty() {
        let names: Vec<&str> = m.params.iter().map(|param| param.name.as_str()).collect();
        warn_induction(ctx, &decl.attrs, &names, Some(m.is_static));
    }
}

/// Warns when an explicit `{:induction ...}` lemma's induction hypothesis has no trigger in `ensures`.
pub fn warn_lemma_induction_trigger(
    ctx: &mut ResolverCtx,
    attrs: &[Attribute],
    m: &MethodHir,
    ensures: &[crate::model::hir::SpecClauseHir],
    span: Span,
) {
    if !(m.is_ghost && m.returns.is_empty()) {
        return;
    }
    let Some(attr) = attrs.iter().find(|attr| attr.name == "induction") else {
        return;
    };
    if attr.args.is_empty() || matches!(attr.args[..], [Expr::BoolLit(..)]) {
        return;
    }
    let mut binders = Vec::new();
    let mut next = 0;
    for arg in &attr.args {
        let Expr::Ident(name) = arg else {
            return;
        };
        let Some(idx) = m.params.iter().position(|p| p.name == name.name) else {
            return;
        };
        if idx < next {
            return;
        }
        next = idx + 1;
        binders.push(m.params[idx].clone());
    }
    if !super::triggers::has_induction_trigger(ctx, &binders, ensures, attrs) {
        #[allow(clippy::literal_string_with_formatting_args)]
        let msg = "Could not find a trigger for the induction hypothesis. Without a trigger, this may cause brittle verification. Change or remove the {:induction} attribute to generate a different induction hypothesis, or add {:nowarn} to silence this warning. For more information, see the section on quantifier instantiation rules in the reference manual.";
        ctx.induction_warnings.push(Diagnostic::warning(span, msg));
    }
}

#[allow(clippy::literal_string_with_formatting_args)]
/// Warns about a member as a whole. Returns if its `ensures` clauses need `{:axiom}`.
fn warn_callable(ctx: &mut ResolverCtx, callable: &Callable<'_>) -> bool {
    let Callable {
        attrs, kind, span, ..
    } = *callable;
    let has_subset_input = callable.inputs.iter().any(|ty| is_subset_type(ctx, ty));
    let has_subset_output = callable.outputs.iter().any(|ty| is_subset_type(ctx, ty));
    if has_subset_input {
        ctx.program.subset_inputs.insert(span);
    }
    if has_subset_output {
        ctx.program.subset_outputs.insert(span);
    }
    let is_extern = attrs.iter().any(|attr| attr.name == "extern");
    let is_axiom_member = is_axiom(attrs);
    let is_compiled = attr_bool(attrs, "compile") != Some(false);
    let has = |is_wanted: fn(&SpecClause) -> bool| callable.specs.iter().any(is_wanted);
    if is_extern && !ctx.allow_external_contracts && !is_axiom_member {
        let is_imported = !callable.has_body || !is_compiled;
        let has_post = has_subset_output || has(|spec| matches!(spec, SpecClause::Ensures { .. }));
        let has_pre = has_subset_input || has(|spec| matches!(spec, SpecClause::Requires { .. }));
        if is_imported && has_post {
            ctx.warning(span, format!("when a {kind} is imported, meaning it has no body and an {{:extern}} annotation, Dafny can not guarantee that its implementation satisfies its post-conditions (its ensures clauses and outputs that are subset types). To silence this warning, please add an {{:axiom}} attribute or use the option '--allow-external-contracts'."));
        }
        if !is_imported && has_pre {
            ctx.warning(span, format!("when a {kind} is exported, meaning it has a body and an {{:extern}} annotation, Dafny can not guarantee that it is called with arguments that satisfy its preconditions (its requires clauses and inputs that are subset types). To silence this warning, please add an {{:axiom}} attribute or use the option '--allow-external-contracts'"));
        }
    }
    if attr_bool(attrs, "verify") == Some(false) {
        ctx.warning(span, format!("The {{:verify false}} attribute should only be used during development. Consider using a bodyless {kind} together with the {{:axiom}} attribute instead"));
        return false;
    }
    let is_virtual =
        !callable.is_static && (callable.owner).is_some_and(|id| ctx.trait_decl(id).is_some());
    let is_abstract = (ctx.modules.get(callable.module))
        .is_some_and(|module| module.is_abstract || module.is_replaceable);
    !(callable.has_body
        || is_virtual
        || is_abstract
        || is_extern
        || is_axiom_member
        || ctx.allow_axioms)
}

/// Warns about each `ensures` clause of a member that needs `{:axiom}`.
fn warn_bodyless(ctx: &mut ResolverCtx, kind: &str, member: Span, specs: &[SpecClause]) {
    for spec in specs {
        if let SpecClause::Ensures { attrs, origin, .. } = spec
            && !is_axiom(attrs)
        {
            let message = format!(
                "This ensures clause is part of a bodyless {kind}. Add the {{:axiom}} attribute to it or the enclosing {kind} to suppress this warning"
            );
            let warning = Diagnostic::warning(*origin, message);
            ctx.clause_warnings.push((member, warning));
        }
    }
}

/// Is the type a subset type for Dafny? The types of references that are not null, and those of
/// functions that do not read the heap, are subset types too.
fn is_subset_type(ctx: &ResolverCtx, ty: &Ty) -> bool {
    match ctx.unifier.resolve(ty) {
        Ty::Nat | Ty::Subset { .. } => true,
        Ty::Class { nullable, .. }
        | Ty::Trait { nullable, .. }
        | Ty::Array { nullable, .. }
        | Ty::Object { nullable } => !nullable,
        Ty::Arrow { kind, .. } => kind != ArrowKind::Total,
        Ty::Ghost(ty) => is_subset_type(ctx, &ty),
        _ => false,
    }
}

/// Checks the arguments of `{:induction ..}`. `lemma` tells if a lemma is static; a quantifier has
/// `None`.
pub fn warn_induction(
    ctx: &mut ResolverCtx,
    attrs: &[Attribute],
    names: &[&str],
    lemma: Option<bool>,
) {
    let Some(attr) = attrs.iter().find(|attr| attr.name == "induction") else {
        return;
    };
    if attr.args.is_empty() || matches!(attr.args[..], [Expr::BoolLit(..)]) {
        return;
    }
    let (bound, whole) = match lemma {
        Some(_) => ("lemma parameter", "lemma"),
        None => ("bound variable", "quantifier"),
    };
    let mut may_be_this = lemma == Some(false);
    let mut next = 0;
    for arg in &attr.args {
        let mut message = None;
        match arg {
            Expr::Ident(name) if names.contains(&name.name.as_str()) => {
                let index = names.iter().position(|other| *other == name.name);
                match index.filter(|index| next <= *index) {
                    Some(index) => next = index + 1,
                    None => {
                        message = Some(format!(
                            "{bound}s given as :induction arguments must be given in the same order as in the {whole}; ignoring attribute"
                        ));
                    }
                }
                may_be_this &= message.is_some();
            }
            Expr::This(_) if lemma.is_some() => {
                if !may_be_this {
                    message = Some("lemma parameters given as :induction arguments must be given in the same order as in the lemma; ignoring attribute".to_owned());
                }
                may_be_this = false;
            }
            _ => {
                let literals = if next == 0 && !may_be_this {
                    "'false' or 'true' or "
                } else {
                    ""
                };
                message = Some(format!(
                    "invalid :induction attribute argument; expected {literals}{bound}; ignoring attribute"
                ));
            }
        }
        if let Some(message) = message {
            let at = bayleaf_syntax::expr_span(arg);
            ctx.induction_warnings
                .push(Diagnostic::warning(at, message));
            return;
        }
    }
}

/// The part of `span` that its first word `word` has.
#[must_use]
pub fn keyword(span: Span, word: &str) -> Span {
    let len = u32::try_from(word.len()).unwrap_or(0);
    Span {
        end: span.start + len,
        ..span
    }
}

/// Dafny gives the position of the name of an attribute, or that of the `@`.
#[must_use]
pub fn attr_name_span(attr: &Attribute) -> Span {
    if attr.is_at_attr {
        return keyword(attr.span, "@");
    }
    let start = attr.span.start + 2;
    keyword(Span { start, ..attr.span }, &attr.name)
}

/// Warns about `{:only}`, and about `assert!(..)`, which looks like Rust.
#[allow(clippy::literal_string_with_formatting_args)]
pub fn warn_assert(ctx: &mut ResolverCtx, attrs: &[Attribute], expr: &Expr, span: Span) {
    if let Some(only) = attrs.iter().find(|attr| attr.name == "only") {
        ctx.warning(
            attr_name_span(only),
            "Assertion with {:only} temporarily transforms other assertions into assumptions",
        );
        if let Some(arg @ Expr::StringLit(text, ..)) = only.args.first()
            && !matches!(text.trim_matches('"'), "before" | "after")
        {
            ctx.warning(
                bayleaf_syntax::expr_span(arg),
                "{:only} only accepts \"before\" or \"after\" as an optional argument",
            );
        }
    }
    if let Expr::Unary {
        op: UnOp::Not,
        expr,
        span: not,
    } = expr
        && matches!(**expr, Expr::Paren(..))
        && not.start == span.start + 6
    {
        ctx.negated_asserts.insert(span);
    }
}

/// The datatypes whose constructors all need a value of the type itself.
#[must_use]
pub fn find_empty_datatypes(ctx: &ResolverCtx) -> HashSet<Span> {
    let datatypes = &ctx.program.datatypes;
    // Memoize datatypes proven non-empty (monotone under cycle-breaking) so layered DAGs
    // do not explode exponentially in O(K^L).
    let mut memo: HashMap<(DefId, Vec<Ty>), bool> = HashMap::new();
    let mut non_empty_ids: HashSet<DefId> = HashSet::new();
    (datatypes.iter())
        .filter(|d| !d.is_codatatype && !d.ctors.is_empty())
        .filter(|d| {
            let params = d.type_params.iter();
            let args = params
                .map(|p| Ty::TypeParam {
                    id: p.id,
                    name: p.name.clone(),
                })
                .collect();
            let ty = Ty::Datatype {
                id: d.id,
                name: d.name.clone(),
                args,
            };
            is_obviously_empty(ctx, &ty, &mut HashSet::new(), &mut memo, &mut non_empty_ids).0
        })
        .map(|d| d.span)
        .collect()
}

fn is_obviously_empty(
    ctx: &ResolverCtx,
    ty: &Ty,
    visited: &mut HashSet<DefId>,
    memo: &mut HashMap<(DefId, Vec<Ty>), bool>,
    non_empty_ids: &mut HashSet<DefId>,
) -> (bool, bool) {
    match ty {
        Ty::Subset { base, .. } | Ty::Newtype { base, .. } | Ty::Ghost(base) => {
            is_obviously_empty(ctx, base, visited, memo, non_empty_ids)
        }
        Ty::Tuple(parts) => {
            let mut hit_cycle = false;
            for part in parts {
                let (empty, cyc) = is_obviously_empty(ctx, part, visited, memo, non_empty_ids);
                if empty {
                    return (true, cyc);
                }
                hit_cycle |= cyc;
            }
            (false, hit_cycle)
        }
        Ty::Datatype { id, args, .. } => {
            if args.is_empty() && non_empty_ids.contains(id) {
                return (false, false);
            }
            let key = (!args.is_empty()).then(|| (*id, args.clone()));
            if let Some(ref k) = key
                && let Some(&cached) = memo.get(k)
            {
                return (cached, false);
            }
            let Some(datatype) = ctx.program.find_datatype(*id) else {
                return (false, false);
            };
            if datatype.is_codatatype {
                if args.is_empty() {
                    non_empty_ids.insert(*id);
                }
                return (false, false);
            }
            if !visited.insert(*id) {
                return (true, true);
            }
            let mapping: Vec<(u32, Ty)> = (datatype.type_params.iter())
                .map(|param| param.id)
                .zip(args.iter().cloned())
                .collect();
            let mut all_empty = true;
            let mut any_cycle = false;
            for ctor in &datatype.ctors {
                let mut ctor_empty = false;
                let mut ctor_cycle = false;
                for p in &ctor.params {
                    let (empty, cyc) = is_obviously_empty(
                        ctx,
                        &p.ty.substitute_params(&mapping),
                        visited,
                        memo,
                        non_empty_ids,
                    );
                    ctor_cycle |= cyc;
                    if empty {
                        ctor_empty = true;
                        break;
                    }
                }
                if !ctor_empty {
                    all_empty = false;
                    any_cycle |= ctor_cycle;
                    break;
                }
                any_cycle |= ctor_cycle;
            }
            visited.remove(id);
            if !all_empty && args.is_empty() {
                non_empty_ids.insert(*id);
            }
            if (!all_empty || !any_cycle)
                && let Some(k) = key
            {
                memo.insert(k, all_empty);
            }
            (all_empty, any_cycle)
        }
        _ => (false, false),
    }
}

/// The warnings that need the types of the whole program.
#[derive(Default)]
pub struct BodyWarnings {
    /// About comparisons that have always the same result, and quantifiers that look wrong.
    pub inference: Vec<Diagnostic>,
    /// About loops without a body.
    pub loops: Vec<Diagnostic>,
    /// About `old` with a value that does not change, and about `assert!(..)`.
    pub linter: Vec<Diagnostic>,
}

#[must_use]
pub fn find_body_warnings(ctx: &ResolverCtx, units: &[LoadedUnit]) -> BodyWarnings {
    let operators = units.iter().flat_map(|unit| &unit.program.null_operators);
    let mut finder = Finder {
        ctx,
        null_operators: operators.map(|op| ((op.file, op.end), *op)).collect(),
        fixed: HashSet::new(),
        mutable: HashSet::new(),
        found: BodyWarnings::default(),
        null_tests: Vec::new(),
    };
    for f in &ctx.program.functions {
        finder.defaults(&f.params);
        finder.clauses(&f.requires);
        f.reads.iter().for_each(|e| finder.visit_expr(e));
        finder.clauses(&f.ensures);
        f.decreases.iter().for_each(|d| finder.visit_decreases(d));
        f.body.iter().for_each(|e| finder.visit_expr(e));
        f.by_method
            .iter()
            .flatten()
            .for_each(|s| finder.visit_stmt(s));
    }
    for class in ctx.program.classes.iter().filter(|c| c.is_iterator) {
        let body = class.iterator_body.iter().flatten();
        body.for_each(|s| finder.visit_stmt(s));
        // Dafny does not look for `old` in an iterator.
        finder
            .found
            .linter
            .retain(|w| !is_inside(w.span, class.span));
    }
    let iterators = || ctx.program.classes.iter().filter(|c| c.is_iterator);
    let is_generated = |m: &MethodHir| iterators().any(|c| Some(c.id) == m.enclosing_datatype);
    for m in ctx.program.methods.iter().filter(|m| !is_generated(m)) {
        finder.mutable.extend(m.returns.iter().map(|var| var.id));
        finder.defaults(&m.params);
        finder.clauses(&m.requires);
        m.reads.iter().for_each(|e| finder.visit_expr(e));
        m.modifies.iter().for_each(|e| finder.visit_expr(e));
        finder.clauses(&m.ensures);
        m.decreases.iter().for_each(|d| finder.visit_decreases(d));
        m.body.iter().flatten().for_each(|s| finder.visit_stmt(s));
    }
    // Dafny does not look for `old` outside of functions and methods.
    let linter = finder.found.linter.len();
    for c in &ctx.program.consts {
        c.init.iter().for_each(|e| finder.visit_expr(e));
    }
    for field in (ctx.program.datatypes.iter())
        .flat_map(|datatype| &datatype.ctors)
        .flat_map(|ctor| &ctor.params)
    {
        field.default.iter().for_each(|e| finder.visit_expr(e));
    }
    for ty in &ctx.program.subsets {
        finder.visit_expr(&ty.constraint);
    }
    for ty in &ctx.program.newtypes {
        ty.constraint.iter().for_each(|e| finder.visit_expr(e));
    }
    finder.found.linter.truncate(linter);
    if !finder.null_tests.is_empty() {
        let flow = NullFlow::new(ctx);
        finder.null_tests.retain(|(_, e)| flow.can_be_null(e));
        let uncertain: HashSet<Span> = finder.null_tests.iter().map(|(at, _)| *at).collect();
        (finder.found.inference).retain(|warning| !uncertain.contains(&warning.span));
    }
    finder.found
}

const fn is_inside(inner: Span, outer: Span) -> bool {
    inner.file.0 == outer.file.0 && outer.start <= inner.start && inner.end <= outer.end
}

struct Finder<'a> {
    ctx: &'a ResolverCtx,
    /// The operators next to `null`, by file and end.
    null_operators: BTreeMap<(FileId, u32), Span>,
    /// The variables of binding guards. The typed tree declares them as locals.
    fixed: HashSet<LocalId>,
    /// The local variables and out-parameters. Bound variables and in-parameters never change.
    mutable: HashSet<LocalId>,
    found: BodyWarnings,
    /// The operators and the other operands of the warnings about `null`.
    null_tests: Vec<(Span, TypedExpr)>,
}

impl Finder<'_> {
    fn clauses(&mut self, clauses: &[SpecClauseHir]) {
        for clause in clauses {
            self.visit_expr(&clause.expr);
        }
    }

    fn defaults(&mut self, params: &[VarDeclHir]) {
        let defaults = params.iter().filter_map(|param| param.default.as_ref());
        defaults.for_each(|e| self.visit_expr(e));
    }

    fn check_loop(&mut self, stmt: &TypedStmt) {
        let (index, bounds, invariants, decreases, modifies) = match &stmt.kind {
            TypedStmtKind::While {
                cond,
                invariants,
                decreases,
                modifies,
                body: None,
            } => (None, [cond.as_ref(), None], invariants, decreases, modifies),
            TypedStmtKind::For {
                var,
                start,
                end,
                invariants,
                decreases,
                modifies,
                body: None,
                ..
            } => (
                Some(var),
                [Some(start), end.as_ref()],
                invariants,
                decreases,
                modifies,
            ),
            _ => return,
        };
        let mut free = FreeVars::new(self.ctx);
        bounds
            .into_iter()
            .flatten()
            .for_each(|e| free.visit_expr(e));
        for inv in invariants {
            free.visit_expr(&inv.expr);
        }
        for measure in decreases {
            if let TypedDecreases::Expr(e) = measure {
                free.visit_expr(e);
            }
        }
        let mut names: Vec<&str> = index.iter().map(|var| var.name.as_str()).collect();
        for (id, name) in &free.vars {
            if self.mutable.contains(id) {
                names.push(name);
            }
        }
        if free.uses_heap || !modifies.is_empty() {
            names.push("$Heap");
        }
        let frame = if names.is_empty() {
            String::new()
        } else {
            format!(" (loop frame: {})", names.join(", "))
        };
        let message = format!("this loop has no body{frame}");
        let at = if index.is_none() {
            keyword(stmt.span, "while")
        } else {
            stmt.span
        };
        self.found.loops.push(Diagnostic::warning(at, message));
    }
}

impl Finder<'_> {
    /// `other` is the operand that is not the literal `null`.
    fn check_null_test(
        &mut self,
        op: BinOp,
        left: &TypedExpr,
        right: &TypedExpr,
        other: &TypedExpr,
    ) {
        let file = left.span.file;
        if left.span.end > right.span.start {
            return;
        }
        let mut between = (self.null_operators)
            .range((file.source(), left.span.end)..(file.source(), right.span.start + 1));
        let Some((_, at)) = between.next() else {
            return;
        };
        let at = at.in_copy(file.copy());
        let ty = self.ctx.unifier.resolve(&other.ty);
        let ty = ty.unwrap_ghost();
        let is_positive = matches!(op, BinOp::Eq | BinOp::In);
        let value = !is_positive;
        let of_elements = |what: &str| {
            let non = if is_positive { "" } else { "non-" };
            format!(
                "the type of the other operand is a {what} of non-null elements, so the {non}inclusion test of 'null' will always return '{value}'"
            )
        };
        let message = match (op, ty) {
            // `null` can be a key of the map that has it on its left side.
            (_, Ty::Map(..) | Ty::IMap(..))
                if matches!(other.kind, TypedExprKind::MapDisplay { .. }) =>
            {
                return;
            }
            (BinOp::Eq | BinOp::Neq, ty) if is_non_null(ty) => {
                let name = match &other.kind {
                    TypedExprKind::Local(_, name) => Some(format!("variable '{name}'")),
                    TypedExprKind::FieldRead {
                        receiver,
                        owner,
                        field,
                    } => (self.is_field_non_null(receiver, *owner, field))
                        .then(|| format!("field '{field}'")),
                    TypedExprKind::ConstRef(id, name, ..) => (self.ctx.const_decl(*id))
                        .is_none_or(|c| is_non_null(&c.ty))
                        .then(|| format!("field '{name}'")),
                    TypedExprKind::DatatypeDestructor {
                        datatype,
                        field_name,
                        ..
                    } => (self.ctx.datatype(*datatype))
                        .into_iter()
                        .flat_map(|datatype| &datatype.ctors)
                        .flat_map(|ctor| &ctor.params)
                        .any(|param| param.name == *field_name && is_non_null(&param.ty))
                        .then(|| format!("field '{field_name}'")),
                    _ => None,
                };
                let hint = name.map_or_else(String::new, |name| {
                    let ty = with_null(ty.clone());
                    format!(" (to make it possible for {name} to have the value 'null', declare its type to be '{ty}')")
                });
                format!("the type of the other operand is a non-null type, so this comparison with 'null' will always return '{value}'{hint}")
            }
            (BinOp::In | BinOp::NotIn, Ty::Set(elem) | Ty::ISet(elem)) if is_non_null(elem) => {
                of_elements("set")
            }
            (BinOp::In | BinOp::NotIn, Ty::Seq(elem)) if is_non_null(elem) => of_elements("seq"),
            (BinOp::In | BinOp::NotIn, Ty::MultiSet(elem)) if is_non_null(elem) => {
                of_elements("multiset")
            }
            (BinOp::In | BinOp::NotIn, Ty::Map(key, _) | Ty::IMap(key, _)) if is_non_null(key) => {
                "the type of the other operand is a map to a non-null type, so the inclusion test of 'null' will always return 'false'".to_owned()
            }
            _ => return,
        };
        self.null_tests.push((at, other.clone()));
        (self.found.inference).push(Diagnostic::warning(at, message));
    }

    /// Has the declaration of a field a type without `null`? If the type is a type parameter, Dafny
    /// does not name the field.
    fn is_field_non_null(&self, receiver: &TypedExpr, owner: Option<DefId>, name: &str) -> bool {
        let program = &self.ctx.program;
        let receiver = self.ctx.unifier.resolve(&receiver.ty);
        let owner = owner.or_else(|| match receiver.unwrap_ghost().unwrap_subset_base() {
            Ty::Class { id, .. } | Ty::Trait { id, .. } => Some(*id),
            _ => None,
        });
        let of_class = (program.classes.iter())
            .filter(|class| Some(class.id) == owner)
            .flat_map(|class| &class.fields)
            .find(|field| field.name == name);
        // The field can come from a trait.
        let field = of_class.or_else(|| {
            let fields = program.traits.iter().flat_map(|t| &t.fields);
            fields.into_iter().find(|field| field.name == name)
        });
        field.is_none_or(|field| is_non_null(&field.ty))
    }
}

impl HirVisitor for Finder<'_> {
    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::If { then_branch, .. } => {
                self.fixed.extend(guard_vars(then_branch, stmt.span));
            }
            TypedStmtKind::IfCase { cases } => {
                for (_, body, span) in cases {
                    self.fixed.extend(guard_vars(body, *span));
                }
            }
            TypedStmtKind::VarDecl { vars, .. } => {
                let ids = vars.iter().map(|var| var.id);
                (self.mutable).extend(ids.filter(|id| !self.fixed.contains(id)));
            }
            TypedStmtKind::Match { cases, .. } => {
                let mut found = PatternVars(Vec::new());
                for case in cases {
                    found.visit_pattern(&case.pattern);
                }
                self.mutable.extend(found.0.into_iter().map(|(id, _)| id));
            }
            _ => {}
        }
        if let TypedStmtKind::Forall { body: None, .. } = &stmt.kind {
            let message = "this forall statement has no body";
            (self.found.loops).push(Diagnostic::warning(stmt.span, message));
        }
        if matches!(stmt.kind, TypedStmtKind::Assert { .. })
            && self.ctx.negated_asserts.contains(&stmt.span)
        {
            self.found.linter.push(Diagnostic::warning(keyword(stmt.span, "assert"), "You have written an assert statement with a negated condition, but the lack of whitespace between 'assert' and '!' suggests you may be used to Rust and have accidentally negated the asserted condition. If you did not intend the negation, remove the '!' and the parentheses; if you do want the negation, please add a space between the 'assert' and '!'."));
        }
        self.check_loop(stmt);
        walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &TypedExpr) {
        if let TypedExprKind::Quantifier { triggers, .. } = &expr.kind {
            // Dafny looks at the triggers two times.
            (triggers.iter().flatten()).for_each(|e| self.visit_expr(e));
        }
        if let TypedExprKind::Old { expr: value, .. } = &expr.kind
            && !reads_heap(self.ctx, value)
        {
            self.found.linter.push(Diagnostic::warning(
                keyword(expr.span, "old"),
                "Argument to 'old' does not dereference the mutable heap, so this use of 'old' has no effect",
            ));
        }
        if matches!(expr.kind, TypedExprKind::Quantifier { .. })
            && self.ctx.exists_implications.contains(&expr.span)
        {
            let message = "the quantifier has the form 'exists x :: A ==> B', which most often is a typo for 'exists x :: A && B'; if you think otherwise, rewrite as 'exists x :: (A ==> B)' or 'exists x :: !A || B' to suppress this warning";
            (self.found.inference).push(Diagnostic::warning(keyword(expr.span, "exists"), message));
        }
        if let TypedExprKind::Binary { op, left, right } = &expr.kind {
            let is_null = |e: &TypedExpr| matches!(e.kind, TypedExprKind::Null);
            if is_null(left) {
                self.check_null_test(*op, left, right, right);
            } else if is_null(right) {
                self.check_null_test(*op, left, right, left);
            }
        }
        walk_expr(self, expr);
    }
}

/// The type if it is one of references that are not null.
const fn is_non_null(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Class {
            nullable: false,
            ..
        } | Ty::Trait {
            nullable: false,
            ..
        } | Ty::Array {
            nullable: false,
            ..
        } | Ty::Object { nullable: false }
    )
}

/// The same type with `null`.
fn with_null(mut ty: Ty) -> Ty {
    if let Ty::Class { nullable, .. }
    | Ty::Trait { nullable, .. }
    | Ty::Array { nullable, .. }
    | Ty::Object { nullable } = &mut ty
    {
        *nullable = true;
    }
    ty
}

/// Is the conclusion of the body of a `forall` statement without `ensures` clauses known? It is for
/// one assignment, one call and one calculation.
#[must_use]
pub fn has_known_conclusion(body: &BlockStmt) -> bool {
    let mut stmts = &body.stmts[..];
    if stmts.is_empty() {
        return true;
    }
    loop {
        match stmts {
            [Stmt::Block(block)] => stmts = &block.stmts,
            [Stmt::Assign { lhs, .. }] => return lhs.len() == 1,
            [Stmt::CallOrExpr { .. } | Stmt::Calc { .. }] => return true,
            _ => return false,
        }
    }
}

/// Is this a field that `var` declares? A constant and a part of a datatype do not change.
fn is_mutable_field(ctx: &ResolverCtx, receiver: &Ty, owner: Option<DefId>, name: &str) -> bool {
    let owner = owner.or(match receiver {
        Ty::Class { id, .. } | Ty::Trait { id, .. } => Some(*id),
        _ => None,
    });
    let has = |fields: &[FieldHir]| fields.iter().any(|field| field.name == name);
    if let Some(class) = owner.and_then(|id| ctx.class_decl(id))
        && has(&class.fields)
    {
        return !class.immutable_fields.iter().any(|field| field == name);
    }
    let is_reference = |id: &DefId| ctx.class_decl(*id).is_some() || ctx.trait_decl(*id).is_some();
    owner.as_ref().is_some_and(is_reference) && ctx.program.traits.iter().any(|t| has(&t.fields))
}

/// Does the value of an expression in `old` depend on the heap?
#[must_use]
pub fn reads_heap(ctx: &ResolverCtx, value: &TypedExpr) -> bool {
    let mut free = FreeVars::new(ctx);
    free.has_statements = true;
    free.visit_expr(value);
    free.uses_heap
}

/// The variables of an expression in their order, and whether its value depends on the heap.
struct FreeVars<'a> {
    /// Whether to look at the statements in expressions.
    has_statements: bool,
    ctx: &'a ResolverCtx,
    vars: Vec<(LocalId, String)>,
    uses_heap: bool,
}

impl<'a> FreeVars<'a> {
    const fn new(ctx: &'a ResolverCtx) -> Self {
        Self {
            has_statements: false,
            ctx,
            vars: Vec::new(),
            uses_heap: false,
        }
    }
}

impl HirVisitor for FreeVars<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        let is_array = |e: &TypedExpr| matches!(e.ty, Ty::Array { .. });
        match &expr.kind {
            TypedExprKind::Local(id, name) => {
                if self.vars.iter().all(|(other, _)| other != id) {
                    self.vars.push((*id, name.clone()));
                }
            }
            TypedExprKind::FieldRead {
                receiver,
                owner,
                field,
            } => self.uses_heap |= is_mutable_field(self.ctx, &receiver.ty, *owner, field),
            TypedExprKind::MemLoc { .. }
            | TypedExprKind::Apply { .. }
            | TypedExprKind::ArrowRequires { .. }
            | TypedExprKind::ArrowReads { .. }
            | TypedExprKind::Unchanged { .. }
            | TypedExprKind::Allocated(_) => self.uses_heap = true,
            TypedExprKind::Index { receiver, .. }
            | TypedExprKind::Slice { receiver, .. }
            | TypedExprKind::IndexUpdate { receiver, .. } => self.uses_heap |= is_array(receiver),
            TypedExprKind::FunctionCall { func, .. } => {
                self.uses_heap |=
                    (self.ctx.function(*func)).is_none_or(|f| f.reads_star || !f.reads.is_empty());
            }
            TypedExprKind::Old { .. } => {
                // The value inside is that of another heap.
                let before = self.uses_heap;
                walk_expr(self, expr);
                self.uses_heap = before;
                return;
            }
            _ => {}
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        if self.has_statements {
            self.uses_heap |= matches!(stmt.kind, TypedStmtKind::MethodCall { .. });
            walk_stmt(self, stmt);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::find_empty_datatypes;
    use crate::model::hir::{DatatypeCtorHir, DatatypeFieldHir, DatatypeHir};
    use crate::model::scope::ResolverCtx;
    use crate::model::types::{DefId, LocalId, Ty};
    use bayleaf_core::{FileId, Span};

    fn dt(id: u32, name: &str, ctors: Vec<DatatypeCtorHir>) -> DatatypeHir {
        DatatypeHir {
            id: DefId(id),
            module_path: Vec::new(),
            name: name.to_owned(),
            boogie_name: name.to_owned(),
            is_codatatype: false,
            type_params: Vec::new(),
            extends: Vec::new(),
            ctors,
            consts: Vec::new(),
            methods: Vec::new(),
            functions: Vec::new(),
            span: Span::new(FileId(0), id, id + 1),
        }
    }

    fn param(ty: Ty) -> DatatypeFieldHir {
        DatatypeFieldHir {
            id: LocalId(0),
            name: "x".to_owned(),
            ty,
            is_ghost: false,
            is_declared_ghost: false,
            default: None,
            span: Span::dummy(),
        }
    }

    fn dt_ref(id: u32, name: &str) -> Ty {
        Ty::Datatype {
            id: DefId(id),
            name: name.to_owned(),
            args: Vec::new(),
        }
    }

    fn ctor(name: &str, params: Vec<DatatypeFieldHir>) -> DatatypeCtorHir {
        DatatypeCtorHir {
            is_ghost: false,
            name: name.to_owned(),
            params,
            span: Span::dummy(),
        }
    }

    #[test]
    fn find_empty_datatypes_handles_cycles_and_inhabited_mutual_recursion() {
        let mut ctx = ResolverCtx::new();
        ctx.program
            .datatypes
            .push(dt(1, "A", vec![ctor("MkA", vec![param(dt_ref(2, "B"))])]));
        ctx.program
            .datatypes
            .push(dt(2, "B", vec![ctor("MkB", vec![param(dt_ref(1, "A"))])]));
        ctx.program
            .datatypes
            .push(dt(3, "C", vec![ctor("MkC", vec![param(dt_ref(4, "D"))])]));
        ctx.program.datatypes.push(dt(
            4,
            "D",
            vec![
                ctor("MkD", vec![param(dt_ref(3, "C"))]),
                ctor("Base", Vec::new()),
            ],
        ));
        let empty = find_empty_datatypes(&ctx);
        assert!(empty.contains(&Span::new(FileId(0), 1, 2)));
        assert!(empty.contains(&Span::new(FileId(0), 2, 3)));
        assert!(!empty.contains(&Span::new(FileId(0), 3, 4)));
        assert!(!empty.contains(&Span::new(FileId(0), 4, 5)));
    }

    #[test]
    fn find_empty_datatypes_memoizes_generic_instantiations() {
        let mut ctx = ResolverCtx::new();
        ctx.program
            .datatypes
            .push(dt(1, "A", vec![ctor("MkA", vec![param(dt_ref(1, "A"))])]));
        ctx.program.datatypes.push(DatatypeHir {
            type_params: vec![crate::model::hir::TypeParamHir {
                id: 1,
                name: "T".to_owned(),
                is_no_ref: false,
                is_auto_init: false,
                is_nonempty: false,
            }],
            ..dt(
                5,
                "Box",
                vec![ctor(
                    "MkBox",
                    vec![param(Ty::TypeParam {
                        id: 1,
                        name: "T".to_owned(),
                    })],
                )],
            )
        });
        let box_int = Ty::Datatype {
            id: DefId(5),
            name: "Box".to_owned(),
            args: vec![Ty::Int],
        };
        let box_a = Ty::Datatype {
            id: DefId(5),
            name: "Box".to_owned(),
            args: vec![dt_ref(1, "A")],
        };
        let mut memo = std::collections::HashMap::new();
        let mut non_empty_ids = std::collections::HashSet::new();
        assert!(
            !super::is_obviously_empty(
                &ctx,
                &box_int,
                &mut std::collections::HashSet::new(),
                &mut memo,
                &mut non_empty_ids,
            )
            .0
        );
        assert!(memo.contains_key(&(DefId(5), vec![Ty::Int])));
        assert!(
            super::is_obviously_empty(
                &ctx,
                &box_a,
                &mut std::collections::HashSet::new(),
                &mut memo,
                &mut non_empty_ids,
            )
            .0
        );
        assert!(!find_empty_datatypes(&ctx).contains(&Span::new(FileId(0), 5, 6)));
    }
}
