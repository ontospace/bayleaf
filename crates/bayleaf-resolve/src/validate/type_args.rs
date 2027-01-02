//! Checks that type arguments have the characteristics and the bounds of their type parameters.

use std::cell::OnceCell;
use std::collections::HashSet;

use bayleaf_core::{FastHashMap as HashMap, Span};
use bayleaf_syntax::{
    ArrowKind, BinOp, ExportItem, FieldDecl, FunctionKind, MethodKind, TypeExpr, TypeParam,
};

use crate::model::datatypes::EqualitySupport;
use crate::model::hir::{
    MapMemberKind, MethodHir, TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr,
    TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit, TypedWitness, VarDeclHir,
};
use crate::model::scope::{ResolverCtx, TypeDef};
use crate::model::types::{DefId, LocalId, Ty, deep_base_type};
use crate::passes::decl_resolve::{PendingIterator, PendingUnits};

use super::ghost::{GhostFacts, assign_lhs_is_ghost, expr_references_ghost, stmts_are_erased};
use super::meta::{ParamBounds, TypeCharReq, ValidationMeta, is_inc};
use super::numeric_pretypes::{Head as NumericHead, NatSynonyms, NumericPretypes};
use super::types::{
    contains_no_references_in_mod, supports_auto_init_in_mod, supports_equality_except,
    supports_equality_operator, supports_nonempty_in_mod,
};
use super::visitor::{HirVisitor, walk_expr, walk_stmt};
use super::written_types::Shape;
use crate::passes::expr_resolve::is_assignable_subtype;

/// An error in the declarations of a module.
pub(super) struct TypeArgError {
    pub(super) module: usize,
    pub(super) span: Span,
    pub(super) message: String,
}

/// The operators whose operands can need equality.
const fn needs_equality(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Eq | BinOp::Neq | BinOp::In | BinOp::NotIn | BinOp::Lt | BinOp::Le
    )
}

const fn operator_text(op: BinOp) -> &'static str {
    match op {
        BinOp::Neq => "!=",
        BinOp::In => "in",
        BinOp::NotIn => "!in",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        _ => "==",
    }
}

/// Checks all modules that are not in `skipped`.
pub(super) fn check_type_args(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    ghost: &GhostFacts,
    skipped: &HashSet<usize>,
) -> (Vec<TypeArgError>, NatSynonyms) {
    let mut check = TypeArgCheck::new(ctx, pending, meta, ghost);
    for (module, decl) in declarations(ctx, pending) {
        if !skipped.contains(&module) {
            check.module = module;
            check.declaration(&decl);
        }
    }
    // Dafny finds these errors when it infers types, and then it does not look for the others.
    let inference_errors = std::mem::take(&mut check.inference_errors);
    let unresolved: HashSet<usize> = inference_errors.iter().map(|e| e.module).collect();
    check.errors.retain(|e| !unresolved.contains(&e.module));
    check.errors.extend(inference_errors);
    // Dafny does not look at a module that depends on a module with an error.
    let failed: HashSet<usize> = check.errors.iter().map(|e| e.module).collect();
    let mut dependent: HashSet<usize> = HashSet::new();
    loop {
        let has_failed = |module: &usize| {
            let source = ctx.modules[*module].export_source_mod;
            [Some(*module), source]
                .into_iter()
                .flatten()
                .any(|m| failed.contains(&m) || dependent.contains(&m))
        };
        let more: Vec<usize> = (ctx.modules.iter().enumerate())
            .filter(|(index, module)| {
                let used = module.alias_imports.values().chain(&module.opened_imports);
                let nested = module.submodules.values().filter(|_| *index != 0);
                !dependent.contains(index) && used.chain(nested).any(has_failed)
            })
            .map(|(index, _)| index)
            .collect();
        if more.is_empty() {
            break;
        }
        dependent.extend(more);
    }
    check.errors.retain(|e| !dependent.contains(&e.module));
    (check.errors, check.nat_synonyms)
}

enum Decl<'a> {
    Parents(DefId, &'a [TypeExpr], &'a [Ty]),
    Datatype(DefId),
    RightSide(DefId, Span),
    Newtype(DefId, Option<&'a TypeExpr>),
    Iterator(&'a PendingIterator),
    Field(DefId, &'a FieldDecl),
    Const(DefId, Option<&'a TypeExpr>),
    Function(DefId, Option<&'a TypeExpr>),
    Method(DefId),
}

/// The declarations in the order of Dafny: first the members of the module, then each type.
fn declarations<'a>(ctx: &'a ResolverCtx, pending: &'a PendingUnits) -> Vec<(usize, Decl<'a>)> {
    type Position = (bayleaf_core::FileId, u32);
    let position = |span: Span| (span.file, span.start);
    let mut owners: HashMap<DefId, Position> = HashMap::default();
    let mut found: Vec<(usize, Option<Position>, Option<Position>, Decl<'a>)> = Vec::new();
    for opaque in &pending.opaques {
        owners.insert(opaque.id, position(opaque.decl.name.span));
    }
    let mut add_type = |module: usize, id: DefId, span: Span, decl: Decl<'a>| {
        owners.insert(id, position(span));
        if !is_inc(pending, span) {
            found.push((module, Some(position(span)), None, decl));
        }
    };
    for class in &pending.classes {
        if let Some(hir) = ctx.class_decl(class.id) {
            let decl = Decl::Parents(class.id, &class.decl.extends, &hir.extends);
            add_type(class.mod_idx, class.id, class.decl.name.span, decl);
        }
    }
    for class in &pending.traits {
        if let Some(hir) = ctx.trait_decl(class.id) {
            let decl = Decl::Parents(class.id, &class.decl.extends, &hir.extends);
            add_type(class.mod_idx, class.id, class.decl.name.span, decl);
        }
    }
    for datatype in &pending.datatypes {
        let span = datatype.decl.name.span;
        add_type(
            datatype.mod_idx,
            datatype.id,
            span,
            Decl::Datatype(datatype.id),
        );
    }
    for synonym in &pending.types {
        let span = synonym.decl.name.span;
        let decl = Decl::RightSide(synonym.id, span);
        add_type(synonym.mod_idx, synonym.id, span, decl);
    }
    for subset in &pending.subsets {
        let span = subset.decl.name.span;
        add_type(
            subset.mod_idx,
            subset.id,
            span,
            Decl::RightSide(subset.id, span),
        );
    }
    for newtype in &pending.newtypes {
        let decl = Decl::Newtype(newtype.id, newtype.decl.base.as_ref());
        add_type(newtype.mod_idx, newtype.id, newtype.decl.name.span, decl);
    }
    for iterator in &pending.iterators {
        let decl = Decl::Iterator(iterator);
        add_type(
            iterator.mod_idx,
            iterator.class_id,
            iterator.decl.name.span,
            decl,
        );
    }
    let mut add_member = |module: usize, owner: Option<DefId>, span: Span, decl: Decl<'a>| {
        if !is_inc(pending, span) {
            let owner = owner.and_then(|id| owners.get(&id).copied());
            found.push((module, owner, Some(position(span)), decl));
        }
    };
    let classes = pending.classes.iter().map(|c| (c.mod_idx, c.id, &c.fields));
    let traits = pending.traits.iter().map(|t| (t.mod_idx, t.id, &t.fields));
    for (module, id, fields) in classes.chain(traits) {
        for (field, _, _) in fields {
            add_member(module, Some(id), field.span, Decl::Field(id, field));
        }
    }
    for constant in &pending.consts {
        let decl = Decl::Const(constant.id, constant.decl.ty.as_ref());
        let owner = constant.enclosing_type;
        add_member(constant.mod_idx, owner, constant.decl.span, decl);
    }
    for function in &pending.functions {
        let decl = Decl::Function(function.id, function.decl.return_type.as_ref());
        let owner = function.enclosing_datatype;
        add_member(function.mod_idx, owner, function.decl.span, decl);
    }
    for method in &pending.methods {
        let owner = method.enclosing_datatype;
        add_member(
            method.mod_idx,
            owner,
            method.decl.span,
            Decl::Method(method.id),
        );
    }
    found.sort_by_key(|(module, owner, member, _)| (*module, *owner, *member));
    (found.into_iter())
        .map(|(module, _, _, decl)| (module, decl))
        .collect()
}

/// Types with the positions of their first and last tokens.
type WrittenArgs = Vec<(Span, Shape)>;

#[allow(clippy::struct_excessive_bools)]
struct TypeArgCheck<'a> {
    ctx: &'a ResolverCtx,
    pending: &'a PendingUnits,
    meta: &'a ValidationMeta,
    ghost: &'a GhostFacts,
    /// The position and the name of each type declaration.
    names: HashMap<DefId, (Span, &'a str)>,
    /// The written type of each constant, and the written result of each function.
    results: HashMap<DefId, &'a TypeExpr>,
    fields: HashMap<(DefId, &'a str), &'a TypeExpr>,
    type_params: OnceCell<HashMap<u32, Span>>,
    locals: HashMap<LocalId, Shape>,
    /// The bounds that the new type system finds violated when it infers types.
    inference_errors: Vec<TypeArgError>,
    /// The element types of `{}` in `x in {}`.
    empty_displays: HashMap<Span, Shape>,
    /// The variables without a written type that did not get a value yet.
    untyped: HashSet<LocalId>,
    /// The variables that got their type from a value.
    inferred: HashSet<LocalId>,
    /// Variables that Dafny does not check, because it has them only one time.
    checked_before: HashSet<LocalId>,
    in_ghost: bool,
    /// Whether each result of the method is ghost.
    results_ghost: Vec<bool>,
    /// Finds the types of the local variables. No errors yet.
    is_first_pass: bool,
    /// Only looks if the body has something that can have an error, and sets `may_fail`.
    is_scan: bool,
    may_fail: bool,
    /// The declarations with a characteristic or a bound on a type parameter.
    strict: HashSet<DefId>,
    /// Whether there are type arguments that a `Ty` does not have: those of synonyms and newtypes.
    has_hidden_args: bool,
    numeric_pretypes: Option<NumericPretypes>,
    nat_synonyms: NatSynonyms,
    module: usize,
    errors: Vec<TypeArgError>,
}

impl<'a> TypeArgCheck<'a> {
    fn new(
        ctx: &'a ResolverCtx,
        pending: &'a PendingUnits,
        meta: &'a ValidationMeta,
        ghost: &'a GhostFacts,
    ) -> Self {
        let datatypes = pending.datatypes.iter().map(|d| (d.id, &d.decl.name));
        let classes = pending.classes.iter().map(|c| (c.id, &c.decl.name));
        let traits = pending.traits.iter().map(|t| (t.id, &t.decl.name));
        let synonyms = pending.types.iter().map(|t| (t.id, &t.decl.name));
        let subsets = pending.subsets.iter().map(|s| (s.id, &s.decl.name));
        let newtypes = pending.newtypes.iter().map(|n| (n.id, &n.decl.name));
        let opaques = pending.opaques.iter().map(|o| (o.id, &o.decl.name));
        let iterators = pending.iterators.iter().map(|i| (i.class_id, &i.decl.name));
        let names = (datatypes.chain(classes).chain(traits).chain(synonyms))
            .chain(subsets.chain(newtypes).chain(opaques).chain(iterators))
            .map(|(id, name)| (id, (name.span, name.name.as_str())))
            .collect();
        let functions =
            (pending.functions.iter()).filter_map(|f| Some((f.id, f.decl.return_type.as_ref()?)));
        let consts = (pending.consts.iter()).filter_map(|c| Some((c.id, c.decl.ty.as_ref()?)));
        let class_fields = pending.classes.iter().map(|c| (c.id, &c.fields));
        let trait_fields = pending.traits.iter().map(|t| (t.id, &t.fields));
        let fields = (class_fields.chain(trait_fields))
            .flat_map(|(id, fields)| fields.iter().map(move |(field, _, _)| (id, field)))
            .flat_map(|(id, field)| field.names.iter().map(move |name| (id, name)))
            .filter_map(|(id, (name, ty))| Some(((id, name.name.as_str()), ty.as_ref()?)))
            .collect();
        let has_req =
            |(req, _): &ParamBounds| req.eq || req.auto_init || req.nonempty || req.no_ref;
        let with_reqs = (meta.type_param_reqs.iter())
            .filter(|(_, reqs)| reqs.iter().any(has_req))
            .map(|(id, _)| *id);
        let bounds = &ctx.program.type_param_bounds;
        let with_bounds = (meta.type_params.iter())
            .filter(|(_, params)| {
                !bounds.is_empty() && params.iter().any(|(id, _)| bounds.contains_key(id))
            })
            .map(|(id, _)| *id);
        let has_hidden_args = pending.types.iter().any(|t| !t.decl.type_params.is_empty())
            || pending
                .newtypes
                .iter()
                .any(|n| !n.decl.type_params.is_empty());
        Self {
            ctx,
            pending,
            meta,
            ghost,
            strict: with_reqs.chain(with_bounds).collect(),
            has_hidden_args,
            numeric_pretypes: (ctx.type_system_refresh
                && ctx
                    .written_types
                    .iter()
                    .any(|ty| ty.def.is_some() && deep_base_type(&ty.ty) != ty.ty))
            .then(NumericPretypes::default),
            nat_synonyms: NatSynonyms::default(),
            is_scan: false,
            may_fail: false,
            names,
            results: functions.chain(consts).collect(),
            fields,
            type_params: OnceCell::new(),
            locals: HashMap::default(),
            empty_displays: HashMap::default(),
            inference_errors: Vec::new(),
            untyped: HashSet::new(),
            inferred: HashSet::new(),
            checked_before: HashSet::new(),
            in_ghost: false,
            results_ghost: Vec::new(),
            is_first_pass: false,
            module: 0,
            errors: Vec::new(),
        }
    }

    fn declaration(&mut self, decl: &Decl<'a>) {
        match decl {
            Decl::Parents(id, written, parents) => {
                let span = self
                    .names
                    .get(id)
                    .map_or_else(Span::dummy, |(span, _)| *span);
                for (index, parent) in parents.iter().enumerate() {
                    let at = written.get(index).map_or(span, TypeExpr::span);
                    let shape = self.written_at(at, parent);
                    self.visit_type(&shape, span, false);
                }
            }
            Decl::Datatype(id) => self.datatype(*id),
            Decl::RightSide(id, span) => self.right_side(*id, *span),
            Decl::Newtype(id, base) => {
                let Some(newtype) = self.ctx.newtype(*id) else {
                    return;
                };
                if let Some(base) = base
                    && let Some(shape) = self.find(base.span(), &newtype.base)
                {
                    self.visit_type(&shape, newtype.span, false);
                }
                self.body(|check| {
                    newtype.binder.iter().for_each(|b| check.local(b));
                    check.ghost(newtype.constraint.iter());
                    check.witness(&newtype.witness);
                });
            }
            Decl::Iterator(iterator) => self.iterator(iterator),
            Decl::Field(id, field) => {
                let class = self.ctx.class_decl(*id).map(|c| &c.fields);
                let fields = class.or_else(|| self.ctx.trait_decl(*id).map(|t| &t.fields));
                for (name, ty) in &field.names {
                    let hir = fields.and_then(|f| f.iter().find(|f| f.name == name.name));
                    if let (Some(hir), Some(ty)) = (hir, ty) {
                        self.visit_written(ty.span(), &hir.ty, name.span, field.is_ghost);
                    }
                }
            }
            Decl::Const(id, written) => {
                let Some(constant) = self.ctx.const_decl(*id) else {
                    return;
                };
                let is_ghost = self.meta.ghost_consts.contains(id);
                let init = |check: &mut Self| {
                    check.within(is_ghost, |c| {
                        if let Some(value) = &constant.init {
                            c.visit_expr(value);
                            if let Some(written) = written {
                                c.expect_numeric(
                                    &c.written_at(written.span(), &constant.ty),
                                    value,
                                );
                            }
                        }
                    });
                };
                if std::iter::once(&constant.ty)
                    .chain(constant.init.iter().map(|i| &i.ty))
                    .any(|ty| self.type_may_fail(ty))
                {
                    // The type below needs the types of the variables in the value.
                    self.passes(init, true);
                } else {
                    return self.body(init);
                }
                let first = self.errors.len();
                let shape = match (written, &constant.init) {
                    (Some(ty), _) => self.written_at(ty.span(), &constant.ty),
                    (None, Some(init)) => self.infer(init),
                    (None, None) => return,
                };
                let body_errors = self.errors.split_off(first);
                self.visit_type(&shape, constant.span, is_ghost);
                self.errors.extend(body_errors);
            }
            Decl::Function(id, written) => self.function(*id, *written),
            Decl::Method(id) => self.method(*id),
        }
    }

    fn datatype(&mut self, id: DefId) {
        let Some(datatype) = self.ctx.datatype(id) else {
            return;
        };
        for ctor in &datatype.ctors {
            for field in &ctor.params {
                self.visit_written(field.span, &field.ty, field.span, field.is_ghost);
                self.body(|check| {
                    check.within(field.is_ghost, |c| {
                        field.default.iter().for_each(|d| c.visit_expr(d));
                    });
                });
            }
        }
    }

    /// The right side of a synonym or a subset type.
    fn right_side(&mut self, id: DefId, span: Span) {
        let Some(rhs) = self.meta.written.right_side(id).cloned() else {
            return;
        };
        self.visit_type(&rhs, span, false);
        let Some(declared) = self.meta.opaque_chars.get(&id).copied() else {
            return;
        };
        let name = self.names.get(&id).map_or("", |(_, name)| *name);
        let shown = self.show(&rhs);
        let viewer = Some(self.module);
        let has_no_error = !matches!(rhs.ty, Ty::Proxy(_) | Ty::Error);
        if has_no_error {
            if declared.eq && !self.supports_equality(&rhs.ty) {
                let hint = self.equality_hint(&rhs);
                self.error(span, format!("type '{name}' declared as supporting equality, but the RHS type ({shown}) might not{hint}"));
            }
            if (declared.nonempty || declared.auto_init)
                && !supports_nonempty_in_mod(self.ctx, self.meta, viewer, &rhs.ty)
            {
                self.error(span, format!("type '{name}' declared as being nonempty, but the RHS type ({shown}) may be empty"));
            } else if declared.auto_init
                && !supports_auto_init_in_mod(self.ctx, self.meta, viewer, &rhs.ty)
            {
                self.error(span, format!("type '{name}' declared as auto-initialization type, but the RHS type ({shown}) does not support auto-initialization"));
            }
            if declared.no_ref
                && !contains_no_references_in_mod(self.ctx, self.meta, viewer, &rhs.ty)
            {
                self.error(span, format!("type '{name}' declared as containing no reference types, but the RHS type ({shown}) may contain reference types"));
            }
        }
        if let Some(subset) = self.ctx.subset(id) {
            self.body(|check| {
                check.local(&subset.binder);
                check.ghost([&subset.constraint]);
                check.witness(&subset.witness);
            });
        }
    }

    fn iterator(&mut self, iterator: &PendingIterator) {
        let decl = &iterator.decl;
        let Some(class) = self.ctx.class_decl(iterator.class_id) else {
            return;
        };
        // The clauses without a name before them are not written.
        let is_written = |span: Span| span.start > decl.name.span.end;
        let move_next = self.ctx.method(iterator.move_next_id);
        let methods = [self.ctx.method(iterator.ctor_id), move_next]
            .into_iter()
            .flatten();
        let requires = methods.flat_map(|m| &m.requires).map(|c| &c.expr);
        let ensures = move_next.iter().flat_map(|m| &m.ensures).filter_map(|c| {
            let TypedExprKind::Binary { right, .. } = &c.expr.kind else {
                return None;
            };
            Some(right.as_ref())
        });
        let frames = move_next.iter().flat_map(|m| &m.modifies);
        let specs: Vec<&TypedExpr> = (requires.chain(ensures).chain(frames))
            .chain(&class.iterator_reads)
            .chain(&class.iterator_decreases)
            .filter(|e| is_written(e.span))
            .collect();
        let params: Vec<(Shape, bool, Span)> = (decl.params.iter().chain(&decl.yields))
            .filter_map(|param| {
                let name = &param.name.as_ref()?.name;
                let field = class.fields.iter().find(|f| f.name == *name)?;
                let span = param.ty.as_ref()?.span();
                let shape = self.written_at(span, &field.ty);
                Some((shape, param.is_ghost, param.span))
            })
            .collect();
        // Each parameter is also a field.
        for part in 0..2 {
            for (shape, is_ghost, span) in &params {
                self.visit_type(shape, *span, *is_ghost);
            }
            self.body(|check| check.ghost(specs.iter().copied()));
            if part == 0 {
                self.results_ghost = decl.yields.iter().map(|y| y.is_ghost).collect();
                self.body(|check| {
                    let body = class.iterator_body.iter().flatten();
                    body.for_each(|s| check.visit_stmt(s));
                });
            }
        }
    }

    fn function(&mut self, id: DefId, result: Option<&TypeExpr>) {
        let Some(function) = self.ctx.function(id) else {
            return;
        };
        if function.is_included {
            return;
        }
        let is_ghost = self.meta.is_fn_ghost(id);
        self.params(&function.params, is_ghost);
        if let Some(result) = result {
            self.visit_written(result.span(), &function.return_ty, function.span, is_ghost);
        }
        self.body(|check| {
            function.params.iter().for_each(|p| check.local(p));
            if let (Some(var), Some(result)) = (&function.return_var, result)
                && !check.is_scan
            {
                let shape = check.written_at(result.span(), &var.ty);
                check.locals.insert(var.id, shape);
            }
            check.ghost(function.requires.iter().map(|c| &c.expr));
            check.ghost(function.reads.iter());
            check.ghost(function.ensures.iter().map(|c| &c.expr));
            check.decreases(&function.decreases);
            // Dafny does not check the body of the `by method`.
            check.within(is_ghost, |c| {
                if let Some(body) = &function.body {
                    c.visit_expr(body);
                    if let Some(result) = result {
                        c.expect_numeric(&c.written_at(result.span(), &function.return_ty), body);
                    }
                }
            });
        });
    }

    fn method(&mut self, id: DefId) {
        let Some(method) = self.ctx.method(id) else {
            return;
        };
        if method.is_included {
            return;
        }
        let is_ghost = self.meta.is_method_ghost(method);
        self.params(&method.params, is_ghost);
        self.params(&method.returns, is_ghost);
        self.results_ghost = method.returns.iter().map(|r| r.is_ghost).collect();
        self.body(|check| {
            let vars = method.params.iter().chain(&method.returns);
            vars.for_each(|p| check.local(p));
            check.ghost(method.requires.iter().map(|c| &c.expr));
            check.ghost(method.modifies.iter());
            check.ghost(method.ensures.iter().map(|c| &c.expr));
            check.decreases(&method.decreases);
            check.within(is_ghost, |c| {
                method.body.iter().flatten().for_each(|s| c.visit_stmt(s));
            });
        });
    }

    fn params(&mut self, params: &[VarDeclHir], is_ghost: bool) {
        for param in params {
            let is_ghost = is_ghost || param.is_ghost;
            self.visit_written(param.span, &param.ty, param.span, is_ghost);
            self.body(|check| {
                check.within(is_ghost, |c| {
                    if let Some(value) = &param.default {
                        if c.is_first_pass && c.numeric_pretypes.is_some() {
                            for p in params {
                                c.local(p);
                            }
                        }
                        c.visit_expr(value);
                        c.expect_numeric(&c.written_at(param.span, &param.ty), value);
                    }
                });
            });
        }
    }

    fn decreases(&mut self, decreases: &[TypedDecreases]) {
        self.within(true, |check| {
            for d in decreases {
                check.visit_decreases(d);
            }
        });
    }

    fn witness(&mut self, witness: &TypedWitness) {
        let is_ghost = matches!(witness, TypedWitness::Ghost(_));
        self.within(is_ghost, |check| {
            witness.expr().into_iter().for_each(|w| check.visit_expr(w));
        });
    }

    fn ghost<'e>(&mut self, exprs: impl IntoIterator<Item = &'e TypedExpr>) {
        self.within(true, |check| {
            exprs.into_iter().for_each(|e| check.visit_expr(e));
        });
    }

    /// Visits a part of the program that is ghost if `is_ghost`, or if what contains it is ghost.
    fn within(&mut self, is_ghost: bool, visit: impl FnOnce(&mut Self)) {
        let before = self.in_ghost;
        self.in_ghost |= is_ghost;
        visit(self);
        self.in_ghost = before;
    }

    /// Checks a body. Most bodies have nothing that can have an error.
    fn body(&mut self, visit: impl Fn(&mut Self)) {
        self.may_fail = self.has_hidden_args;
        if !self.may_fail {
            self.is_scan = true;
            visit(self);
            self.is_scan = false;
        }
        if self.may_fail || self.numeric_pretypes.is_some() {
            self.passes(visit, self.may_fail);
        }
    }

    /// Goes through a body two times: first for the types of the variables, then for the errors.
    fn passes(&mut self, visit: impl Fn(&mut Self), check_types: bool) {
        self.is_first_pass = true;
        visit(self);
        if let Some(pretypes) = self.numeric_pretypes.as_mut() {
            std::mem::take(pretypes).finish(&mut self.nat_synonyms);
        }
        self.is_first_pass = false;
        if check_types {
            visit(self);
        }
    }

    fn error(&mut self, span: Span, message: String) {
        self.errors.push(TypeArgError {
            module: self.module,
            span,
            message,
        });
    }

    /// Whether `visit_type` can find an error in a shape for `ty`.
    fn type_may_fail(&self, ty: &Ty) -> bool {
        let any = |args: &[Ty]| args.iter().any(|arg| self.type_may_fail(arg));
        self.has_hidden_args
            || match ty {
                Ty::Datatype { id, args, .. }
                | Ty::Subset { id, args, .. }
                | Ty::Opaque { id, args, .. }
                | Ty::Class { id, args, .. }
                | Ty::Trait { id, args, .. } => self.strict.contains(id) || any(args),
                Ty::Newtype { .. } => false,
                Ty::Set(elem) | Ty::ISet(elem) | Ty::MultiSet(elem) => {
                    !self.supports_equality(elem) || self.type_may_fail(elem)
                }
                Ty::Map(key, value) | Ty::IMap(key, value) => {
                    !self.supports_equality(key)
                        || self.type_may_fail(key)
                        || self.type_may_fail(value)
                }
                _ => {
                    let mut may_fail = false;
                    ty.for_each_child(&mut |child| may_fail |= self.type_may_fail(child));
                    may_fail
                }
            }
    }

    /// Whether a call of `callee` can have an error at its type arguments.
    fn call_may_fail(&self, callee: DefId, type_args: &[Ty]) -> bool {
        self.strict.contains(&callee) || type_args.iter().any(|ty| self.type_may_fail(ty))
    }

    /// `C<int>.F()` has type arguments that are not in the call.
    fn receiver_may_fail(
        &self,
        receiver: Option<&TypedExpr>,
        owner: Option<DefId>,
        is_static: bool,
    ) -> bool {
        let is_generic = |id| {
            self.meta
                .type_params
                .get(&id)
                .is_some_and(|p| !p.is_empty())
        };
        is_static
            && receiver.map_or_else(
                || owner.is_some_and(is_generic),
                |receiver| self.type_may_fail(&receiver.ty),
            )
    }

    fn scan_stmt(&mut self, stmt: &TypedStmt) {
        if let TypedStmtKind::MethodCall {
            method,
            type_args,
            receiver,
            ..
        } = &stmt.kind
            && let Some(method) = self.ctx.method(*method)
        {
            self.may_fail |= self.call_may_fail(method.id, type_args)
                || self.receiver_may_fail(
                    receiver.as_ref(),
                    method.enclosing_datatype,
                    method.is_static,
                );
        }
        if !self.may_fail {
            walk_stmt(self, stmt);
        }
    }

    fn scan_expr(&mut self, expr: &TypedExpr) {
        self.may_fail |= match &expr.kind {
            TypedExprKind::Binary { op, left, right } => {
                needs_equality(*op)
                    && [left, right]
                        .iter()
                        .any(|operand| !self.supports_equality(&operand.ty))
            }
            TypedExprKind::ChainedRel { first, ops } => {
                ops.iter().any(|(op, _)| needs_equality(*op))
                    && (ops.iter().map(|(_, operand)| operand))
                        .chain([&**first])
                        .any(|operand| !self.supports_equality(&operand.ty))
            }
            TypedExprKind::FunctionCall {
                func,
                type_args,
                receiver,
                ..
            } => self.ctx.function(*func).is_some_and(|function| {
                let (receiver, owner) = (receiver.as_deref(), function.enclosing_datatype);
                self.call_may_fail(*func, type_args)
                    || self.receiver_may_fail(receiver, owner, function.is_static)
            }),
            TypedExprKind::ConstRef(id, _, None, _) => {
                let owner = self.ctx.const_decl(*id).and_then(|c| c.enclosing_type);
                self.receiver_may_fail(None, owner, true)
            }
            TypedExprKind::DatatypeUpdate {
                receiver, updates, ..
            } => {
                let mut values = updates.iter().map(|(_, value)| value);
                self.type_may_fail(&expr.ty)
                    || self.type_may_fail(&receiver.ty)
                    || values.any(|value| self.type_may_fail(&value.ty))
            }
            TypedExprKind::NewObject { ctor_id, .. } => {
                let ctor = ctor_id.and_then(|id| self.ctx.method(id));
                ctor.is_some_and(|ctor| !ctor.type_params.is_empty())
                    || self.type_may_fail(&expr.ty)
            }
            TypedExprKind::DatatypeCtor { .. }
            | TypedExprKind::MultiSetFrom(_)
            | TypedExprKind::Tuple(_)
            | TypedExprKind::SetDisplay { .. }
            | TypedExprKind::MultiSetDisplay(_)
            | TypedExprKind::MapDisplay { .. }
            | TypedExprKind::SeqComprehension { .. }
            | TypedExprKind::NewArray { .. } => self.type_may_fail(&expr.ty),
            _ => false,
        };
        if !self.may_fail {
            walk_expr(self, expr);
        }
    }

    /// Checks the type that is written in `span`.
    fn visit_written(&mut self, span: Span, ty: &Ty, at: Span, in_ghost: bool) {
        if self.type_may_fail(ty) {
            let shape = self.written_at(span, ty);
            self.visit_type(&shape, at, in_ghost);
        }
    }

    fn visit_type(&mut self, shape: &Shape, at: Span, in_ghost: bool) {
        if self.is_first_pass {
            return;
        }
        if let Some((id, name)) = &shape.def {
            let name = (self.names.get(id)).map_or(name.as_str(), |(_, name)| *name);
            self.instantiate(shape.origin, "type", name, *id, &shape.args, in_ghost);
            return;
        }
        let collection = match &shape.ty {
            Ty::Set(_) => Some("set argument"),
            Ty::ISet(_) => Some("iset argument"),
            Ty::MultiSet(_) => Some("multiset argument"),
            Ty::Map(..) => Some("map domain"),
            Ty::IMap(..) => Some("imap domain"),
            _ => None,
        };
        if let (Some(kind), Some(elem)) = (collection, shape.args.first())
            && !in_ghost
            && !self.supports_equality(&elem.ty)
        {
            let hint = self.equality_hint(elem);
            let shown = self.show(elem);
            self.error(
                at,
                format!("{kind} type must support equality (got {shown}){hint}"),
            );
        }
        let at = match &shape.ty {
            Ty::Tuple(_) | Ty::Arrow { .. } | Ty::Array { .. } => shape.origin,
            _ => at,
        };
        for arg in &shape.args {
            self.visit_type(arg, at, in_ghost);
        }
    }

    fn visit_type_of(&mut self, expr: &TypedExpr, at: Span) {
        if !self.is_first_pass {
            let shape = self.infer(expr);
            self.visit_type(&shape, at, self.in_ghost);
        }
    }

    /// Checks the arguments for the type parameters of `id`, which is a `kind` with this name.
    fn instantiate(
        &mut self,
        at: Span,
        kind: &str,
        name: &str,
        id: DefId,
        args: &[Shape],
        in_ghost: bool,
    ) {
        if self.is_first_pass {
            return;
        }
        let meta = self.meta;
        let reqs = meta.type_param_reqs.get(&id).map_or(&[][..], Vec::as_slice);
        let params = meta.type_params.get(&id).map_or(&[][..], Vec::as_slice);
        let types: Vec<(u32, Ty)> = (params.iter().map(|(param, _)| *param))
            .zip(args.iter().map(|arg| arg.ty.clone()))
            .collect();
        for (i, arg) in args.iter().enumerate() {
            let index = if args.len() == 1 {
                String::new()
            } else {
                format!(" {i}")
            };
            let is_known = !matches!(arg.ty, Ty::Proxy(_) | Ty::Error);
            let param = params.get(i).filter(|_| is_known);
            if let (Some((_, param)), Some((req, _))) = (param, reqs.get(i))
                && let Some((needed, hint)) = self.unmet(*req, arg, in_ghost)
            {
                let shown = self.show(arg);
                self.error(at, format!("type parameter{index} ({param}) passed to {kind} {name} must {needed} (got {shown}){hint}"));
            }
            self.visit_type(arg, at, in_ghost);
            let Some((param_id, param)) = param else {
                continue;
            };
            for bound in self
                .ctx
                .program
                .type_param_bounds
                .get(param_id)
                .into_iter()
                .flatten()
            {
                let bound = bound.substitute_params(&types);
                if self.meets_bound(&arg.ty, &bound) {
                    continue;
                }
                let bound = Shape::inferred(&bound, &|_| at).display();
                let shown = self.show(arg);
                self.error(at, format!("type parameter{index} ('{param}') passed to {kind} '{name}' must meet type bound '{bound}' (got '{shown}')"));
            }
        }
    }

    /// Checks that the types of the operands of `op` support equality.
    fn compared(&mut self, op: BinOp, left: &TypedExpr, right: &TypedExpr) {
        if self.is_first_pass || self.in_ghost || !needs_equality(op) {
            return;
        }
        let is_sequence =
            |operand: &TypedExpr| matches!(operand.ty.unwrap_newtype_and_subset_base(), Ty::Seq(_));
        let is_trait =
            |operand: &TypedExpr| matches!(operand.ty.unwrap_subset_base(), Ty::Trait { .. });
        let supports = |operand: &TypedExpr| self.supports_equality(&operand.ty);
        let (wrong, kind) = if matches!(op, BinOp::Eq | BinOp::Neq) {
            let is_strict = is_trait(left) || is_trait(right);
            if !is_strict
                && [left, right]
                    .iter()
                    .any(|value| self.can_compare_with(value))
            {
                return;
            }
            let can_compare = |operand: &&&TypedExpr| {
                supports(operand) || !is_strict && self.supports_equality_partially(&operand.ty)
            };
            (
                [left, right]
                    .iter()
                    .find(|operand| !can_compare(operand))
                    .copied(),
                "types",
            )
        } else if !is_sequence(right) {
            return;
        } else if !supports(right) {
            (Some(right), "sequence types")
        } else if supports(left) {
            return;
        } else {
            (
                Some(left),
                if op == BinOp::NotIn {
                    "types"
                } else {
                    "sequence types"
                },
            )
        };
        let Some(wrong) = wrong else {
            return;
        };
        let mut shape = self.infer(wrong);
        while (shape.def.as_ref()).is_none_or(|(id, _)| self.reveals_definition(*id))
            && let Some(right_side) = self.meta.written.expand_one(&shape)
        {
            shape = right_side;
        }
        if let Ty::Arrow { kind, .. } = &mut shape.ty {
            *kind = ArrowKind::Total;
        }
        let is_revealed = (shape.def.as_ref()).is_none_or(|(id, _)| self.reveals_definition(*id));
        let hint = if is_revealed {
            self.equality_hint(&shape)
        } else {
            String::new()
        };
        let shown = self.show(&shape);
        let at = Span {
            start: self.operand_start(wrong),
            ..wrong.span
        };
        let op = operator_text(op);
        let message = format!(
            "{op} can only be applied to expressions of {kind} that support equality (got {shown}){hint}"
        );
        // The guard of `if x :| P(x)` is in the program two times.
        if (self.errors.iter()).all(|error| error.span != at || error.message != message) {
            self.error(at, message);
        }
    }

    /// Where Dafny gives an error for the operand `expr`: the bracket, the parenthesis of a call, or
    /// the name of a member.
    fn operand_start(&self, expr: &TypedExpr) -> u32 {
        let from_end = |name: &str| {
            let length = u32::try_from(name.len()).unwrap_or_default();
            expr.span.end.saturating_sub(length)
        };
        match &expr.kind {
            TypedExprKind::Index { receiver, .. }
            | TypedExprKind::IndexUpdate { receiver, .. }
            | TypedExprKind::Slice { receiver, .. } => receiver.span.end,
            TypedExprKind::Apply { callee, .. } => callee.span.end,
            TypedExprKind::FieldRead { .. } | TypedExprKind::DatatypeDestructor { .. } => {
                (self.ctx.member_tokens.get(&expr.span)).map_or_else(
                    || match &expr.kind {
                        TypedExprKind::DatatypeDestructor { field_name, .. } => {
                            from_end(field_name)
                        }
                        TypedExprKind::FieldRead { field, .. } => from_end(field),
                        _ => expr.span.start,
                    },
                    |token| token.start,
                )
            }
            TypedExprKind::DatatypeCtor { args, .. } => (args.first())
                .filter(|arg| !arg.is_default_argument(expr.span))
                .map_or(expr.span.start, |arg| arg.span.start.saturating_sub(1)),
            // The operator is in the middle between its operands.
            TypedExprKind::Binary { left, right, .. } => {
                let gap = right.span.start.saturating_sub(left.span.end);
                left.span.end.saturating_add(gap.saturating_sub(1) / 2)
            }
            _ => super::frames::position(self.ctx, expr).start,
        }
    }

    /// Whether this module can see the definition of the type `id`, and not only its name.
    fn reveals_definition(&self, id: DefId) -> bool {
        let Some((span, name)) = self.names.get(&id) else {
            return true;
        };
        let owner = self.pending.module_spans.module_at(*span);
        let exports = self
            .ctx
            .modules
            .get(owner)
            .map_or(&[][..], |module| &module.exports);
        let names_type = |item: &ExportItem| matches!(item.path.as_slice(), [only] if only.name == *name || only.name == "*");
        owner == self.module
            || exports.is_empty()
            || exports
                .iter()
                .any(|export| export.reveals.iter().any(names_type))
    }

    /// Whether each value can be compared with `value`, such as `[]` or a constructor without
    /// arguments.
    fn can_compare_with(&self, value: &TypedExpr) -> bool {
        if self.supports_equality(&value.ty) {
            return true;
        }
        match &value.kind {
            TypedExprKind::Null => true,
            TypedExprKind::SeqDisplay(elems)
            | TypedExprKind::MultiSetDisplay(elems)
            | TypedExprKind::SetDisplay { elems, .. } => elems.is_empty(),
            TypedExprKind::MapDisplay { entries, .. } => entries.is_empty(),
            TypedExprKind::DatatypeCtor {
                datatype,
                ctor_idx,
                args,
                ..
            } => self.ctx.datatype(*datatype).is_some_and(|datatype| {
                datatype.ctors.iter().all(|ctor| !ctor.is_ghost)
                    && (datatype.ctors.get(*ctor_idx))
                        .is_some_and(|ctor| ctor.params.iter().all(|param| !param.is_ghost))
                    && args.iter().all(|arg| self.can_compare_with(arg))
            }),
            _ => false,
        }
    }

    /// Whether `==` is allowed in compiled code for a datatype with ghost constructors.
    fn supports_equality_partially(&self, ty: &Ty) -> bool {
        let is_visible = match ty.unwrap_subset_base() {
            Ty::Datatype { id, .. } => self.ctx.module_reveals_datatype(self.module, *id),
            _ => false,
        };
        is_visible && supports_equality_operator(self.ctx, self.meta, ty)
    }

    fn supports_equality(&self, ty: &Ty) -> bool {
        let is_excluded = |ty: &Ty| match ty {
            Ty::Datatype { id, .. } | Ty::Newtype { id, .. } => {
                !self.ctx.module_reveals_datatype(self.module, *id)
            }
            Ty::Trait { id, .. } => !self.meta.datatype_rules.is_reference_trait(*id),
            _ => false,
        };
        supports_equality_except(self.meta, &is_excluded, ty)
    }

    /// The first characteristic that `arg` does not have, and a hint.
    fn unmet(
        &self,
        req: TypeCharReq,
        arg: &Shape,
        in_ghost: bool,
    ) -> Option<(&'static str, String)> {
        let (ctx, meta, viewer) = (self.ctx, self.meta, Some(self.module));
        if req.eq && !in_ghost && !self.supports_equality(&arg.ty) {
            return Some(("support equality", self.equality_hint(arg)));
        }
        let has_default = if in_ghost {
            supports_nonempty_in_mod
        } else {
            supports_auto_init_in_mod
        };
        let (needed, suffix, meaning) = if req.auto_init && !has_default(ctx, meta, viewer, &arg.ty)
        {
            let meaning = "a type that supports auto-initialization";
            ("support auto-initialization", "(0)", meaning)
        } else if req.nonempty && !supports_nonempty_in_mod(ctx, meta, viewer, &arg.ty) {
            ("be nonempty", "(00)", "a nonempty type")
        } else if req.no_ref && !contains_no_references_in_mod(ctx, meta, viewer, &arg.ty) {
            let meaning = "a type that contains no references";
            ("contain no references", "(!new)", meaning)
        } else {
            return None;
        };
        let hint = self.declaration_hint(arg, suffix, meaning);
        Some((needed, hint.unwrap_or_default()))
    }

    /// Tells how to declare a type parameter or an abstract type.
    fn declaration_hint(&self, shape: &Shape, suffix: &str, meaning: &str) -> Option<String> {
        let (kind, span, name) = match &shape.ty {
            Ty::TypeParam { id, name } if shape.def.is_none() => {
                let name = self.meta.unwritten_params.get(id).unwrap_or(name);
                (
                    "type parameter",
                    *self.type_param_spans().get(id)?,
                    name.as_str(),
                )
            }
            // Dafny has no hint for a type whose definition an export set hides.
            Ty::Opaque { id, .. }
                if shape.def.as_ref().is_some_and(|(def, _)| def == id)
                    && self.pending.opaques.iter().any(|o| o.id == *id) =>
            {
                let (span, name) = self.names.get(id)?;
                ("abstract type", *span, *name)
            }
            _ => return None,
        };
        let line = self.ctx.line(span)?;
        Some(format!(
            " (perhaps try declaring {kind} '{name}' on line {line} as '{name}{suffix}', which says it can only be instantiated with {meaning})"
        ))
    }

    /// The text of a type in a message.
    fn show(&self, shape: &Shape) -> Ty {
        let names: Vec<(u32, Ty)> = (self.meta.unwritten_params.iter())
            .map(|(id, name)| {
                let (id, name) = (*id, name.clone());
                (id, Ty::TypeParam { id, name })
            })
            .collect();
        let shown = shape.display();
        if names.is_empty() {
            shown
        } else {
            shown.substitute_params(&names)
        }
    }

    fn equality_hint(&self, shape: &Shape) -> String {
        const MEANING: &str = "a type that supports equality";
        if let Some(hint) = self.declaration_hint(shape, "(==)", MEANING) {
            return hint;
        }
        let part = match shape.ty.unwrap_newtype_and_subset_base() {
            Ty::Seq(_) => shape.args.first(),
            Ty::Map(..) | Ty::IMap(..) => shape.args.get(1),
            Ty::Tuple(_) => {
                let part = shape
                    .args
                    .iter()
                    .find(|arg| !self.supports_equality(&arg.ty));
                return part.map_or_default(|arg| self.equality_hint(arg));
            }
            Ty::Datatype { id, .. } => match self.meta.datatype_rules.equality(*id) {
                Some(EqualitySupport::IfArgs(needed)) => {
                    let args = needed.iter().zip(&shape.args);
                    return args
                        .filter(|(needed, arg)| **needed && !self.supports_equality(&arg.ty))
                        .map(|(_, arg)| self.equality_hint(arg))
                        .find(|hint| !hint.is_empty())
                        .unwrap_or_default();
                }
                _ => None,
            },
            _ => None,
        };
        part.map_or_default(|p| self.equality_hint(p))
    }

    /// The bounds that the new type system checks when it infers types. There, a reference type
    /// and its non-null type are the same.
    fn inferred_bounds(
        &mut self,
        places: &[Option<Span>],
        callee: DefId,
        args: &[Shape],
        is_written: bool,
    ) {
        if self.is_first_pass || !self.ctx.type_system_refresh {
            return;
        }
        let meta = self.meta;
        let params = meta.type_params.get(&callee).map_or(&[][..], Vec::as_slice);
        let types: Vec<(u32, Ty)> = (params.iter().map(|(param, _)| *param))
            .zip(args.iter().map(|arg| arg.ty.clone()))
            .collect();
        for ((param_id, param), arg) in params.iter().zip(args) {
            let bounds = self.ctx.program.type_param_bounds.get(param_id);
            for bound in bounds.into_iter().flatten() {
                let bound = bound.substitute_params(&types);
                let is_met = match &bound {
                    // Other arguments of the same trait are an error of the argument.
                    Ty::Trait { id, .. } if self.has_parent(&arg.ty, *id, &|_| true) => true,
                    bound => self.meets_bound(&arg.ty, &nullable(bound.unwrap_subset_base())),
                };
                if is_met {
                    continue;
                }
                let shown = if is_written {
                    self.show(arg)
                } else {
                    match nullable(arg.ty.unwrap_subset_base()) {
                        Ty::Nat => Ty::Int,
                        ty => ty,
                    }
                };
                let bound = Shape::inferred(&bound, &|_| Span::dummy()).display();
                for span in places.iter().flatten() {
                    self.inference_errors.push(TypeArgError {
                        module: self.module,
                        span: *span,
                        message: format!("actual type argument '{shown}' for formal type parameter '{param}' must satisfy the type bound '{bound}'"),
                    });
                }
            }
        }
    }

    fn meets_bound(&self, ty: &Ty, bound: &Ty) -> bool {
        match (ty.unwrap_subset_base(), bound.unwrap_subset_base()) {
            (Ty::TypeParam { id, .. }, bound) => {
                let bounds = self.ctx.program.type_param_bounds.get(id);
                bounds
                    .into_iter()
                    .flatten()
                    .any(|b| self.meets_bound(b, bound))
            }
            (Ty::Proxy(_) | Ty::Error, _) => true,
            (
                ty,
                Ty::Trait {
                    id, args, nullable, ..
                },
            ) => {
                let program = &self.ctx.program;
                let is_nullable = matches!(
                    ty,
                    Ty::Class { nullable: true, .. } | Ty::Trait { nullable: true, .. }
                );
                (!is_nullable || *nullable)
                    && self.has_parent(ty, *id, &|parent_args| {
                        let mut pairs = parent_args.iter().zip(args);
                        pairs.all(|(a, b)| is_assignable_subtype(program, a, b))
                    })
            }
            (ty, Ty::Object { nullable: bound }) => match ty {
                Ty::Class { nullable, .. }
                | Ty::Array { nullable, .. }
                | Ty::Object { nullable } => !nullable || *bound,
                Ty::Trait { id, nullable, .. } => {
                    self.meta.datatype_rules.is_reference_trait(*id) && (!nullable || *bound)
                }
                _ => false,
            },
            _ => true,
        }
    }

    /// Whether `ty` is the trait `target`, or a type below it, with arguments that `accepts`.
    fn has_parent(&self, ty: &Ty, target: DefId, accepts: &dyn Fn(&[Ty]) -> bool) -> bool {
        let ctx = self.ctx;
        let mut seen = HashSet::new();
        let mut work = vec![ty.clone()];
        while let Some(ty) = work.pop() {
            let (id, args, parents) = match &ty {
                Ty::Trait { id, args, .. } => {
                    (*id, &args[..], ctx.trait_decl(*id).map(|t| &t.extends))
                }
                Ty::Class { id, args, .. } => {
                    (*id, &args[..], ctx.class_decl(*id).map(|c| &c.extends))
                }
                Ty::Datatype { id, args, .. } => {
                    (*id, &args[..], ctx.datatype(*id).map(|d| &d.extends))
                }
                Ty::Opaque { id, args, .. } => {
                    (*id, &args[..], ctx.opaque(*id).map(|o| &o.extends))
                }
                Ty::Newtype { id, .. } => (*id, &[][..], ctx.newtype(*id).map(|n| &n.extends)),
                _ => continue,
            };
            if id == target && accepts(args) {
                return true;
            }
            if seen.insert((id, args.to_vec())) {
                let params = self.meta.type_params.get(&id).into_iter().flatten();
                let mapping: Vec<(u32, Ty)> =
                    (params.map(|(id, _)| *id).zip(args.iter().cloned())).collect();
                let parents = parents.into_iter().flatten();
                work.extend(parents.map(|p| p.substitute_params(&mapping)));
            }
        }
        false
    }

    /// The name of each type parameter in its declaration.
    fn type_param_spans(&self) -> &HashMap<u32, Span> {
        self.type_params.get_or_init(|| {
            let pending = self.pending;
            let mut found = HashMap::default();
            let mut add = |ids: &std::collections::HashMap<String, u32>, params: &[TypeParam]| {
                for param in params {
                    if let Some(id) = ids.get(&param.name.name) {
                        found.insert(*id, param.name.span);
                    }
                }
            };
            for d in &pending.datatypes {
                add(&d.type_param_map, &d.decl.type_params);
            }
            for c in &pending.classes {
                add(&c.type_param_map, &c.decl.type_params);
            }
            for t in &pending.traits {
                add(&t.type_param_map, &t.decl.type_params);
            }
            for n in &pending.newtypes {
                add(&n.type_param_map, &n.decl.type_params);
            }
            for s in &pending.subsets {
                add(&s.type_param_map, &s.decl.type_params);
            }
            for o in &pending.opaques {
                add(&o.type_param_map, &o.decl.type_params);
            }
            for i in &pending.iterators {
                add(&i.type_param_map, &i.decl.type_params);
            }
            for f in &pending.functions {
                add(&f.type_param_map, &f.decl.type_params);
            }
            for m in &pending.methods {
                add(&m.type_param_map, &m.decl.type_params);
            }
            for t in &pending.types {
                let types = &self.ctx.modules[t.mod_idx].types;
                if let Some(TypeDef::Synonym { params, .. }) = types.get(&t.decl.name.name) {
                    let written = t.decl.type_params.iter().map(|p| p.name.span);
                    found.extend(params.iter().map(|p| p.id).zip(written));
                }
            }
            // The other type parameters come from types without their arguments.
            let functions = pending.functions.iter().map(|f| (f.id, f.decl.span));
            let methods = pending.methods.iter().map(|m| (m.id, m.decl.span));
            let types = self.names.iter().map(|(id, (span, _))| (*id, *span));
            for (id, span) in functions.chain(methods).chain(types) {
                for (param, _) in self.meta.type_params.get(&id).into_iter().flatten() {
                    found.entry(*param).or_insert(span);
                }
            }
            found
        })
    }

    /// The type that is written in `span`, or `ty` if there is none.
    fn written_at(&self, span: Span, ty: &Ty) -> Shape {
        (self.find(span, ty)).unwrap_or_else(|| self.unwritten(ty, span))
    }

    fn find(&self, span: Span, ty: &Ty) -> Option<Shape> {
        let mut shape = self.meta.written.find(span, ty)?;
        self.fill(&mut shape, None);
        Some(shape)
    }

    /// Replaces the arguments that are not written: with those of `from`, or with a type that has
    /// the position of what contains it.
    fn fill(&self, shape: &mut Shape, from: Option<&Shape>) {
        let from = from.map(|from| {
            if from.def.as_ref().map(|(id, _)| id) == shape.def.as_ref().map(|(id, _)| id) {
                from.clone()
            } else {
                self.meta.written.expand(from)
            }
        });
        for (index, arg) in shape.args.iter_mut().enumerate() {
            let from = from.as_ref().and_then(|from| from.args.get(index));
            let from = from.filter(|from| from.ty == arg.ty);
            if arg.origin != Span::dummy() {
                self.fill(arg, from);
            } else if let Some(from) = from {
                *arg = from.clone();
            } else {
                *arg = self.unwritten(&arg.ty, shape.origin);
            }
        }
    }

    fn unwritten(&self, ty: &Ty, at: Span) -> Shape {
        Shape::inferred(ty, &|id| {
            let declared = id.and_then(|id| self.names.get(&id));
            declared
                .filter(|_| self.ctx.type_system_refresh)
                .map_or(at, |(span, _)| *span)
        })
    }

    fn expect_numeric(&mut self, shape: &Shape, value: &TypedExpr) {
        if self.is_first_pass
            && let Some(pretypes) = self.numeric_pretypes.as_mut()
        {
            if NumericPretypes::applies(&value.ty) {
                pretypes.expect(NumericHead::from_shape(shape), value);
            } else if let TypedExprKind::Local(id, _) = value.kind
                && pretypes.is_binder(id)
                && !self.nat_synonyms.binders.contains_key(&id)
                && deep_base_type(&shape.ty) == value.ty
            {
                self.nat_synonyms
                    .binders
                    .insert(id, self.meta.written.binder_type(shape));
                self.locals.insert(id, shape.clone());
            }
        }
    }

    /// A key, element or arrow parameter can constrain an implicit binder
    /// before the type of another formal argument that uses the same binder.
    fn component_bound(&mut self, expr: &TypedExpr) {
        let ctx = self.ctx;
        let constrained = |key: &TypedExpr| {
            NumericPretypes::applies(&key.ty)
                || matches!(key.kind, TypedExprKind::Local(id, _) if ctx.open_vars.contains_key(&id))
        };
        let (key, collection) = match &expr.kind {
            TypedExprKind::Apply { callee, args, .. } if args.iter().any(constrained) => {
                let arrow = self.components(callee);
                for (arg, param) in args.iter().zip(&arrow.args) {
                    if constrained(arg) {
                        self.expect_numeric(param, arg);
                    }
                }
                return;
            }
            TypedExprKind::Binary {
                op: BinOp::In | BinOp::NotIn,
                left,
                right,
            } => (&**left, &**right),
            TypedExprKind::Index { receiver, indices }
                if matches!(
                    receiver.ty.unwrap_subset_base(),
                    Ty::Map(..) | Ty::IMap(..) | Ty::MultiSet(_)
                ) && indices.len() == 1 =>
            {
                (&indices[0], &**receiver)
            }
            _ => return,
        };
        if constrained(key)
            && let Some(element) = self.element(collection, 0)
        {
            self.expect_numeric(&element, key);
        }
    }

    fn local(&mut self, var: &VarDeclHir) {
        if self.is_first_pass && !self.is_scan {
            if self.numeric_pretypes.is_some() && NumericPretypes::applies(&var.ty) {
                let head = self
                    .find(var.span, &var.ty)
                    .as_ref()
                    .map(NumericHead::from_shape);
                if let Some(pretypes) = self.numeric_pretypes.as_mut() {
                    pretypes.declare(var.id, head);
                }
            }
            if self.locals.contains_key(&var.id) {
                return;
            }
            let written = self.find(var.span, &var.ty);
            if written.is_none() {
                self.untyped.insert(var.id);
            }
            let shape = written.unwrap_or_else(|| self.unwritten(&var.ty, var.span));
            self.locals.insert(var.id, shape);
        }
    }

    fn check_var(&mut self, var: &VarDeclHir, is_ghost: bool) {
        self.local(var);
        // The compiler-made variables have names that a program cannot have.
        if !self.is_first_pass
            && !var.name.starts_with('_')
            && !self.checked_before.contains(&var.id)
            && let Some(shape) = self.locals.get(&var.id).cloned()
        {
            self.visit_type(&shape, var.span, self.in_ghost || is_ghost);
        }
    }

    /// Gives a variable the type of its value, for the parts that are not written.
    fn local_from(&mut self, id: LocalId, value: Shape) {
        if !self.is_first_pass {
            return;
        }
        let Some(mut shape) = self.locals.get(&id).cloned() else {
            return;
        };
        if self.untyped.contains(&id) {
            if let Some(value) = value.fit(&shape.ty) {
                self.untyped.remove(&id);
                self.locals.insert(id, value);
            }
        } else if let Some(written) = self.meta.written.find(shape.origin, &shape.ty) {
            shape.args = written.args;
            self.fill(&mut shape, Some(&value));
            self.locals.insert(id, shape);
        }
    }

    /// Gives a variable that an assignment changes the type of `value`.
    fn assigned(&mut self, id: LocalId, value: &TypedExpr) {
        if self.is_first_pass {
            if let Some(pretypes) = self.numeric_pretypes.as_mut() {
                pretypes.assign(id, value);
            }
            let is_new = self.untyped.contains(&id);
            self.local_from(id, self.infer(value));
            if is_new && !self.untyped.contains(&id) {
                self.inferred.insert(id);
            }
        }
    }

    /// Finds the types of variables from `x == e` and `x in e`.
    fn constrain(&mut self, predicate: &TypedExpr) {
        if !self.is_first_pass {
            return;
        }
        let TypedExprKind::Binary { op, left, right } = &predicate.kind else {
            return;
        };
        match op {
            BinOp::And => {
                self.constrain(left);
                self.constrain(right);
            }
            BinOp::Eq => {
                for (var, value) in [(left, right), (right, left)] {
                    if let TypedExprKind::Local(id, _) = &var.kind
                        && self.untyped.contains(id)
                    {
                        self.local_from(*id, self.declared(&self.infer(value)));
                    }
                }
            }
            BinOp::In => {
                if let TypedExprKind::Local(id, _) = &left.kind
                    && self.untyped.contains(id)
                    && let Some(element) = self.element(right, 0)
                {
                    self.local_from(*id, self.declared(&element));
                }
            }
            _ => {}
        }
    }

    /// Gives the variables of `pattern` the types that they have in `shape`.
    fn bind_pattern(&mut self, pattern: &TypedPattern, shape: Option<&Shape>) {
        if !self.is_first_pass {
            return;
        }
        match pattern {
            TypedPattern::Var(var) => {
                self.local(var);
                if let Some(shape) = shape {
                    self.local_from(var.id, self.declared(shape));
                }
            }
            TypedPattern::Ctor {
                datatype,
                ctor_idx,
                args,
                ..
            } => {
                let shape = shape.map(|s| self.meta.written.expand(s));
                let shape = shape.filter(|s| s.def.as_ref().is_some_and(|(id, _)| id == datatype));
                let decl = self.ctx.datatype(*datatype);
                let mapping: Vec<(u32, Shape)> = (decl.into_iter())
                    .flat_map(|d| d.type_params.iter().map(|p| p.id))
                    .zip(shape.into_iter().flat_map(|s| s.args))
                    .collect();
                let fields = decl.and_then(|d| d.ctors.get(*ctor_idx)).map(|c| &c.params);
                for (index, arg) in args.iter().enumerate() {
                    let field = fields.and_then(|f| f.get(index));
                    let shape = field.map(|f| {
                        let shape = self.written_at(f.span, &f.ty);
                        shape.substitute(&mapping)
                    });
                    self.bind_pattern(arg, shape.as_ref());
                }
            }
            TypedPattern::Tuple { elems, .. } => {
                let shape = shape.map(|s| self.meta.written.expand(s));
                for (index, elem) in elems.iter().enumerate() {
                    let shape = shape.as_ref().and_then(|s| s.args.get(index));
                    self.bind_pattern(elem, shape);
                }
            }
            TypedPattern::Or { left, right, .. } => {
                self.bind_pattern(left, shape);
                self.bind_pattern(right, shape);
            }
            TypedPattern::Wildcard(..) | TypedPattern::Lit(_) => {}
        }
    }

    /// The type of an expression with the position where the program has it.
    fn infer(&self, expr: &TypedExpr) -> Shape {
        (self.origin_of(expr))
            .and_then(|shape| shape.fit(&expr.ty))
            .unwrap_or_else(|| self.unwritten(&expr.ty, expr.span))
    }

    fn components(&self, receiver: &TypedExpr) -> Shape {
        let shape = if let TypedExprKind::Local(id, _) = receiver.kind
            && self.nat_synonyms.binders.contains_key(&id)
            && let Some(origin) = self.locals.get(&id)
        {
            origin.clone()
        } else {
            self.infer(receiver)
        };
        if self.ctx.type_system_refresh {
            self.meta.written.pretype_components(shape)
        } else {
            self.meta.written.expand(&shape)
        }
    }

    /// The argument `index` of the collection or tuple type of `receiver`.
    fn element(&self, receiver: &TypedExpr, index: usize) -> Option<Shape> {
        let receiver = self.components(receiver);
        (receiver.args.into_iter().nth(index)).filter(|_| receiver.def.is_none())
    }

    /// The new type system makes new types for the variables of patterns and comprehensions. They
    /// have the positions of the declarations.
    fn declared(&self, shape: &Shape) -> Shape {
        let mut shape = shape.clone();
        if self.ctx.type_system_refresh {
            if let Some((id, _)) = &shape.def
                && let Some((name, _)) = self.names.get(id)
            {
                shape.origin = *name;
            }
            shape.args = shape.args.iter().map(|arg| self.declared(arg)).collect();
        }
        shape
    }

    /// The old type system finds the type of most expressions from the parts of other types, and
    /// loses their synonyms.
    fn solved(&self, shape: Shape) -> Shape {
        if self.ctx.type_system_refresh {
            shape
        } else {
            self.without_synonyms(&shape)
        }
    }

    fn without_synonyms(&self, shape: &Shape) -> Shape {
        let mut shape = self.meta.written.expand(shape);
        if matches!(
            shape.ty,
            Ty::Seq(_) | Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_) | Ty::Map(..) | Ty::IMap(..)
        ) {
            shape.args = (shape.args.iter())
                .map(|arg| self.without_synonyms(arg))
                .collect();
        }
        shape
    }

    #[allow(clippy::too_many_lines)]
    fn origin_of(&self, expr: &TypedExpr) -> Option<Shape> {
        let built_in = |args: Vec<Shape>| Some(Shape::built_in(expr.ty.clone(), args, expr.span));
        let element = |receiver: &TypedExpr, index: usize| self.element(receiver, index);
        let part = |part: &TypedExpr| self.solved(self.infer(part));
        match &expr.kind {
            TypedExprKind::Local(id, _) => {
                let shape = self.locals.get(id)?.clone();
                Some(if self.inferred.contains(id) {
                    self.solved(shape)
                } else {
                    shape
                })
            }
            TypedExprKind::ConstRef(id, _, receiver, _) => {
                let constant = self.ctx.const_decl(*id)?;
                let written = self.results.get(id)?;
                let shape = self.find(written.span(), &constant.ty)?;
                Some(self.for_receiver(&shape, receiver.as_deref(), constant.enclosing_type))
            }
            TypedExprKind::FieldRead {
                receiver,
                owner,
                field,
            } => {
                let owner = (*owner)?;
                let written = self.fields.get(&(owner, field.as_str()))?;
                let class = self.ctx.class_decl(owner).map(|c| &c.fields);
                let fields = class.or_else(|| self.ctx.trait_decl(owner).map(|t| &t.fields))?;
                let ty = &fields.iter().find(|f| f.name == *field)?.ty;
                let shape = self.find(written.span(), ty)?;
                Some(self.for_receiver(&shape, Some(receiver), Some(owner)))
            }
            TypedExprKind::DatatypeDestructor {
                receiver,
                datatype,
                field_name,
            } => {
                let decl = self.ctx.datatype(*datatype)?;
                let mut params = decl.ctors.iter().flat_map(|c| &c.params);
                let param = params.find(|p| p.name == *field_name)?;
                let shape = self.find(param.span, &param.ty)?;
                let field = self.for_receiver(&shape, Some(receiver), Some(*datatype));
                Some(self.solved(field))
            }
            TypedExprKind::FunctionCall {
                func,
                type_args,
                receiver,
                args,
                ..
            } => {
                let function = self.ctx.function(*func)?;
                let result = self.results.get(func)?;
                let result = self.find(result.span(), &function.return_ty)?;
                let span = self.call_position(expr.span, &function.name, type_args, args, None);
                let mut mapping: Vec<(u32, Shape)> = (function.type_params.iter())
                    .map(|p| p.id)
                    .zip(self.call_args(*func, expr.span, span, type_args, &function.params, args))
                    .collect();
                mapping
                    .extend(self.receiver_args(receiver.as_deref(), function.enclosing_datatype));
                let result = result.substitute(&mapping);
                if is_function_value(&expr.ty, &function.return_ty, args) {
                    let params = function.params.iter();
                    let mut parts: Vec<Shape> = params
                        .map(|p| self.written_at(p.span, &p.ty).substitute(&mapping))
                        .collect();
                    parts.push(result);
                    return built_in(parts);
                }
                let is_inferred = self.written_args(expr.span, span, type_args).is_none();
                Some(
                    if is_inferred && matches!(function.return_ty, Ty::TypeParam { .. }) {
                        self.solved(result)
                    } else {
                        result
                    },
                )
            }
            TypedExprKind::DatatypeCtor {
                datatype,
                ctor_idx,
                type_args,
                args,
            } => {
                let decl = self.ctx.datatype(*datatype)?;
                let ctor = decl.ctors.get(*ctor_idx)?;
                let mut found = Vec::new();
                for (param, arg) in ctor.params.iter().zip(args) {
                    let formal = self.written_at(param.span, &param.ty);
                    formal.match_params(&self.infer(arg), &mut found);
                }
                let origin = Self::ctor_position(expr, &ctor.name, args);
                let args = (decl.type_params.iter().zip(type_args))
                    .map(|(param, ty)| self.found_arg(&found, param.id, ty, origin))
                    .collect();
                Some(Shape {
                    ty: expr.ty.clone(),
                    def: Some((*datatype, decl.name.clone())),
                    args,
                    origin,
                })
            }
            TypedExprKind::Tuple(parts) => built_in(parts.iter().map(|p| self.infer(p)).collect()),
            TypedExprKind::SeqDisplay(elems)
            | TypedExprKind::MultiSetDisplay(elems)
            | TypedExprKind::SetDisplay { elems, .. } => built_in(vec![match elems.first() {
                Some(first) => part(first),
                None => self.empty_displays.get(&expr.span)?.clone(),
            }]),
            TypedExprKind::MapDisplay { entries, .. } => {
                let (key, value) = entries.first()?;
                built_in(vec![part(key), part(value)])
            }
            TypedExprKind::SeqComprehension { init, .. } => {
                built_in(vec![self.solved(self.infer(init).args.pop()?)])
            }
            TypedExprKind::MultiSetFrom(e) => built_in(vec![element(e, 0)?]),
            TypedExprKind::SetComprehension {
                binders,
                term,
                map_val,
                ..
            } => {
                let first = match (term, binders.as_slice()) {
                    (Some(term), _) => self.infer(term),
                    (None, [var]) => self.locals.get(&var.id)?.clone(),
                    (None, _) => return None,
                };
                let value = map_val.iter().map(|value| self.infer(value));
                built_in(std::iter::once(first).chain(value).collect())
            }
            TypedExprKind::MapMember { receiver, member } => match member {
                MapMemberKind::Keys => built_in(vec![element(receiver, 0)?]),
                MapMemberKind::Values => built_in(vec![element(receiver, 1)?]),
                MapMemberKind::Items => None,
            },
            TypedExprKind::TupleIndex { receiver, index } => {
                element(receiver, *index).map(|e| self.solved(e))
            }
            TypedExprKind::Index { receiver, .. } => {
                let index = match receiver.ty.unwrap_newtype_and_subset_base() {
                    // A multiset lookup returns the multiplicity, never the
                    // key. In particular a synonym of nat on the element type
                    // does not constrain arithmetic on the count.
                    Ty::MultiSet(_) => return built_in(Vec::new()),
                    Ty::Map(..) | Ty::IMap(..) => 1,
                    _ => 0,
                };
                element(receiver, index).map(|e| self.solved(e))
            }
            TypedExprKind::Slice { receiver, .. }
                if matches!(receiver.ty.unwrap_subset_base(), Ty::Array { .. }) =>
            {
                built_in(vec![self.solved(element(receiver, 0)?)])
            }
            TypedExprKind::Slice { receiver: e, .. }
            | TypedExprKind::IndexUpdate { receiver: e, .. }
            | TypedExprKind::Binary { left: e, .. } => {
                let mut shape = self.infer(e);
                if let Some((id, _)) = &shape.def
                    && let Some((name, _)) = self.names.get(id)
                {
                    shape.origin = *name;
                }
                Some(self.solved(shape))
            }
            TypedExprKind::DatatypeUpdate { receiver: e, .. }
            | TypedExprKind::Let { body: e, .. }
            | TypedExprKind::StmtExpr { expr: e, .. }
            | TypedExprKind::Old { expr: e, .. } => Some(self.infer(e)),
            TypedExprKind::If {
                then_branch,
                else_branch,
                ..
            } => self.joined(&[then_branch.as_ref(), else_branch.as_ref()], &expr.ty),
            TypedExprKind::Match { cases, .. } => {
                let bodies: Vec<&TypedExpr> = cases.iter().map(|c| &c.body).collect();
                self.joined(&bodies, &expr.ty)
            }
            TypedExprKind::Apply { callee, .. } => {
                let callee = self.components(callee);
                callee.args.into_iter().next_back()
            }
            TypedExprKind::Lambda { params, body, .. } => {
                let mut parts: Vec<Shape> = params
                    .iter()
                    .map(|p| self.locals.get(&p.id).cloned())
                    .collect::<Option<_>>()?;
                parts.push(self.infer(body));
                built_in(parts)
            }
            TypedExprKind::Cast { .. }
            | TypedExprKind::NewObject { .. }
            | TypedExprKind::NewArray { .. } => self.allocated_or_cast(expr),
            _ => None,
        }
    }

    /// The type of an expression that has the value of one of `branches`.
    fn joined(&self, branches: &[&TypedExpr], ty: &Ty) -> Option<Shape> {
        // Partition branches into constructors first (under the old type system) then the rest,
        // so each branch's `origin_of` is evaluated at most once instead of twice per nesting level.
        let ordered: Vec<&TypedExpr> = if self.ctx.type_system_refresh {
            branches.to_vec()
        } else {
            let (ctors, rest): (Vec<&TypedExpr>, Vec<&TypedExpr>) = branches
                .iter()
                .copied()
                .partition(|e| matches!(e.kind, TypedExprKind::DatatypeCtor { .. }));
            ctors.into_iter().chain(rest).collect()
        };
        let mut shapes = ordered
            .into_iter()
            .filter_map(|e| self.origin_of(e))
            .filter_map(|shape| shape.fit(ty));
        let first = shapes.next()?;
        let id = |shape: &Shape| shape.def.as_ref().map(|(id, _)| *id);
        Some(if shapes.all(|shape| id(&shape) == id(&first)) {
            self.solved(first)
        } else {
            self.meta.written.expand(&first)
        })
    }

    /// Checks the type arguments of the constructor in `new C.Init<K>()`.
    fn constructor_args(&mut self, expr: &TypedExpr) {
        if let TypedExprKind::NewObject {
            ctor_id: Some(ctor),
            type_args,
            args,
            ..
        } = &expr.kind
            && let Some(ctor) = self.ctx.method(*ctor)
            && !ctor.type_params.is_empty()
        {
            let own = type_args.len().saturating_sub(ctor.type_params.len());
            let own = type_args.get(own..).unwrap_or_default();
            let token = self.ctx.call_tokens.get(&expr.span);
            let at = token.copied().unwrap_or(expr.span);
            let shapes = self.call_args(ctor.id, expr.span, at, own, &ctor.params, args);
            let kind = method_kind(ctor.kind, false);
            let name = call_name(&ctor.name, false);
            self.instantiate(at, kind, &name, ctor.id, &shapes, self.in_ghost);
        }
    }

    /// The written type of `new C`, `new T[n]` or `e as T`.
    fn allocated_or_cast(&self, expr: &TypedExpr) -> Option<Shape> {
        let written = &self.meta.written;
        match &expr.kind {
            TypedExprKind::Cast { expr: operand, to } => {
                let mut shape = written.after(operand.span, to)?;
                self.fill(&mut shape, None);
                Some(shape)
            }
            TypedExprKind::NewArray { elem_ty, .. } => {
                let elem = self.find(expr.span, elem_ty)?;
                Some(Shape::built_in(expr.ty.clone(), vec![elem], expr.span))
            }
            TypedExprKind::NewObject {
                class_id: Some(class),
                ctor_id,
                args,
                ..
            } => {
                let found = written.find(expr.span, &expr.ty);
                let is_written = found.is_some();
                let mut shape = found.unwrap_or_else(|| self.unwritten(&expr.ty, expr.span));
                let mut mapping = Vec::new();
                if let Some(ctor) = ctor_id.and_then(|id| self.ctx.method(id)) {
                    for (param, arg) in ctor.params.iter().zip(args) {
                        let formal = self.written_at(param.span, &param.ty);
                        formal.match_params(&self.infer(arg), &mut mapping);
                    }
                }
                let params = self.meta.type_params.get(class);
                for ((id, _), arg) in params.into_iter().flatten().zip(&mut shape.args) {
                    let value = mapping.iter().find(|(param, _)| param == id);
                    if let Some((_, value)) = value.filter(|(_, value)| value.ty == arg.ty)
                        && (!is_written || arg.origin == Span::dummy())
                    {
                        *arg = value.clone();
                    }
                }
                self.fill(&mut shape, None);
                Some(shape)
            }
            _ => self.find(expr.span, &expr.ty),
        }
    }

    /// The name of the constructor in `D.C(x)` or `C(x)`.
    fn ctor_position(expr: &TypedExpr, name: &str, args: &[TypedExpr]) -> Span {
        let first = args.iter().find(|a| is_inside(a.span, expr.span));
        let length = u32::try_from(name.len()).unwrap_or_default();
        let start = first.map_or_else(
            || expr.span.end.saturating_sub(length),
            |arg| arg.span.start.saturating_sub(length.saturating_add(1)),
        );
        let start = start.max(expr.span.start);
        let end = start.saturating_add(length).min(expr.span.end);
        Span::new(expr.span.file, start, end)
    }

    fn for_receiver(
        &self,
        shape: &Shape,
        receiver: Option<&TypedExpr>,
        owner: Option<DefId>,
    ) -> Shape {
        shape.substitute(&self.receiver_args(receiver, owner))
    }

    /// The arguments for the type parameters of `owner`, which declares a member of `receiver`.
    fn receiver_args(
        &self,
        receiver: Option<&TypedExpr>,
        owner: Option<DefId>,
    ) -> Vec<(u32, Shape)> {
        let (Some(receiver), Some(owner)) = (receiver, owner) else {
            return Vec::new();
        };
        let Some(params) = self.meta.type_params.get(&owner).filter(|p| !p.is_empty()) else {
            return Vec::new();
        };
        let shape = self.meta.written.expand(&self.infer(receiver));
        if shape.def.as_ref().is_none_or(|(id, _)| *id != owner) {
            return Vec::new();
        }
        (params.iter().map(|(id, _)| *id).zip(shape.args)).collect()
    }

    fn found_arg(&self, found: &[(u32, Shape)], param: u32, ty: &Ty, at: Span) -> Shape {
        (found.iter())
            .filter(|(id, _)| *id == param)
            .find_map(|(_, shape)| shape.clone().fit(ty))
            .unwrap_or_else(|| self.unwritten(ty, at))
    }

    /// The type arguments of a call: written, or inferred from the arguments.
    fn call_args(
        &self,
        callee: DefId,
        call: Span,
        at: Span,
        type_args: &[Ty],
        params: &[VarDeclHir],
        args: &[TypedExpr],
    ) -> Vec<Shape> {
        if type_args.is_empty() {
            return Vec::new();
        }
        if let Some((_, mut written)) = self.written_args(call, at, type_args) {
            for (_, arg) in &mut written {
                self.fill(arg, None);
            }
            return written.into_iter().map(|(_, arg)| arg).collect();
        }
        let mut found = Vec::new();
        for (param, arg) in params.iter().zip(args) {
            let formal = self.written_at(param.span, &param.ty);
            formal.match_params(&self.infer(arg), &mut found);
        }
        (type_args.iter())
            .zip(self.meta.type_params.get(&callee).into_iter().flatten())
            .map(|(ty, (param, _))| self.found_arg(&found, *param, ty, at))
            .collect()
    }

    /// The types that a call has before its parenthesis, if the last ones are `type_args`.
    fn written_args(
        &self,
        call: Span,
        at: Span,
        type_args: &[Ty],
    ) -> Option<(WrittenArgs, WrittenArgs)> {
        let end = if at.start > call.start {
            at.start
        } else {
            call.end
        };
        let mut before = self.meta.written.outer_types(Span { end, ..call });
        let own = before.split_off(before.len().checked_sub(type_args.len())?);
        let is_written = own.iter().map(|(_, s)| &s.ty).eq(type_args);
        is_written.then_some((before, own))
    }

    /// The type in front of the name of a static member, as in `C<int>.F()`.
    fn static_receiver(&mut self, owner: Option<DefId>, call: Span, at: Span, type_args: &[Ty]) {
        let Some(owner) = owner else {
            return;
        };
        let count = self.meta.type_params.get(&owner).map_or(0, Vec::len);
        let Some((name_span, name)) = self.names.get(&owner).copied() else {
            return;
        };
        let own = self
            .written_args(call, at, type_args)
            .map(|(before, _)| before);
        let end = Span {
            end: at.start,
            ..call
        };
        let found = own.unwrap_or_else(|| self.meta.written.outer_types(end));
        let start = found.first().map_or(call.start, |(first, _)| first.start);
        let mut args: Vec<Shape> = found.into_iter().map(|(_, arg)| arg).collect();
        for arg in &mut args {
            self.fill(arg, None);
        }
        let length = u32::try_from(name.len()).unwrap_or_default();
        let mut origin = Span {
            start: start.saturating_sub(length.saturating_add(1)),
            ..call
        };
        // A receiver with the name of its module is recorded as a type.
        if let [receiver] = args.as_slice()
            && receiver.def.as_ref().is_some_and(|(id, _)| *id == owner)
        {
            origin = receiver.origin;
            args = receiver.args.clone();
        }
        if count == 0 || args.len() != count {
            return;
        }
        if self.ctx.type_system_refresh {
            origin = name_span;
        }
        self.instantiate(origin, "type", name, owner, &args, self.in_ghost);
    }

    /// `x.F()` for a static `F` checks the type of `x` at the name of `F`. This is `at` if there is
    /// no `name`.
    fn instance_receiver(
        &mut self,
        receiver: &TypedExpr,
        call: Span,
        at: Span,
        name: Option<&str>,
        type_args: &[Ty],
    ) {
        if self.is_first_pass {
            return;
        }
        let mut shape = self.infer(receiver);
        if !self.ctx.type_system_refresh {
            let start = name.map_or(at.start, |name| {
                let own = self.written_args(call, at, type_args);
                let first = own.and_then(|(_, own)| Some(own.first()?.0.start.saturating_sub(1)));
                let length = u32::try_from(name.len()).unwrap_or_default();
                first.unwrap_or(at.start).saturating_sub(length)
            });
            shape.origin = Span { start, ..call };
        }
        self.visit_type(&shape, shape.origin, self.in_ghost);
    }

    /// The parenthesis of a call, or the name of a function that is a value. `end` has the last
    /// characters of a call without arguments.
    fn call_position(
        &self,
        call: Span,
        name: &str,
        type_args: &[Ty],
        args: &[TypedExpr],
        end: Option<&str>,
    ) -> Span {
        if end.is_some()
            && let Some(open) = self.ctx.call_tokens.get(&call)
        {
            return *open;
        }
        // A default value has the position of its declaration.
        let first = args.iter().find(|a| is_inside(a.span, call));
        let back =
            |from: u32, count: usize| from.saturating_sub(u32::try_from(count).unwrap_or_default());
        let first_type_arg = || {
            let at = Span {
                start: call.end,
                ..call
            };
            let (_, written) = self.written_args(call, at, type_args)?;
            Some(written.first()?.0.start)
        };
        let start = match (first, end) {
            (Some(arg), _) => back(arg.span.start, 1),
            (None, Some(end)) => back(call.end, end.len()),
            (None, None) => first_type_arg().map_or_else(
                || back(call.end, name.len()),
                |first| back(first, name.len() + 1),
            ),
        };
        Span {
            start: start.max(call.start),
            ..call
        }
    }

    fn method_call(&mut self, stmt: &TypedStmt, method: &MethodHir) {
        let TypedStmtKind::MethodCall {
            type_args,
            receiver,
            prefix_k,
            args,
            outs,
            by_block,
            ..
        } = &stmt.kind
        else {
            return;
        };
        let at = self.call_position(stmt.span, &method.name, type_args, args, Some("();"));
        let kind = method_kind(method.kind, prefix_k.is_some());
        let shapes = self.call_args(method.id, stmt.span, at, type_args, &method.params, args);
        let name = call_name(&method.name, prefix_k.is_some());
        let own = self.written_args(stmt.span, at, type_args);
        let first = own.as_ref().and_then(|(_, own)| Some(own.first()?.0.start));
        let name_at = Span {
            start: name_start(first.unwrap_or(at.start), first.is_some(), &method.name),
            ..stmt.span
        };
        // For a call without written type arguments, Dafny has the constraint two times.
        let places = [Some(name_at), first.is_none().then_some(at)];
        self.inferred_bounds(&places, method.id, &shapes, first.is_some());
        self.instantiate(at, kind, &name, method.id, &shapes, self.in_ghost);
        if self.is_first_pass {
            let mut mapping: Vec<(u32, Shape)> =
                (method.type_params.iter().map(|p| p.id).zip(shapes)).collect();
            mapping.extend(self.receiver_args(receiver.as_ref(), method.enclosing_datatype));
            for (out, result) in outs.iter().zip(&method.returns) {
                if let TypedAssignLhs::Local(id, ..) = out {
                    let shape = self.written_at(result.span, &result.ty);
                    let shape = shape.substitute(&mapping);
                    self.local_from(
                        *id,
                        if matches!(result.ty, Ty::TypeParam { .. }) {
                            self.solved(shape)
                        } else {
                            shape
                        },
                    );
                }
            }
        }
        for (index, out) in outs.iter().enumerate() {
            let is_ghost = method.returns.get(index).is_some_and(|r| r.is_ghost);
            self.within(is_ghost, |check| check.visit_assign_lhs(out));
        }
        if receiver.is_none() && method.is_static {
            self.static_receiver(method.enclosing_datatype, stmt.span, at, type_args);
        }
        if let Some(receiver) = receiver {
            if method.is_static {
                self.instance_receiver(receiver, stmt.span, at, Some(&method.name), type_args);
            }
            self.visit_expr(receiver);
        }
        if let Some(k) = prefix_k {
            self.visit_expr(k);
        }
        self.arguments(args, &method.params);
        self.within(true, |check| {
            by_block.iter().flatten().for_each(|s| check.visit_stmt(s));
        });
    }

    fn arguments(&mut self, args: &[TypedExpr], params: &[VarDeclHir]) {
        for (index, arg) in args.iter().enumerate() {
            let is_ghost = params.get(index).is_some_and(|p| p.is_ghost);
            self.within(is_ghost, |check| check.visit_expr(arg));
            if let Some(param) = params.get(index)
                && self.is_first_pass
                && self.numeric_pretypes.is_some()
                && (NumericPretypes::applies(&param.ty)
                    || matches!(arg.kind, TypedExprKind::Local(..)))
            {
                self.expect_numeric(&self.written_at(param.span, &param.ty), arg);
            }
        }
    }

    fn is_ghost_var(&self, var: &VarDeclHir) -> bool {
        var.is_ghost || self.ghost.is_ghost_local(var.id)
    }

    /// Whether Dafny marks a statement as ghost.
    fn is_ghost_stmt(&self, stmt: &TypedStmt) -> bool {
        let is_erased =
            |stmts: &[TypedStmt]| stmts_are_erased(self.ctx, self.meta, self.ghost, stmts);
        if !self.ghost.is_compiled_stmt(stmt) {
            return true;
        }
        let is_spec_only =
            |guard: &TypedExpr| expr_references_ghost(self.ctx, self.meta, self.ghost, guard);
        let has_ghost_guard = match &stmt.kind {
            TypedStmtKind::If { cond, .. } | TypedStmtKind::While { cond, .. } => {
                cond.as_ref().is_some_and(is_spec_only)
            }
            TypedStmtKind::IfCase { cases } => cases.iter().any(|(g, _, _)| is_spec_only(g)),
            TypedStmtKind::Match { scrutinee, .. } => is_spec_only(scrutinee),
            _ => false,
        };
        if has_ghost_guard {
            return true;
        }
        match &stmt.kind {
            TypedStmtKind::If {
                cond: Some(cond),
                then_branch,
                else_branch,
            } => {
                is_erased(without_binding(cond, then_branch).1)
                    && (else_branch.as_deref())
                        .is_none_or(|branch| is_erased(std::slice::from_ref(branch)))
            }
            TypedStmtKind::IfCase { cases } => {
                (cases.iter()).all(|(guard, body, _)| is_erased(without_binding(guard, body).1))
            }
            _ => is_erased(std::slice::from_ref(stmt)),
        }
    }

    #[allow(clippy::too_many_lines)]
    fn compiled_or_ghost_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::VarDecl { vars, init } => {
                for var in vars {
                    self.check_var(var, self.is_ghost_var(var));
                }
                match init {
                    Some(TypedVarInit::Assign(values)) => {
                        for (index, value) in values.iter().enumerate() {
                            let var = vars.get(index).filter(|_| values.len() == vars.len());
                            let is_ghost = var.is_some_and(|v| self.is_ghost_var(v));
                            self.within(is_ghost, |check| check.visit_assign_rhs(value));
                            if let (Some(var), TypedAssignRhs::Expr(value)) = (var, value) {
                                self.assigned(var.id, value);
                            }
                        }
                    }
                    Some(TypedVarInit::SuchThat { predicate, .. }) => {
                        self.constrain(predicate);
                        self.visit_expr(predicate);
                    }
                    None => {}
                }
            }
            TypedStmtKind::Assign { lhs, rhs } => {
                for l in lhs {
                    self.visit_assign_lhs(l);
                }
                for (index, value) in rhs.iter().enumerate() {
                    let target = lhs.get(index).filter(|_| lhs.len() == rhs.len());
                    let is_ghost = target.is_some_and(|target| match target {
                        TypedAssignLhs::Local(id, ..) => self.ghost.is_ghost_local(*id),
                        _ => assign_lhs_is_ghost(self.ctx, self.meta, self.ghost, target),
                    });
                    self.within(is_ghost, |check| check.visit_assign_rhs(value));
                    if let (Some(TypedAssignLhs::Local(id, ..)), TypedAssignRhs::Expr(value)) =
                        (target, value)
                    {
                        self.assigned(*id, value);
                    }
                }
            }
            TypedStmtKind::AssignSuchThat { predicate, .. } => {
                self.constrain(predicate);
                walk_stmt(self, stmt);
            }
            TypedStmtKind::MethodCall { method, .. } => {
                if let Some(method) = self.ctx.method(*method) {
                    self.within(self.meta.is_method_ghost(method), |check| {
                        check.method_call(stmt, method);
                    });
                }
            }
            TypedStmtKind::Return { values } | TypedStmtKind::Yield(values) => {
                for (index, value) in values.iter().enumerate() {
                    let is_ghost = self.results_ghost.get(index).copied().unwrap_or(false);
                    self.within(is_ghost, |check| check.visit_expr(value));
                }
            }
            TypedStmtKind::If {
                cond: Some(cond),
                then_branch,
                else_branch,
            } => {
                self.visit_expr(cond);
                self.after_guard(cond, then_branch);
                if let Some(b) = else_branch {
                    self.visit_stmt(b);
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (guard, body, _) in cases {
                    self.visit_expr(guard);
                    self.after_guard(guard, body);
                }
            }
            TypedStmtKind::While {
                cond,
                invariants,
                decreases,
                modifies,
                body,
            } => {
                self.ghost(invariants.iter().map(|i| &i.expr).chain(modifies));
                self.decreases(decreases);
                if let Some(c) = cond {
                    self.visit_expr(c);
                }
                body.iter().flatten().for_each(|s| self.visit_stmt(s));
            }
            TypedStmtKind::For {
                var,
                start,
                end,
                invariants,
                decreases,
                modifies,
                body,
                ..
            } => {
                self.local(var);
                self.ghost(invariants.iter().map(|i| &i.expr).chain(modifies));
                self.decreases(decreases);
                self.visit_expr(start);
                if let Some(e) = end {
                    self.visit_expr(e);
                }
                body.iter().flatten().for_each(|s| self.visit_stmt(s));
            }
            TypedStmtKind::Match { scrutinee, cases } => {
                self.visit_expr(scrutinee);
                let shape = self.is_first_pass.then(|| self.infer(scrutinee));
                for case in cases {
                    self.bind_pattern(&case.pattern, shape.as_ref());
                    self.visit_pattern(&case.pattern);
                    case.body.iter().for_each(|s| self.visit_stmt(s));
                }
            }
            TypedStmtKind::Forall {
                binders,
                range,
                ensures,
                body,
            } => {
                if let Some(r) = range {
                    self.constrain_binders(binders, r);
                }
                for var in binders {
                    self.check_var(var, false);
                }
                if let Some(r) = range {
                    self.visit_expr(r);
                }
                self.ghost(ensures);
                body.iter().flatten().for_each(|s| self.visit_stmt(s));
            }
            _ => walk_stmt(self, stmt),
        }
    }

    /// `if x: T :| P` has `x` in its guard, and again as the first statement of its branch.
    fn after_guard(&mut self, guard: &TypedExpr, body: &[TypedStmt]) {
        let (binding, _) = without_binding(guard, body);
        if let Some(vars) = binding.filter(|_| !self.is_first_pass) {
            self.checked_before.extend(vars.iter().map(|v| v.id));
        }
        for s in body {
            self.visit_stmt(s);
        }
    }

    fn constrain_binders(&mut self, binders: &[VarDeclHir], range: &TypedExpr) {
        for b in binders {
            self.local(b);
        }
        self.constrain(range);
    }
}

/// The start of a name in front of its type arguments, or of the parenthesis at `after`.
fn name_start(after: u32, has_type_args: bool, name: &str) -> u32 {
    let length = name.len() + usize::from(has_type_args);
    after.saturating_sub(u32::try_from(length).unwrap_or_default())
}

fn nullable(ty: &Ty) -> Ty {
    let mut ty = ty.clone();
    if let Ty::Class { nullable, .. }
    | Ty::Trait { nullable, .. }
    | Ty::Array { nullable, .. }
    | Ty::Object { nullable } = &mut ty
    {
        *nullable = true;
    }
    ty
}

/// The variables that a binding guard declares again in its branch, and the rest of the branch.
fn without_binding<'s>(
    guard: &TypedExpr,
    body: &'s [TypedStmt],
) -> (Option<&'s [VarDeclHir]>, &'s [TypedStmt]) {
    if let TypedExprKind::Quantifier { binders, .. } = &guard.kind
        && let Some((first, rest)) = body.split_first()
        && let TypedStmtKind::VarDecl {
            vars,
            init: Some(TypedVarInit::SuchThat { .. }),
        } = &first.kind
        && vars
            .iter()
            .map(|v| v.span)
            .eq(binders.iter().map(|b| b.span))
    {
        return (Some(vars), rest);
    }
    (None, body)
}

impl HirVisitor for TypeArgCheck<'_> {
    fn visit_var_decl(&mut self, var: &VarDeclHir) {
        if self.is_scan {
            self.may_fail |= self.type_may_fail(&var.ty);
        } else {
            self.local(var);
        }
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        if self.is_scan {
            return self.scan_stmt(stmt);
        }
        let is_ghost = !self.is_first_pass && !self.in_ghost && self.is_ghost_stmt(stmt);
        self.within(is_ghost, |check| check.compiled_or_ghost_stmt(stmt));
    }

    fn visit_expr(&mut self, expr: &TypedExpr) {
        if self.is_scan {
            return self.scan_expr(expr);
        }
        self.visit_expr_parts(expr);
        if self.is_first_pass && self.numeric_pretypes.is_some() {
            self.component_bound(expr);
            let head = if NumericPretypes::applies(&expr.ty)
                && matches!(
                    expr.kind,
                    TypedExprKind::Cast { .. }
                        | TypedExprKind::ConstRef(..)
                        | TypedExprKind::FieldRead { .. }
                        | TypedExprKind::DatatypeDestructor { .. }
                        | TypedExprKind::FunctionCall { .. }
                        | TypedExprKind::Apply { .. }
                        | TypedExprKind::Index { .. }
                        | TypedExprKind::TupleIndex { .. }
                ) {
                self.origin_of(expr)
                    .as_ref()
                    .map_or(NumericHead::Int, NumericHead::from_shape)
            } else {
                NumericHead::Int
            };
            if let Some(pretypes) = self.numeric_pretypes.as_mut() {
                let signed = self.ctx.program.signed_integers.contains(&expr.span);
                pretypes.expression(expr, head, signed);
            }
        }
    }
}

impl TypeArgCheck<'_> {
    #[allow(clippy::too_many_lines)]
    fn visit_expr_parts(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::Binary {
                op: BinOp::In | BinOp::NotIn,
                left,
                right,
            } if self.is_first_pass && !self.ctx.type_system_refresh => {
                walk_expr(self, expr);
                if let TypedExprKind::SeqDisplay(elems)
                | TypedExprKind::MultiSetDisplay(elems)
                | TypedExprKind::SetDisplay { elems, .. } = &right.kind
                    && elems.is_empty()
                {
                    let element = self.solved(self.infer(left));
                    self.empty_displays.insert(right.span, element);
                }
            }
            TypedExprKind::FunctionCall {
                func,
                type_args,
                receiver,
                prefix_k,
                args,
                ..
            } => {
                let Some(function) = self.ctx.function(*func) else {
                    return walk_expr(self, expr);
                };
                let is_value = is_function_value(&expr.ty, &function.return_ty, args);
                let end = (!is_value).then_some("()");
                let mut at = self.call_position(expr.span, &function.name, type_args, args, end);
                if let Some(receiver) = receiver
                    && is_value
                    && is_inside(receiver.span, expr.span)
                {
                    at.start = receiver.span.end.saturating_add(1);
                }
                if !self.is_first_pass {
                    let kind = function_kind(function.kind, prefix_k.is_some());
                    let shapes =
                        self.call_args(*func, expr.span, at, type_args, &function.params, args);
                    let name = call_name(&function.name, prefix_k.is_some());
                    let end = Span {
                        start: expr.span.end,
                        ..expr.span
                    };
                    let own =
                        self.written_args(expr.span, if is_value { end } else { at }, type_args);
                    let first = own.as_ref().and_then(|(_, own)| Some(own.first()?.0.start));
                    let mut name_at = at;
                    if !is_value {
                        let start = first.unwrap_or(at.start);
                        name_at.start = name_start(start, first.is_some(), &function.name);
                    }
                    self.inferred_bounds(&[Some(name_at)], *func, &shapes, first.is_some());
                    self.instantiate(at, kind, &name, *func, &shapes, self.in_ghost);
                    if receiver.is_none() && function.is_static {
                        // `at` is before the type arguments of a function that is a value.
                        let own: &[Ty] = if is_value { &[] } else { type_args };
                        self.static_receiver(function.enclosing_datatype, expr.span, at, own);
                    }
                }
                if let Some(receiver) = receiver {
                    if function.is_static {
                        let name = (!is_value).then_some(function.name.as_str());
                        self.instance_receiver(receiver, expr.span, at, name, type_args);
                    }
                    self.visit_expr(receiver);
                }
                if let Some(k) = prefix_k {
                    self.visit_expr(k);
                }
                self.arguments(args, &function.params);
            }
            TypedExprKind::ConstRef(id, name, receiver, _) => {
                let constant = self.ctx.const_decl(*id);
                if let Some(owner) = constant.and_then(|c| c.enclosing_type)
                    && receiver.is_none()
                    && !self.is_first_pass
                {
                    let at = self.call_position(expr.span, name, &[], &[], None);
                    self.static_receiver(Some(owner), expr.span, at, &[]);
                }
                walk_expr(self, expr);
            }
            TypedExprKind::DatatypeCtor {
                datatype,
                ctor_idx,
                args,
                ..
            } => {
                self.visit_type_of(expr, expr.span);
                let decl = self.ctx.datatype(*datatype);
                let ctor = decl.and_then(|d| d.ctors.get(*ctor_idx));
                for (index, arg) in args.iter().enumerate() {
                    let field = ctor.and_then(|c| c.params.get(index));
                    self.within(field.is_some_and(|f| f.is_ghost), |check| {
                        check.visit_expr(arg);
                    });
                }
            }
            TypedExprKind::DatatypeUpdate {
                receiver,
                datatype,
                updates,
            } => {
                // Dafny has here `var d := receiver; D(d.a, value)`, for each constructor.
                self.visit_type_of(receiver, receiver.span);
                for (_, value) in updates {
                    self.visit_type_of(value, value.span);
                }
                let decl = self.ctx.datatype(*datatype);
                for ctor in decl.into_iter().flat_map(|d| &d.ctors) {
                    let has = |name: &String| ctor.params.iter().any(|p| p.name == *name);
                    if updates.iter().all(|(name, _)| has(name)) {
                        self.visit_type_of(expr, expr.span);
                    }
                }
                walk_expr(self, expr);
            }
            TypedExprKind::Binary { op, left, right } => {
                self.compared(*op, left, right);
                walk_expr(self, expr);
            }
            TypedExprKind::ChainedRel { first, ops } => {
                let mut left = &**first;
                for (op, right) in ops {
                    self.compared(*op, left, right);
                    left = right;
                }
                walk_expr(self, expr);
            }
            TypedExprKind::MultiSetFrom(operand) => {
                let start = operand.span.start.saturating_sub(1);
                self.visit_type_of(expr, Span { start, ..expr.span });
                self.visit_expr(operand);
            }
            TypedExprKind::Tuple(_)
            | TypedExprKind::SetDisplay { .. }
            | TypedExprKind::MultiSetDisplay(_)
            | TypedExprKind::MapDisplay { .. }
            | TypedExprKind::SeqComprehension { .. }
            | TypedExprKind::NewObject { .. }
            | TypedExprKind::NewArray { .. } => {
                self.visit_type_of(expr, expr.span);
                self.constructor_args(expr);
                walk_expr(self, expr);
            }
            TypedExprKind::SetComprehension {
                binders: vars,
                range,
                ..
            }
            | TypedExprKind::Quantifier {
                binders: vars,
                range,
                ..
            } => {
                if let Some(r) = range {
                    self.constrain_binders(vars, r);
                }
                for var in vars {
                    self.check_var(var, false);
                    if self.is_first_pass
                        && self.ctx.open_vars.contains_key(&var.id)
                        && let Some(pretypes) = self.numeric_pretypes.as_mut()
                    {
                        pretypes.note_binder(var.id);
                    }
                }
                walk_expr(self, expr);
            }
            TypedExprKind::Lambda { params, .. } => {
                for var in params {
                    self.check_var(var, false);
                }
                walk_expr(self, expr);
            }
            TypedExprKind::Let {
                vars,
                rhs,
                is_ghost,
                is_such_that,
                body,
            } => {
                for var in vars {
                    self.check_var(var, *is_ghost || self.is_ghost_var(var));
                }
                let all_ghost = *is_ghost || vars.iter().all(|v| self.is_ghost_var(v));
                for (index, value) in rhs.iter().enumerate() {
                    let var = vars.get(index).filter(|_| rhs.len() == vars.len());
                    let is_ghost = var.map_or(all_ghost, |v| *is_ghost || self.is_ghost_var(v));
                    if *is_such_that {
                        self.constrain(value);
                    }
                    self.within(is_ghost, |check| check.visit_expr(value));
                    if let Some(var) = var
                        && self.is_first_pass
                        && !is_such_that
                    {
                        self.assigned(var.id, value);
                    }
                }
                self.visit_expr(body);
            }
            TypedExprKind::Match { scrutinee, cases } => {
                self.visit_expr(scrutinee);
                let shape = self.is_first_pass.then(|| self.infer(scrutinee));
                for case in cases {
                    self.bind_pattern(&case.pattern, shape.as_ref());
                    self.visit_pattern(&case.pattern);
                    self.visit_expr(&case.body);
                }
            }
            TypedExprKind::StmtExpr { stmt, expr: value } => {
                self.within(true, |check| check.visit_stmt(stmt));
                self.visit_expr(value);
            }
            _ => walk_expr(self, expr),
        }
    }
}

const fn function_kind(kind: FunctionKind, is_prefix: bool) -> &'static str {
    match kind {
        _ if is_prefix => "prefix predicate",
        FunctionKind::Function | FunctionKind::FunctionMethod => "function",
        FunctionKind::Predicate | FunctionKind::PredicateMethod => "predicate",
        FunctionKind::LeastPredicate => "least predicate",
        FunctionKind::GreatestPredicate => "greatest predicate",
        FunctionKind::TwostateFunction => "twostate function",
        FunctionKind::TwostatePredicate => "twostate predicate",
    }
}

const fn method_kind(kind: MethodKind, is_prefix: bool) -> &'static str {
    match kind {
        _ if is_prefix => "prefix lemma",
        MethodKind::Method => "method",
        MethodKind::Lemma => "lemma",
        MethodKind::Constructor => "constructor",
        MethodKind::LeastLemma => "least lemma",
        MethodKind::GreatestLemma => "greatest lemma",
        MethodKind::TwostateLemma => "twostate lemma",
    }
}

fn call_name(name: &str, is_prefix: bool) -> String {
    if is_prefix {
        format!("{name}#")
    } else {
        name.to_owned()
    }
}

/// Whether a function is a value here, without a call.
fn is_function_value(ty: &Ty, result: &Ty, args: &[TypedExpr]) -> bool {
    let is_arrow = |ty: &Ty| matches!(ty.unwrap_newtype_and_subset_base(), Ty::Arrow { .. });
    args.is_empty() && is_arrow(ty) && !is_arrow(result)
}

fn is_inside(inner: Span, outer: Span) -> bool {
    inner.file == outer.file && outer.start <= inner.start && inner.end <= outer.end
}
