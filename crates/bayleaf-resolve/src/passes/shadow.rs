//! The warnings of `--warn-shadowing`, and the order in which Dafny reports resolver warnings.
//!
//! Dafny resolves the declarations of a module in source order, but this resolver visits all
//! functions before all methods. So the warnings are sorted after resolution.

use std::collections::HashMap;

use bayleaf_core::{Diagnostic, FileId, Span};
use bayleaf_syntax::{
    Attribute, FunctionKind, Ident, LoadedUnit, SpecClause, TopDecl, TypeParam, TypeSynonymRhs,
    Witness, expr_span,
};

use crate::model::scope::{LocalScope, ResolverCtx};
use crate::passes::decl_resolve::attr_bool;

impl ResolverCtx {
    /// Reports a `name` that its scope has already, and with `--warn-shadowing` a `name` that hides
    /// a name of an enclosing scope. Call this before the insertion of `name` in `scope`.
    pub fn check_new_name(&mut self, scope: &LocalScope, kind: &str, name: &str, span: Span) {
        let Some((top, enclosing)) = scope.frames.split_last() else {
            return;
        };
        if name == "_" {
            return;
        }
        // The out-parameters are in the scope of the body.
        let is_out_param = || {
            kind.starts_with("local")
                && matches!(enclosing, [params] if params.get(name).is_some_and(|param| {
                    scope.return_vars.iter().any(|out| out.id == param.id)
                }))
        };
        if top.contains_key(name) || is_out_param() {
            self.error(span, format!("Duplicate {kind} name: {name}"));
        } else if self.warn_shadowing && enclosing.iter().any(|frame| frame.contains_key(name)) {
            self.warning(span, format!("Shadowed {kind} name: {name}"));
        }
    }

    /// Applies the attribute `{:warnShadowing}` of a member. Returns the value to restore.
    pub fn enter_shadow_attr(&mut self, attrs: &[Attribute]) -> bool {
        let previous = self.warn_shadowing;
        if let Some(value) = attr_bool(attrs, "warnShadowing") {
            self.warn_shadowing = value;
        }
        previous
    }
}

/// Reports the type parameters of members that hide a type parameter of the enclosing type, and
/// puts all warnings in the order of Dafny. For each module, `rewriter_warnings` come last.
pub fn finish_warnings(
    ctx: &mut ResolverCtx,
    units: &[LoadedUnit],
    rewriter_warnings: Vec<Diagnostic>,
) {
    let mut order = Order {
        refresh: ctx.type_system_refresh,
        ..Order::default()
    };
    // The default module comes after the modules that it contains.
    let mut top = Vec::new();
    for unit in units {
        order.modules(&unit.program.decls);
        top.extend(&unit.program.decls);
    }
    order.module(&top);

    if ctx.warn_shadowing {
        for (name, span) in std::mem::take(&mut order.hidden_type_params) {
            ctx.warning(span, format!("Shadowed type-parameter name: {name}"));
        }
    }
    for regions in [&mut order.regions, &mut order.rewriter_regions] {
        for places in regions.values_mut() {
            places.sort_unstable();
        }
    }
    let resolver_warnings = std::mem::take(&mut ctx.warnings);
    let mut ranked: Vec<(usize, Diagnostic)> = resolver_warnings
        .into_iter()
        .map(|w| (order.rank_of(&w), w))
        .chain((rewriter_warnings.into_iter()).map(|w| (rank_in(&order.rewriter_regions, &w), w)))
        .collect();
    ranked.sort_by_key(|(rank, _)| *rank);
    ctx.warnings = ranked.into_iter().map(|(_, warning)| warning).collect();
}

/// The start and the rank of each part of a file.
type Regions = HashMap<FileId, Vec<(u32, usize)>>;

fn rank_in(regions: &Regions, warning: &Diagnostic) -> usize {
    let Some(regions) = regions.get(&warning.span.file.source()) else {
        return 0;
    };
    let after = regions.partition_point(|(start, _)| *start <= warning.span.start);
    after
        .checked_sub(1)
        .and_then(|idx| regions.get(idx))
        .map_or(0, |(_, rank)| *rank)
}

#[derive(Default)]
struct Order {
    refresh: bool,
    next_rank: usize,
    regions: Regions,
    /// The members in the order of the rewriters, which run after the resolver of the module.
    rewriter_regions: Regions,
    /// The ranks of the names of type parameters that hide another one.
    type_param_ranks: HashMap<Span, usize>,
    hidden_type_params: Vec<(String, Span)>,
}

impl Order {
    fn rank_of(&self, warning: &Diagnostic) -> usize {
        if let Some(rank) = self.type_param_ranks.get(&warning.span) {
            return *rank;
        }
        rank_in(&self.regions, warning)
    }

    fn rank(&mut self) -> usize {
        self.next_rank += 1;
        self.next_rank
    }

    fn region(&mut self, at: Span) {
        let rank = self.rank();
        self.regions
            .entry(at.file.source())
            .or_default()
            .push((at.start, rank));
    }

    /// The modules in `decls`, each after the modules that it contains.
    fn modules(&mut self, decls: &[TopDecl]) {
        for decl in decls {
            if let TopDecl::Module(module) = decl {
                self.modules(&module.decls);
                self.module(&module.decls.iter().collect::<Vec<_>>());
            }
        }
    }

    fn module(&mut self, decls: &[&TopDecl]) {
        self.resolver_parts(decls);
        for member in decls.iter().filter(|decl| is_member(decl)) {
            self.rewriter_region(member);
        }
        for decl in decls {
            if let TopDecl::Iterator(iterator) = decl {
                self.rewriter_region_at(iterator.span);
            }
            for member in type_parts(decl).1 {
                self.rewriter_region(member);
            }
        }
    }

    fn rewriter_region(&mut self, member: &TopDecl) {
        let at = match member {
            TopDecl::Function(d) => d.span,
            TopDecl::Method(d) => d.span,
            _ => return,
        };
        self.rewriter_region_at(at);
    }

    fn rewriter_region_at(&mut self, at: Span) {
        let rank = self.rank();
        self.rewriter_regions
            .entry(at.file.source())
            .or_default()
            .push((at.start, rank));
    }

    /// The parts of one module. Its members outside a type come before its types.
    fn resolver_parts(&mut self, decls: &[&TopDecl]) {
        for decl in decls {
            let (type_params, members) = type_parts(decl);
            self.type_param_shadows(type_params, members);
        }
        let is_type = |decl: &&&TopDecl| !is_member(decl) && !matches!(decl, TopDecl::Module(_));
        let members = || decls.iter().filter(|decl| is_member(decl));
        if self.refresh {
            members().for_each(|decl| self.member(decl));
            for decl in decls.iter().filter(is_type) {
                self.first_part(decl);
                self.second_part(decl);
            }
            return;
        }
        // The other resolver has a first round for constraints and constants.
        for decl in members().filter(|decl| matches!(decl, TopDecl::Const(_))) {
            self.member(decl);
        }
        for decl in decls.iter().filter(is_type) {
            self.first_part(decl);
            for member in type_parts(decl).1 {
                if matches!(member, TopDecl::Const(_)) {
                    self.member(member);
                }
            }
        }
        for decl in members().filter(|decl| !matches!(decl, TopDecl::Const(_))) {
            self.member(decl);
        }
        for decl in decls.iter().filter(is_type) {
            self.second_part(decl);
        }
    }

    /// The constraint of a subset type or a newtype.
    fn first_part(&mut self, decl: &TopDecl) {
        match decl {
            TopDecl::TypeDecl(d) => self.region(d.span),
            TopDecl::Newtype(d) => self.region(d.span),
            _ => {}
        }
    }

    /// The witness, the constructors and the members of a type.
    fn second_part(&mut self, decl: &TopDecl) {
        match decl {
            TopDecl::TypeDecl(d) => {
                if let Some(TypeSynonymRhs::Subset { witness, .. }) = &d.rhs {
                    self.witness(witness.as_ref().as_ref());
                }
            }
            TopDecl::Newtype(d) => self.witness(d.witness.as_ref()),
            TopDecl::Datatype(d) => self.region(d.span),
            TopDecl::Iterator(d) => {
                self.region(d.span);
                self.specs(&d.specs, true);
                if let Some(body) = &d.body {
                    self.region(body.span);
                }
            }
            _ => {}
        }
        for member in type_parts(decl).1 {
            if self.refresh || !matches!(member, TopDecl::Const(_)) {
                self.member(member);
            }
        }
    }

    fn witness(&mut self, witness: Option<&Witness>) {
        if let Some(Witness::Expr { expr, .. }) = witness {
            self.region(expr_span(expr));
        }
    }

    fn member(&mut self, decl: &TopDecl) {
        match decl {
            TopDecl::Const(d) => self.region(d.span),
            TopDecl::Function(d) => {
                self.region(d.span);
                self.specs(&d.specs, false);
                if let Some(body) = &d.body {
                    self.region(expr_span(body));
                }
                if let Some(body) = &d.by_method {
                    self.region(body.span);
                }
            }
            TopDecl::Method(d) => {
                self.region(d.span);
                self.specs(&d.specs, true);
                if let Some(body) = &d.body {
                    self.region(body.span);
                }
            }
            _ => {}
        }
    }

    /// The clauses in the order of Dafny. A method resolves `ensures` after `decreases`, when
    /// the out-parameters are in scope.
    fn specs(&mut self, specs: &[SpecClause], is_method: bool) {
        let place = |spec: &SpecClause| match spec {
            SpecClause::Requires { .. } => 0,
            SpecClause::Reads { .. } => 1,
            SpecClause::Modifies { .. } => 2,
            SpecClause::Decreases { .. } => 4,
            SpecClause::Ensures { .. } if is_method => 5,
            SpecClause::Ensures { .. } => 3,
            SpecClause::Invariant { .. } => 6,
        };
        let mut ordered: Vec<&SpecClause> = specs.iter().collect();
        ordered.sort_by_key(|spec| place(spec));
        for spec in ordered {
            let (SpecClause::Requires { span, .. }
            | SpecClause::Reads { span, .. }
            | SpecClause::Modifies { span, .. }
            | SpecClause::Decreases { span, .. }
            | SpecClause::Ensures { span, .. }
            | SpecClause::Invariant { span, .. }) = spec;
            self.region(*span);
        }
    }

    fn type_param_shadows(&mut self, type_params: &[TypeParam], members: &[TopDecl]) {
        for member in members {
            let own = match member {
                TopDecl::Function(d) => &d.type_params,
                TopDecl::Method(d) => &d.type_params,
                _ => continue,
            };
            for (idx, param) in own.iter().enumerate() {
                let is_same = |other: &TypeParam| same_name(&other.name, &param.name);
                if type_params.iter().any(is_same) && !own.iter().take(idx).any(is_same) {
                    let rank = self.rank();
                    self.type_param_ranks.insert(param.span, rank);
                    self.hidden_type_params
                        .push((param.name.name.clone(), param.span));
                }
            }
        }
    }
}

fn same_name(a: &Ident, b: &Ident) -> bool {
    a.name == b.name
}

const fn is_member(decl: &TopDecl) -> bool {
    matches!(
        decl,
        TopDecl::Const(_) | TopDecl::Field(_) | TopDecl::Function(_) | TopDecl::Method(_)
    )
}

/// The type parameters and the members of a type.
fn type_parts(decl: &TopDecl) -> (&[TypeParam], &[TopDecl]) {
    match decl {
        TopDecl::Datatype(d) => (&d.type_params, &d.members),
        TopDecl::Class(d) => (&d.type_params, &d.members),
        TopDecl::Trait(d) => (&d.type_params, &d.members),
        TopDecl::TypeDecl(d) => (&d.type_params, &d.members),
        TopDecl::Newtype(d) => (&d.type_params, &d.members),
        _ => (&[], &[]),
    }
}

/// Does Dafny resolve the body of the function two times? It copies the body of an extreme
/// predicate to the prefix predicate.
#[must_use]
pub const fn has_prefix_copy(kind: FunctionKind) -> bool {
    matches!(
        kind,
        FunctionKind::LeastPredicate | FunctionKind::GreatestPredicate
    )
}
