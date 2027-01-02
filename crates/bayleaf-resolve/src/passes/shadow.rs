//! The warnings of `--warn-shadowing`, and the order in which Dafny reports resolver warnings.
//!
//! Dafny resolves the declarations of a module in source order, but this resolver visits all
//! functions before all methods. So the warnings are sorted after resolution.

use std::collections::{HashMap, HashSet};
use std::ops::Range;

use bayleaf_core::{Diagnostic, FileId, Span};
use bayleaf_syntax::{
    Attribute, Expr, FunctionKind, Ident, LoadedUnit, MethodDecl, MethodKind, ModuleDecl,
    SpecClause, TopDecl, TypeExpr, TypeParam, TypeSynonymRhs, Witness, expr_span,
};

use crate::model::scope::{LocalScope, ResolverCtx};
use crate::passes::decl_resolve::{ModuleSpans, attr_bool};
use crate::passes::redundant_branches::RedundantBranches;
use crate::passes::warnings::attr_name_span;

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

/// The steps of Dafny that found the errors. It does not use the places in the list of errors,
/// because the errors of skipped modules go away.
pub struct ErrorPhases {
    /// The errors that the first step for a module did not find.
    late: HashSet<(Span, String)>,
    /// The errors about the bodies and clauses of members.
    bodies: HashSet<(Span, String)>,
}

impl ErrorPhases {
    /// `resolver` is the number of errors that the first step for a module found, and `bodies` are
    /// those about the bodies and clauses of members.
    #[must_use]
    pub fn new(errors: &[Diagnostic], resolver: usize, bodies: Range<usize>) -> Self {
        let collect = |errors: Option<&[Diagnostic]>| {
            (errors.into_iter().flatten())
                .map(|error| (error.span, error.message.clone()))
                .collect()
        };
        Self {
            late: collect(errors.get(resolver..)),
            bodies: collect(errors.get(bodies)),
        }
    }

    fn is_late(&self, error: &Diagnostic) -> bool {
        self.late.contains(&(error.span, error.message.clone()))
    }

    /// The places of the errors about bodies in the list.
    fn body_range(&self, errors: &[Diagnostic]) -> Range<usize> {
        let is_body =
            |error: &Diagnostic| self.bodies.contains(&(error.span, error.message.clone()));
        let start = errors.iter().position(is_body).unwrap_or(0);
        let end = errors.iter().rposition(is_body).map_or(0, |last| last + 1);
        start..end
    }
}

/// The warnings that Dafny gives after it resolved a whole module.
pub struct LateWarnings {
    pub triggers: Vec<Diagnostic>,
    /// About the cases that no value reaches.
    pub matches: RedundantBranches,
    /// About unusual indentation.
    pub precedence: Vec<(Span, Diagnostic)>,
    pub phases: ErrorPhases,
    /// The locations of the datatypes without a value.
    pub empty_datatypes: HashSet<Span>,
    /// The attribute that `{:timeLimitMultiplier}` replaces.
    pub limit: &'static str,
    pub inference: Vec<Diagnostic>,
    pub loops: Vec<Diagnostic>,
    pub induction: Vec<Diagnostic>,
    pub constructors: Vec<Diagnostic>,
    pub linter: Vec<Diagnostic>,
}

/// Reports the type parameters of members that hide a type parameter of the enclosing type, and
/// puts all warnings in the order of Dafny.
///
/// The result in `ctx.warnings` has also the errors, at their places between the warnings.
#[allow(clippy::too_many_lines)]
pub fn finish_warnings(
    ctx: &mut ResolverCtx,
    units: &[LoadedUnit],
    module_spans: &ModuleSpans,
    late: LateWarnings,
) {
    let mut order = Order {
        refresh: ctx.type_system_refresh,
        empty_datatypes: late.empty_datatypes,
        limit: late.limit,
        warn_shadowing: ctx.warn_shadowing,
        ..Order::default()
    };
    // The default module comes after the modules that it contains.
    let top: Vec<&TopDecl> = units.iter().flat_map(|unit| &unit.program.decls).collect();
    let mut modules = HashMap::new();
    find_modules(&top, &mut modules);
    for module in (ctx.program.module_order.iter()).filter_map(|name| modules.get(name)) {
        order.module(&module.decls.iter().collect::<Vec<_>>());
        let place = order.module_starts.len();
        let names = module.name.iter().map(|name| (name.span, place));
        order.modules.extend(names);
    }
    order.module(&top);

    if ctx.warn_shadowing {
        for (name, span) in std::mem::take(&mut order.hidden_type_params) {
            ctx.warning(span, format!("Shadowed type-parameter name: {name}"));
        }
    }
    for regions in [
        &mut order.regions,
        &mut order.loop_regions,
        &mut order.rewriter_regions,
    ] {
        for places in regions.values_mut() {
            places.sort_unstable();
        }
    }
    let resolver_warnings = std::mem::take(&mut ctx.warnings);
    let module_warnings = std::mem::take(&mut order.module_warnings);
    let clause_warnings = std::mem::take(&mut ctx.clause_warnings);
    // For each copy of a module, the place of the refining module in the order.
    let copies: Vec<usize> = (ctx.program.refining_modules.iter())
        .map(|name| order.modules.get(name).copied().unwrap_or(0))
        .collect();
    let key = |phase: Phase, at: Span, rank: usize| {
        let copy = (at.file.copy() as usize).checked_sub(1);
        let refining = copy.and_then(|copy| copies.get(copy)).copied();
        // The body of a refined member is merged with the inherited body, and resolved one time.
        let merged = refining.and_then(|module| {
            let name = order.body_names.get(&rank)?;
            order.bodies.get(&(module, name.clone())).copied()
        });
        let (refining, rank) = merged.map_or((refining, rank), |rank| (None, rank));
        let own = || order.module_starts.partition_point(|start| *start <= rank);
        // The members of the refining module come before those of the refined module, and both come
        // before the types.
        let is_copy = refining.is_some();
        (
            refining.unwrap_or_else(own),
            phase,
            (order.segment_of(rank), is_copy),
            rank,
            Phase::Resolver,
            0,
        )
    };
    let prefix_copies = |phase: Phase, rank: usize, warning: &Diagnostic| {
        let copies = order.prefix_copies.iter().filter(|copy| {
            let is_inside = |part: &Span| {
                part.file == warning.span.file.source()
                    && (part.start..part.end).contains(&warning.span.start)
            };
            (copy.phase == Phase::Prefixes || phase == Phase::Resolver)
                && copy.parts.iter().any(is_inside)
        });
        copies
            .map(|copy| {
                let (module, copy_phase, is_copy, copy_rank, ..) =
                    key(copy.phase, warning.span, copy.rank);
                let key = (module, copy_phase, is_copy, copy_rank, phase, rank);
                (key, warning.clone())
            })
            .collect::<Vec<_>>()
    };
    let mut copies = Vec::new();
    for copy in &order.prefix_copies {
        for (name, span) in &copy.hidden {
            let (module, phase, is_copy, rank, step, _) = key(copy.phase, *span, copy.rank);
            let message = format!("Shadowed local-variable name: {name}");
            let warning = Diagnostic::warning(*span, message);
            copies.push(((module, phase, is_copy, rank, step, usize::MAX), warning));
        }
    }
    for warning in &resolver_warnings {
        copies.extend(prefix_copies(
            Phase::Resolver,
            order.rank_of(warning),
            warning,
        ));
    }
    for (phase, warnings) in [
        (Phase::Inference, &late.inference),
        (Phase::Loops, &late.loops),
    ] {
        for warning in warnings {
            let rank = rank_in(&order.loop_regions, warning.span);
            copies.extend(prefix_copies(phase, rank, warning));
        }
    }
    let in_phase = |phase: Phase, warnings: Vec<Diagnostic>| {
        warnings.into_iter().map(move |warning| (phase, warning))
    };
    let rewriters = in_phase(Phase::Matches, late.matches.warnings)
        .chain(in_phase(Phase::Triggers, late.triggers))
        .chain(in_phase(Phase::Induction, late.induction))
        .chain(in_phase(Phase::Constructors, late.constructors))
        .chain(in_phase(Phase::Linter, late.linter));
    let mut ranked: Vec<_> = (resolver_warnings.into_iter())
        .map(|w| (key(Phase::Resolver, w.span, order.rank_of(&w)), w))
        .chain((clause_warnings.into_iter()).map(|(member, w)| {
            let rank = rank_in(&order.regions, member);
            (key(Phase::Resolver, member, rank), w)
        }))
        .chain((late.inference.into_iter()).map(|w| {
            let rank = rank_in(&order.loop_regions, w.span);
            (key(Phase::Inference, w.span, rank), w)
        }))
        .chain((late.loops.into_iter()).map(|w| {
            let rank = rank_in(&order.loop_regions, w.span);
            (key(Phase::Loops, w.span, rank), w)
        }))
        .chain(rewriters.into_iter().map(|(phase, w)| {
            let rank = rank_in(&order.rewriter_regions, w.span);
            (key(phase, w.span, rank), w)
        }))
        .chain((late.precedence.into_iter()).map(|(member, w)| {
            let rank = rank_in(&order.rewriter_regions, member);
            (key(Phase::Precedence, member, rank), w)
        }))
        .chain((module_warnings.into_iter()).map(|(phase, rank, w)| (key(phase, w.span, rank), w)))
        .chain(copies)
        .collect();
    // The later steps for a module need a module without errors.
    let module_of = |error: &Diagnostic| key(Phase::Resolver, error.span, order.rank_of(error)).0;
    let failed: Vec<usize> = ctx.diagnostics.iter().map(module_of).collect();
    let unresolved: Vec<usize> = (ctx.diagnostics.iter())
        .filter(|error| !late.phases.is_late(error))
        .map(module_of)
        .collect();
    let is_skipped = |warning: &Diagnostic| {
        !ctx.skipped_modules.is_empty()
            && ctx
                .skipped_modules
                .contains(&module_spans.module_at(warning.span))
    };
    ranked.retain(|((module, phase, ..), warning)| match phase {
        Phase::Limits | Phase::Exports => true,
        _ if is_skipped(warning) => false,
        Phase::Resolver => true,
        Phase::Inference => !unresolved.contains(module),
        _ => !failed.contains(module),
    });
    ranked.sort_by_key(|(key, _)| *key);
    let mut errors: Vec<_> = (ctx.diagnostics.iter())
        .map(|error| {
            let phase = if late.phases.is_late(error) {
                Phase::Inference
            } else {
                Phase::Resolver
            };
            let (module, phase, segment, rank, ..) = key(phase, error.span, order.rank_of(error));
            ((module, phase, segment, rank), error)
        })
        .collect();
    if let Some(bodies) = errors.get_mut(late.phases.body_range(&ctx.diagnostics)) {
        if ctx.ordering_phases.is_empty() {
            bodies.sort_by_key(|(place, _)| *place);
        } else {
            // Keep the member order. Within each member, report the guarded
            // constraints after direct ones and before their confirmations.
            bodies.sort_by_cached_key(|(place, error)| {
                let phase = ctx
                    .ordering_phases
                    .get(&(error.span, error.message.clone()));
                (*place, phase.copied())
            });
        }
    }
    // The errors keep their order. Each one comes after the warnings about earlier places.
    let mut merged = Vec::with_capacity(ranked.len() + errors.len());
    let mut warnings = ranked.into_iter().peekable();
    for (place, error) in errors {
        while let Some(warning) = warnings.next_if(|(key, warning)| {
            let own = (key.0, key.1, key.2, key.3);
            own < place || own == place && warning.span.start <= error.span.start
        }) {
            merged.push(warning.1);
        }
        merged.push(error.clone());
    }
    merged.extend(warnings.map(|(_, warning)| warning));
    let warnings = merged.into_iter().map(|mut warning| {
        if late.matches.in_statements.contains(&warning.span) {
            warning.span.file = warning.span.file.source();
        }
        warning
    });
    ctx.warnings = warnings.collect();
}

/// Finds all modules in `decls` by their names.
fn find_modules<'a>(decls: &[&'a TopDecl], modules: &mut HashMap<Span, &'a ModuleDecl>) {
    for decl in decls {
        if let TopDecl::Module(module) = decl {
            modules.extend(module.name.last().map(|name| (name.span, module)));
            find_modules(&module.decls.iter().collect::<Vec<_>>(), modules);
        }
    }
}

/// The places of the members and types, first those outside of a type. Tells if a place is in a type.
fn late_regions(decls: &[&TopDecl]) -> Vec<(bool, Span)> {
    let place = |member: &TopDecl| match member {
        TopDecl::Function(d) => Some(d.span),
        TopDecl::Method(d) => Some(d.span),
        TopDecl::Const(d) => Some(d.span),
        _ => None,
    };
    let mut places: Vec<(bool, Span)> = (decls.iter())
        .filter(|decl| is_member(decl))
        .filter_map(|decl| Some((false, place(decl)?)))
        .collect();
    for decl in decls {
        match decl {
            TopDecl::Iterator(d) => places.push((true, d.span)),
            TopDecl::TypeDecl(d) => places.push((true, d.span)),
            TopDecl::Newtype(d) => places.push((true, d.span)),
            TopDecl::Datatype(d) => places.push((true, d.span)),
            _ => {}
        }
        let members = type_parts(decl).1.iter().filter_map(place);
        places.extend(members.map(|at| (true, at)));
    }
    places
}

/// The steps of Dafny for one module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Phase {
    Limits,
    Exports,
    Resolver,
    Inference,
    Loops,
    Prefixes,
    Datatypes,
    OnlyMembers,
    Linter,
    Matches,
    Triggers,
    Induction,
    Constructors,
    Precedence,
}

/// The start and the rank of each part of a file.
type Regions = HashMap<FileId, Vec<(u32, usize)>>;

fn rank_in(regions: &Regions, at: Span) -> usize {
    let Some(regions) = regions.get(&at.file.source()) else {
        return 0;
    };
    let after = regions.partition_point(|(start, _)| *start <= at.start);
    after
        .checked_sub(1)
        .and_then(|idx| regions.get(idx))
        .map_or(0, |(_, rank)| *rank)
}

/// Dafny resolves these parts of a member again as parts of its prefix predicate or prefix lemma.
struct PrefixCopy {
    phase: Phase,
    rank: usize,
    parts: Vec<Span>,
    /// The parameters of a prefix lemma, which the generated `forall` statement in it hides.
    hidden: Vec<(String, Span)>,
}

#[derive(Default)]
struct Order {
    /// The place of each module, by its name in the source.
    modules: HashMap<Span, usize>,
    /// The first rank of each module.
    module_starts: Vec<usize>,
    /// The type and the name of the member that has the body with a rank.
    body_names: HashMap<usize, (String, String)>,
    /// The rank of the body of each member, by the place of the module and the names.
    bodies: HashMap<(usize, (String, String)), usize>,
    /// The type of the present members; empty for members outside of a type.
    owner: String,
    /// The first rank of each step for the members or for the types of a module, with its number.
    segments: Vec<(usize, u8)>,
    refresh: bool,
    next_rank: usize,
    regions: Regions,
    empty_datatypes: HashSet<Span>,
    limit: &'static str,
    warn_shadowing: bool,
    prefix_copies: Vec<PrefixCopy>,
    /// The members in the order of the search for loops without a body.
    loop_regions: Regions,
    /// Warnings about parts of a module, with their ranks.
    module_warnings: Vec<(Phase, usize, Diagnostic)>,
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
        rank_in(&self.regions, warning.span)
    }

    fn rank(&mut self) -> usize {
        self.next_rank += 1;
        self.next_rank
    }

    /// The body of the member `name`.
    fn body(&mut self, name: &str, at: Span) {
        self.region(at);
        let name = (self.owner.clone(), name.to_owned());
        let module = self.module_starts.len();
        self.body_names.insert(self.next_rank, name.clone());
        self.bodies.insert((module, name), self.next_rank);
    }

    /// Starts the step `segment` of the present phase.
    fn segment(&mut self, segment: u8) {
        self.segments.push((self.next_rank + 1, segment));
    }

    fn segment_of(&self, rank: usize) -> u8 {
        let after = self.segments.partition_point(|(start, _)| *start <= rank);
        (after.checked_sub(1))
            .and_then(|idx| self.segments.get(idx))
            .map_or(0, |(_, segment)| *segment)
    }

    fn region(&mut self, at: Span) {
        let rank = self.rank();
        self.regions
            .entry(at.file.source())
            .or_default()
            .push((at.start, rank));
    }

    fn module(&mut self, decls: &[&TopDecl]) {
        self.module_starts.push(self.next_rank + 1);
        self.empty_exports(decls);
        self.resolver_parts(decls);
        self.empty_datatypes(decls);
        for (is_type, at) in late_regions(decls) {
            self.segment(is_type.into());
            let rank = self.rank();
            let regions = self.loop_regions.entry(at.file.source()).or_default();
            regions.push((at.start, rank));
        }
        let own = decls.iter().copied().filter(|decl| is_member(decl));
        let in_types = decls.iter().flat_map(|decl| type_parts(decl).1);
        let members = own.map(|member| (0, member));
        for (segment, member) in members.chain(in_types.map(|member| (1, member))) {
            self.segment(segment);
            self.only_member(Phase::OnlyMembers, member);
            self.time_limit(member);
        }
        for (is_type, at) in late_regions(decls) {
            self.segment(is_type.into());
            let rank = self.rank();
            let regions = self.rewriter_regions.entry(at.file.source()).or_default();
            regions.push((at.start, rank));
        }
    }

    fn module_warning(&mut self, phase: Phase, span: Span, message: impl Into<String>) {
        let rank = self.rank();
        self.module_warnings
            .push((phase, rank, Diagnostic::warning(span, message)));
    }

    /// An export set without a name in it, if a member has the name of the set.
    fn empty_exports(&mut self, decls: &[&TopDecl]) {
        let names: HashSet<&str> = (decls.iter())
            .filter_map(|decl| match decl {
                TopDecl::Function(d) => Some(d.name.name.as_str()),
                TopDecl::Method(d) => d.name.as_ref().map(|name| name.name.as_str()),
                TopDecl::Const(d) => Some(d.name.name.as_str()),
                _ => None,
            })
            .collect();
        for decl in decls {
            if let TopDecl::Export(export) = decl
                && let Some(name) = &export.name
                && export.extends.is_empty()
                && export.provides.is_empty()
                && export.reveals.is_empty()
                && names.contains(name.name.as_str())
            {
                self.module_warning(Phase::Exports, name.span, "this export set is empty (did you perhaps forget the 'provides' or 'reveals' keyword?)");
            }
        }
    }

    fn empty_datatypes(&mut self, decls: &[&TopDecl]) {
        for decl in decls {
            if let TopDecl::Datatype(datatype) = decl
                && self.empty_datatypes.contains(&datatype.span)
            {
                let name = &datatype.name.name;
                self.module_warning(Phase::Datatypes, datatype.name.span, format!("because of cyclic dependencies among constructor argument types, no instances of datatype '{name}' can be constructed"));
            }
        }
    }

    fn time_limit(&mut self, member: &TopDecl) {
        let (attrs, at) = match member {
            TopDecl::Function(d) => (&d.attrs, d.name.span),
            TopDecl::Method(d) => (&d.attrs, d.name.as_ref().map_or(d.span, |name| name.span)),
            _ => return,
        };
        let limit = self.limit;
        let has_multiplier = attrs.iter().any(|attr| {
            attr.name == "timeLimitMultiplier"
                && matches!(&attr.args[..], [Expr::IntLit(value, _)] if !value.trim_matches('0').is_empty())
        });
        if has_multiplier && attrs.iter().any(|attr| attr.name == limit) {
            self.module_warning(
                Phase::Limits,
                at,
                format!("timeLimitMultiplier annotation overrides {limit} annotation"),
            );
        }
    }

    /// A member with `{:only}`. Dafny reports it in two steps.
    fn only_member(&mut self, phase: Phase, member: &TopDecl) {
        let attrs = match member {
            TopDecl::Function(d) => &d.attrs,
            TopDecl::Method(d) => &d.attrs,
            TopDecl::Const(d) => &d.attrs,
            _ => return,
        };
        let is_only = |attr: &&Attribute| {
            attr.name
                == if attr.is_at_attr {
                    "VerifyOnly"
                } else {
                    "only"
                }
        };
        if let Some(attr) = attrs.iter().find(is_only) {
            self.module_warning(phase, attr_name_span(attr), "Members with @VerifyOnly temporarily disable the verification of other members in the entire file");
            if let Some(arg) = attr.args.first() {
                self.module_warning(
                    phase,
                    expr_span(arg),
                    "@VerifyOnly on members does not support arguments",
                );
            }
        }
    }

    /// The parts of one module. Its members outside a type come before its types.
    fn resolver_parts(&mut self, decls: &[&TopDecl]) {
        for decl in decls {
            let (type_params, members) = type_parts(decl);
            self.type_param_shadows(type_params, members);
        }
        let is_type = |decl: &&&TopDecl| !is_member(decl) && !matches!(decl, TopDecl::Module(_));
        let members = || decls.iter().filter(|decl| is_member(decl));
        self.segment(0);
        if self.refresh {
            members().for_each(|decl| self.member(decl));
            self.segment(1);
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
        self.segment(1);
        for decl in decls.iter().filter(is_type) {
            self.first_part(decl);
            for member in type_parts(decl).1 {
                if matches!(member, TopDecl::Const(_)) {
                    self.member(member);
                }
            }
        }
        self.segment(2);
        for decl in members() {
            if matches!(decl, TopDecl::Const(_)) {
                self.only_member(Phase::Resolver, decl);
            } else {
                self.member(decl);
            }
        }
        self.segment(3);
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
        self.owner = match decl {
            TopDecl::Class(d) => d.name.name.clone(),
            TopDecl::Trait(d) => d.name.name.clone(),
            TopDecl::Datatype(d) => d.name.name.clone(),
            TopDecl::Newtype(d) => d.name.name.clone(),
            TopDecl::TypeDecl(d) => d.name.name.clone(),
            _ => String::new(),
        };
        for member in type_parts(decl).1 {
            if self.refresh || !matches!(member, TopDecl::Const(_)) {
                self.member(member);
            } else {
                self.only_member(Phase::Resolver, member);
            }
        }
        self.owner.clear();
    }

    fn witness(&mut self, witness: Option<&Witness>) {
        if let Some(Witness::Expr { expr, .. }) = witness {
            self.region(expr_span(expr));
        }
    }

    fn member(&mut self, decl: &TopDecl) {
        // Only the legacy resolver also warns while resolving the body.
        // Both systems warn when the whole module's members are checked.
        if !self.refresh && !matches!(decl, TopDecl::Const(_)) {
            self.only_member(Phase::Resolver, decl);
        }
        match decl {
            TopDecl::Const(d) => self.region(d.span),
            TopDecl::Function(d) => {
                self.region(d.span);
                self.specs(&d.specs, false);
                if let Some(body) = &d.body {
                    self.body(&d.name.name, expr_span(body));
                }
                if let Some(body) = &d.by_method {
                    self.region(body.span);
                }
                if matches!(
                    d.kind,
                    FunctionKind::LeastPredicate | FunctionKind::GreatestPredicate
                ) {
                    let body = d.body.iter().map(expr_span);
                    let parts = d.specs.iter().map(clause_span).chain(body).collect();
                    self.prefix_copy(Phase::Resolver, parts, Vec::new());
                }
            }
            TopDecl::Method(d) => {
                self.region(d.span);
                self.specs(&d.specs, true);
                if let Some(body) = &d.body {
                    let name = d.name.as_ref().map_or("_ctor", |name| &name.name);
                    self.body(name, body.span);
                }
                self.prefix_lemma(d);
            }
            _ => {}
        }
    }

    fn prefix_copy(&mut self, phase: Phase, parts: Vec<Span>, hidden: Vec<(String, Span)>) {
        let rank = self.rank();
        self.prefix_copies.push(PrefixCopy {
            phase,
            rank,
            parts,
            hidden,
        });
    }

    /// The body of a prefix lemma, and the clauses that depend on the kind, come later.
    fn prefix_lemma(&mut self, lemma: &MethodDecl) {
        let is_least = match lemma.kind {
            MethodKind::LeastLemma => true,
            MethodKind::GreatestLemma => false,
            _ => return,
        };
        let is_late = |spec: &&SpecClause| match spec {
            SpecClause::Requires { .. } => is_least,
            SpecClause::Ensures { .. } => !is_least,
            _ => false,
        };
        let (late, early): (Vec<_>, Vec<_>) = lemma.specs.iter().partition(is_late);
        self.prefix_copy(
            Phase::Resolver,
            early.into_iter().map(clause_span).collect(),
            Vec::new(),
        );
        let body = lemma.body.iter().map(|body| body.span);
        let late = late.into_iter().map(clause_span).chain(body).collect();
        let warns = attr_bool(&lemma.attrs, "warnShadowing").unwrap_or(self.warn_shadowing)
            && lemma.body.is_some()
            && !matches!(&lemma.k_type, Some(TypeExpr::Primitive(name, _)) if name == "nat");
        let names = lemma.params.iter().filter_map(|param| param.name.as_ref());
        let hidden = names
            .filter(|_| warns)
            .map(|name| (name.name.clone(), name.span));
        self.prefix_copy(Phase::Prefixes, late, hidden.collect());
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
            self.region(clause_span(spec));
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

const fn clause_span(spec: &SpecClause) -> Span {
    let (SpecClause::Requires { span, .. }
    | SpecClause::Reads { span, .. }
    | SpecClause::Modifies { span, .. }
    | SpecClause::Decreases { span, .. }
    | SpecClause::Ensures { span, .. }
    | SpecClause::Invariant { span, .. }) = spec;
    *span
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
