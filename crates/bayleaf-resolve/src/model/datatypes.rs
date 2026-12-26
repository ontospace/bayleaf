//! Facts about datatype declarations that Dafny computes once per declaration.
//!
//! Dafny does not search the instances of a datatype. It decides once per declaration which
//! constructor gives a default value and which type parameters matter for equality, and then looks
//! only at the type arguments of an instance.

use std::collections::{HashMap, HashSet};
use std::mem;

use bayleaf_core::GeneralTraits;
use bayleaf_syntax::ArrowKind;

use super::hir::{DatatypeCtorHir, DatatypeHir, ResolvedProgram, TraitHir};
use super::scc::tarjan_scc;
use super::types::{DefId, Ty};

/// When the values of a datatype can be compared at run time.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EqualitySupport {
    Never,
    /// If the arguments for the marked type parameters support equality.
    IfArgs(Vec<bool>),
}

#[derive(Debug, Clone)]
struct DatatypeFacts {
    is_codatatype: bool,
    grounding_ctor: usize,
    /// Type parameters that a value built with the grounding constructor needs, or `None` if no
    /// constructor can build a value.
    grounding_params: Option<Vec<bool>>,
    /// `None` until the component of the declaration is done.
    equality: Option<EqualitySupport>,
}

#[derive(Debug, Clone, Default)]
pub struct DatatypeRules {
    facts: HashMap<DefId, DatatypeFacts>,
    reference_traits: HashSet<DefId>,
    /// The concrete types of the refined abstract types. Only compiled code uses them: the
    /// verifier checks an abstract module without its refinements.
    refined: HashMap<DefId, Ty>,
}

impl DatatypeRules {
    /// `has_witness` tells whether a subset type declares a witness expression.
    #[must_use]
    pub fn new(
        program: &ResolvedProgram,
        general_traits: GeneralTraits,
        has_witness: impl Fn(DefId) -> bool,
    ) -> Self {
        Self::with_refinements(program, general_traits, has_witness, HashMap::new())
    }

    /// The rules for compiled code, where the refined abstract types are concrete.
    #[must_use]
    pub fn for_compilation(
        program: &ResolvedProgram,
        general_traits: GeneralTraits,
        has_witness: impl Fn(DefId) -> bool,
    ) -> Self {
        let refined = program.refined_opaque_tys.clone();
        Self::with_refinements(program, general_traits, has_witness, refined)
    }

    fn with_refinements(
        program: &ResolvedProgram,
        general_traits: GeneralTraits,
        has_witness: impl Fn(DefId) -> bool,
        refined: HashMap<DefId, Ty>,
    ) -> Self {
        let datatypes: Vec<&DatatypeHir> = program.datatypes.iter().collect();
        let index: HashMap<DefId, usize> = datatypes
            .iter()
            .enumerate()
            .map(|(i, dt)| (dt.id, i))
            .collect();
        let edges: Vec<Vec<usize>> = datatypes
            .iter()
            .map(|dt| {
                let mut targets = Vec::new();
                if !dt.is_codatatype {
                    // Dafny finishes the imported modules first.
                    for ty in field_types(dt) {
                        add_imported(ty, dt, &datatypes, &index, &mut targets);
                    }
                    for ty in field_types(dt) {
                        for_each_refined(ty, &refined, &mut |concrete| {
                            add_imported(concrete, dt, &datatypes, &index, &mut targets);
                        });
                    }
                    for ty in field_types(dt) {
                        add_dependencies(ty, dt, &datatypes, &index, &mut targets);
                    }
                }
                targets
            })
            .collect();

        let mut rules = Self {
            facts: datatypes
                .iter()
                .map(|dt| {
                    let first_ghost = dt.ctors.iter().position(|c| c.is_ghost);
                    let facts = DatatypeFacts {
                        is_codatatype: dt.is_codatatype,
                        grounding_ctor: first_ghost.unwrap_or(0),
                        grounding_params: None,
                        equality: dt.is_codatatype.then_some(EqualitySupport::Never),
                    };
                    (dt.id, facts)
                })
                .collect(),
            reference_traits: reference_traits(&program.traits, general_traits),
            refined,
        };
        // Components come with their dependencies first. The order in a component is also that of
        // Dafny; it can decide which constructor is found first.
        for component in tarjan_scc(datatypes.len(), &edges) {
            let component: Vec<&DatatypeHir> = component
                .into_iter()
                .map(|i| datatypes[i])
                .filter(|dt| !dt.is_codatatype)
                .collect();
            rules.find_grounding_ctors(&component, &has_witness);
            rules.find_equality_support(&component);
        }
        rules
    }

    /// The constructor that Dafny uses for a default value, or `None` if no constructor of an
    /// inductive datatype can build a value.
    #[must_use]
    pub fn usable_grounding_ctor<'d>(&self, dt: &'d DatatypeHir) -> Option<&'d DatatypeCtorHir> {
        let facts = self.facts.get(&dt.id)?;
        if !facts.is_codatatype && facts.grounding_params.is_none() {
            return None;
        }
        dt.ctors.get(facts.grounding_ctor)
    }

    /// Whether the values of the trait are references. With `--general-traits`, not all are.
    #[must_use]
    pub fn is_reference_trait(&self, id: DefId) -> bool {
        self.reference_traits.contains(&id)
    }

    #[must_use]
    pub fn equality(&self, id: DefId) -> Option<&EqualitySupport> {
        self.facts.get(&id)?.equality.as_ref()
    }

    fn find_grounding_ctors(
        &mut self,
        component: &[&DatatypeHir],
        has_witness: &impl Fn(DefId) -> bool,
    ) {
        let mut open: Vec<&DatatypeHir> = component.to_vec();
        loop {
            let before = open.len();
            open.retain(|dt| {
                let mut best: Option<(usize, HashSet<u32>)> = None;
                for (i, ctor) in dt.ctors.iter().enumerate() {
                    let mut used = HashSet::new();
                    let is_constructible = ctor
                        .params
                        .iter()
                        .all(|p| self.can_construct(&p.ty, has_witness, &mut used));
                    let is_better = best.as_ref().is_none_or(|(b, b_used)| {
                        (!dt.ctors[*b].is_ghost && ctor.is_ghost) || used.len() < b_used.len()
                    });
                    if is_constructible && is_better {
                        best = Some((i, used));
                    }
                }
                let (Some((ctor, used)), Some(facts)) = (best, self.facts.get_mut(&dt.id)) else {
                    return true;
                };
                facts.grounding_ctor = ctor;
                facts.grounding_params = Some(
                    dt.type_params
                        .iter()
                        .map(|p| used.contains(&p.id))
                        .collect(),
                );
                false
            });
            if open.is_empty() || open.len() == before {
                return;
            }
        }
    }

    /// Whether a value of `ty` can be built, if each type parameter added to `used` has a value.
    fn can_construct(
        &self,
        ty: &Ty,
        has_witness: &impl Fn(DefId) -> bool,
        used: &mut HashSet<u32>,
    ) -> bool {
        match ty {
            Ty::TypeParam { id, .. } => {
                used.insert(*id);
                true
            }
            Ty::Ghost(t) => self.can_construct(t, has_witness, used),
            Ty::Tuple(es) => es.iter().all(|e| self.can_construct(e, has_witness, used)),
            Ty::Arrow {
                kind: ArrowKind::Pure,
                ret,
                ..
            } => self.can_construct(ret, has_witness, used),
            Ty::Subset { id, args, base, .. } => {
                if has_witness(*id) {
                    for a in args {
                        add_type_params(a, used);
                    }
                    true
                } else {
                    self.can_construct(base, has_witness, used)
                }
            }
            Ty::Datatype { id, args, .. } => {
                let Some(facts) = self.facts.get(id) else {
                    return true;
                };
                if facts.is_codatatype {
                    for a in args {
                        add_type_params(a, used);
                    }
                    return true;
                }
                facts.grounding_params.as_ref().is_some_and(|params| {
                    params
                        .iter()
                        .zip(args)
                        .all(|(&needed, a)| !needed || self.can_construct(a, has_witness, used))
                })
            }
            // The concrete type has the type parameters of its own declaration. If it needs one of
            // them, count all arguments: the program does not say which parameter belongs to which.
            Ty::Opaque { id, args, .. } => self.refined.get(id).is_none_or(|concrete| {
                let mut own = HashSet::new();
                self.can_construct(concrete, has_witness, &mut own)
                    && (own.is_empty()
                        || args
                            .iter()
                            .all(|a| self.can_construct(a, has_witness, used)))
            }),
            // Null is a value only of a reference type.
            Ty::Trait { id, .. } => self.is_reference_trait(*id),
            _ => true,
        }
    }

    fn find_equality_support(&mut self, component: &[&DatatypeHir]) {
        let is_never = component.iter().any(|dt| {
            dt.ctors.iter().any(|c| {
                c.is_ghost
                    || c.params
                        .iter()
                        .any(|p| p.is_ghost || self.never_supports_equality(&p.ty))
            })
        });
        let mut needed = HashSet::new();
        if !is_never {
            for ty in component.iter().flat_map(|dt| field_types(dt)) {
                self.add_equality_params(ty, &mut needed);
            }
            Self::propagate_equality_params(component, &mut needed);
        }
        for dt in component {
            let support = if is_never {
                EqualitySupport::Never
            } else {
                let is_needed = dt.type_params.iter().map(|p| needed.contains(&p.id));
                EqualitySupport::IfArgs(is_needed.collect())
            };
            if let Some(facts) = self.facts.get_mut(&dt.id) {
                facts.equality = Some(support);
            }
        }
    }

    /// Whether no choice of type arguments makes `ty` support equality.
    fn never_supports_equality(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Arrow { .. } | Ty::Ghost(_) => true,
            Ty::Seq(t) | Ty::Set(t) | Ty::MultiSet(t) => self.never_supports_equality(t),
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.never_supports_equality(k) || self.never_supports_equality(v)
            }
            Ty::Tuple(es) => es.iter().any(|e| self.never_supports_equality(e)),
            Ty::Subset { base, .. } | Ty::Newtype { base, .. } => {
                self.never_supports_equality(base)
            }
            Ty::Datatype { id, args, .. } => match self.equality(*id) {
                Some(EqualitySupport::Never) => true,
                Some(EqualitySupport::IfArgs(needed)) => needed
                    .iter()
                    .zip(args)
                    .any(|(&n, a)| n && self.never_supports_equality(a)),
                // In the same component, only the declaration counts.
                None => false,
            },
            _ => false,
        }
    }

    /// Add the type parameters that must support equality for `ty` to support it.
    fn add_equality_params(&self, ty: &Ty, needed: &mut HashSet<u32>) {
        match ty {
            Ty::TypeParam { id, .. } => {
                needed.insert(*id);
            }
            // Dafny infers `(==)` for a parameter used as set element or map key.
            Ty::Seq(t) | Ty::Set(t) | Ty::MultiSet(t) => self.add_equality_params(t, needed),
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.add_equality_params(k, needed);
                self.add_equality_params(v, needed);
            }
            Ty::Tuple(es) => es.iter().for_each(|e| self.add_equality_params(e, needed)),
            Ty::Subset { base, .. } | Ty::Newtype { base, .. } => {
                self.add_equality_params(base, needed);
            }
            Ty::Datatype { id, args, .. } => {
                if let Some(EqualitySupport::IfArgs(marks)) = self.equality(*id) {
                    for (_, a) in marks.iter().zip(args).filter(|(n, _)| **n) {
                        self.add_equality_params(a, needed);
                    }
                }
            }
            _ => {}
        }
    }

    /// Pass the needed type parameters through fields whose type is in the same component.
    fn propagate_equality_params(component: &[&DatatypeHir], needed: &mut HashSet<u32>) {
        let by_id: HashMap<DefId, &DatatypeHir> = component.iter().map(|dt| (dt.id, *dt)).collect();
        let mut users: HashMap<u32, Vec<u32>> = HashMap::new();
        for ty in component.iter().flat_map(|dt| field_types(dt)) {
            if let Ty::Datatype { id, args, .. } = ty.unwrap_subset_base()
                && let Some(dt) = by_id.get(id)
            {
                for (param, arg) in dt.type_params.iter().zip(args) {
                    if let Ty::TypeParam { id, .. } = arg {
                        users.entry(param.id).or_default().push(*id);
                    }
                }
            }
        }
        let mut open: Vec<u32> = needed.iter().copied().collect();
        while let Some(param) = open.pop() {
            for &user in users.get(&param).into_iter().flatten() {
                if needed.insert(user) {
                    open.push(user);
                }
            }
        }
    }
}

/// How a type can give a value without an initializer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DefaultValue {
    /// The type may be empty.
    None,
    /// The type has a value, but compiled code cannot make it.
    Ghost,
    Compiled,
}

/// What [`has_default`] must know about declarations.
pub trait DefaultValues {
    fn rules(&self) -> &DatatypeRules;
    /// `None` if the current module cannot see the constructors.
    fn datatype(&self, id: DefId) -> Option<&DatatypeHir>;
    /// The answer for a type parameter, an opaque type, a subset type or a newtype.
    fn declared(&self, ty: &Ty) -> DefaultValue;
}

/// Whether `ty` has a default value that is at least `needed`, by the rule of Dafny.
///
/// A datatype has a default if the fields of its grounding constructor have one. A codatatype may
/// contain itself, but not with other type arguments: Dafny gives up in that case.
pub fn has_default(decls: &impl DefaultValues, ty: &Ty, needed: DefaultValue) -> bool {
    let mut walk = DefaultWalk {
        decls,
        seen: HashSet::new(),
        path: Vec::new(),
        codata_args: HashMap::new(),
        has_two_instances: false,
        follows_paths: false,
        budget: 1 << 20,
    };
    if !walk.holds(ty, needed) {
        return false;
    }
    if !walk.has_two_instances {
        return true;
    }
    // A path can connect two instances of one codatatype and be hidden by an earlier visit.
    walk.follows_paths = true;
    walk.seen.clear();
    walk.holds(ty, needed)
}

struct DefaultWalk<'a, D> {
    decls: &'a D,
    /// Instances that need no second visit: ever, or on the current path if `follows_paths`.
    seen: HashSet<(DefId, Vec<Ty>, DefaultValue)>,
    /// The codatatypes on the current path, with arguments from [`without_constraints`].
    path: Vec<(DefId, Vec<Ty>)>,
    codata_args: HashMap<DefId, Vec<Ty>>,
    has_two_instances: bool,
    follows_paths: bool,
    /// Limit for the total size of the visited instances. Only artificial types reach it.
    budget: usize,
}

impl<D: DefaultValues> DefaultWalk<'_, D> {
    fn holds(&mut self, ty: &Ty, needed: DefaultValue) -> bool {
        match ty {
            Ty::Class { nullable, .. } | Ty::Trait { nullable, .. } | Ty::Object { nullable } => {
                *nullable
            }
            Ty::Field => false,
            Ty::Tuple(es) => es.iter().all(|e| self.holds(e, needed)),
            Ty::Ghost(t) => self.holds(t, needed.min(DefaultValue::Ghost)),
            Ty::Arrow {
                kind: ArrowKind::Pure,
                ret,
                ..
            } => self.holds(ret, needed),
            Ty::TypeParam { .. } | Ty::Opaque { .. } | Ty::Subset { .. } | Ty::Newtype { .. } => {
                self.decls.declared(ty) >= needed
            }
            Ty::Datatype { id, args, .. } => {
                let decls = self.decls;
                decls
                    .datatype(*id)
                    .is_some_and(|dt| self.instance_holds(dt, args, needed))
            }
            _ => true,
        }
    }

    fn instance_holds(&mut self, dt: &DatatypeHir, args: &[Ty], needed: DefaultValue) -> bool {
        let rules = self.decls.rules();
        let Some(ctor) = rules.usable_grounding_ctor(dt) else {
            return false;
        };
        let size = 1 + args.iter().map(ty_size).sum::<usize>();
        let Some(budget) = self.budget.checked_sub(size) else {
            return false;
        };
        self.budget = budget;
        if dt.is_codatatype {
            let first_args = self
                .codata_args
                .entry(dt.id)
                .or_insert_with(|| args.to_vec());
            self.has_two_instances |= first_args != args;
            let args: Vec<Ty> = args.iter().map(without_constraints).collect();
            if let Some((_, on_path)) = self.path.iter().find(|(id, _)| *id == dt.id) {
                return *on_path == args;
            }
            self.path.push((dt.id, args));
        }
        let is_new = self.seen.insert((dt.id, args.to_vec(), needed));
        let ok = !is_new || self.fields_hold(dt, ctor, args, needed);
        if dt.is_codatatype {
            self.path.pop();
        }
        ok
    }

    fn fields_hold(
        &mut self,
        dt: &DatatypeHir,
        ctor: &DatatypeCtorHir,
        args: &[Ty],
        needed: DefaultValue,
    ) -> bool {
        let outer = (self.follows_paths && dt.is_codatatype).then(|| mem::take(&mut self.seen));
        let mapping: Vec<(u32, Ty)> = dt
            .type_params
            .iter()
            .map(|p| p.id)
            .zip(args.iter().cloned())
            .collect();
        let ok = ctor.params.iter().all(|p| {
            let needed = if p.is_declared_ghost {
                needed.min(DefaultValue::Ghost)
            } else {
                needed
            };
            self.holds(&p.ty.substitute_params(&mapping), needed)
        });
        if let Some(outer) = outer {
            self.seen = outer;
        }
        ok
    }
}

/// Dafny ignores constraints when it compares the instances of a codatatype.
fn without_constraints(ty: &Ty) -> Ty {
    match ty.unwrap_subset_base() {
        Ty::Nat => Ty::Int,
        base => {
            let mut plain = base.map_children(&mut without_constraints);
            match &mut plain {
                Ty::Class { nullable, .. }
                | Ty::Trait { nullable, .. }
                | Ty::Array { nullable, .. }
                | Ty::Object { nullable } => *nullable = true,
                Ty::Arrow { kind, .. } => *kind = ArrowKind::Pure,
                _ => {}
            }
            plain
        }
    }
}

fn ty_size(ty: &Ty) -> usize {
    let mut size = 1;
    for_each_part(ty, &mut |part| size += ty_size(part));
    size
}

/// The traits whose values are references. In legacy mode, these are all traits.
pub(crate) fn reference_traits(
    traits: &[TraitHir],
    general_traits: GeneralTraits,
) -> HashSet<DefId> {
    if general_traits == GeneralTraits::Legacy {
        return traits.iter().map(|t| t.id).collect();
    }
    let mut found = HashSet::new();
    loop {
        let before = found.len();
        for t in traits {
            let is_reference = t.extends.iter().any(|e| match e.unwrap_subset_base() {
                Ty::Object { .. } => true,
                Ty::Trait { id, .. } => found.contains(id),
                _ => false,
            });
            if is_reference {
                found.insert(t.id);
            }
        }
        if found.len() == before {
            return found;
        }
    }
}

fn field_types(dt: &DatatypeHir) -> impl Iterator<Item = &Ty> {
    dt.ctors.iter().flat_map(|c| &c.params).map(|p| &p.ty)
}

/// The dependencies of `dt` in its own module: the type of a field if it is an inductive datatype,
/// and then its type arguments. Dafny does not look into other types, for example `seq`.
fn add_dependencies(
    ty: &Ty,
    dt: &DatatypeHir,
    datatypes: &[&DatatypeHir],
    index: &HashMap<DefId, usize>,
    out: &mut Vec<usize>,
) {
    if let Ty::Datatype { id, args, .. } = ty.unwrap_subset_base()
        && let Some(&i) = index.get(id)
        && !datatypes[i].is_codatatype
        && datatypes[i].module_path == dt.module_path
    {
        out.push(i);
        for arg in args {
            add_dependencies(arg, dt, datatypes, index, out);
        }
    }
}

fn add_imported(
    ty: &Ty,
    dt: &DatatypeHir,
    datatypes: &[&DatatypeHir],
    index: &HashMap<DefId, usize>,
    out: &mut Vec<usize>,
) {
    if let Ty::Datatype { id, .. } = ty
        && let Some(&i) = index.get(id)
        && datatypes[i].module_path != dt.module_path
    {
        out.push(i);
    }
    for_each_part(ty, &mut |part| {
        add_imported(part, dt, datatypes, index, out);
    });
}

fn for_each_refined(ty: &Ty, refined: &HashMap<DefId, Ty>, f: &mut dyn FnMut(&Ty)) {
    if let Ty::Opaque { id, .. } = ty
        && let Some(concrete) = refined.get(id)
    {
        f(concrete);
    }
    for_each_part(ty, &mut |part| for_each_refined(part, refined, f));
}

fn add_type_params(ty: &Ty, used: &mut HashSet<u32>) {
    if let Ty::TypeParam { id, .. } = ty {
        used.insert(*id);
    }
    for_each_part(ty, &mut |part| add_type_params(part, used));
}

fn for_each_part(ty: &Ty, f: &mut dyn FnMut(&Ty)) {
    match ty {
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Ghost(t) => f(t),
        Ty::Array { elem, .. } => f(elem),
        Ty::Newtype { base, .. } => f(base),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            f(k);
            f(v);
        }
        Ty::Tuple(es) => es.iter().for_each(f),
        Ty::Arrow { params, ret, .. } => {
            params.iter().for_each(&mut *f);
            f(ret);
        }
        Ty::Subset { base, args, .. } => {
            f(base);
            args.iter().for_each(f);
        }
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => args.iter().for_each(f),
        _ => {}
    }
}
