//! Facts about datatype declarations that Dafny computes once per declaration.
//!
//! Dafny does not search the instances of a datatype. It decides once per declaration which
//! constructor gives a default value and which type parameters matter for equality, and then looks
//! only at the type arguments of an instance.

use std::collections::{BTreeSet, HashMap, HashSet};

use bayleaf_syntax::ArrowKind;

use super::hir::{DatatypeCtorHir, DatatypeFieldHir, DatatypeHir};
use super::types::{DefId, Ty};
use crate::passes::decl_resolve::tarjan_scc;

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
}

impl DatatypeRules {
    /// `has_witness` tells whether a subset type declares a witness expression.
    #[must_use]
    pub fn new<'a>(
        datatypes: impl IntoIterator<Item = &'a DatatypeHir>,
        has_witness: impl Fn(DefId) -> bool,
    ) -> Self {
        let datatypes: Vec<&DatatypeHir> = datatypes.into_iter().collect();
        let index: HashMap<DefId, usize> = datatypes
            .iter()
            .enumerate()
            .map(|(i, dt)| (dt.id, i))
            .collect();
        let edges: Vec<Vec<usize>> = datatypes
            .iter()
            .map(|dt| {
                let mut targets = BTreeSet::new();
                if !dt.is_codatatype {
                    for ty in field_types(dt) {
                        collect_inductive(ty, &datatypes, &index, &mut targets);
                    }
                }
                targets.into_iter().collect()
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
        };
        // Components come with their dependencies first.
        for mut component in tarjan_scc(datatypes.len(), &edges) {
            component.sort_unstable();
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

    /// The constructor that Dafny uses for a default value.
    #[must_use]
    pub fn grounding_ctor<'d>(&self, dt: &'d DatatypeHir) -> Option<&'d DatatypeCtorHir> {
        dt.ctors.get(self.facts.get(&dt.id)?.grounding_ctor)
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
                    args.iter().for_each(|a| add_type_params(a, used));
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
                    args.iter().for_each(|a| add_type_params(a, used));
                    return true;
                }
                facts.grounding_params.as_ref().is_some_and(|params| {
                    params
                        .iter()
                        .zip(args)
                        .all(|(&needed, a)| !needed || self.can_construct(a, has_witness, used))
                })
            }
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
            self.propagate_equality_params(component, &mut needed);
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
            Ty::Seq(t) | Ty::Map(_, t) => self.never_supports_equality(t),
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
            // A map domain supports equality in any case.
            Ty::Seq(t) | Ty::Map(_, t) => self.add_equality_params(t, needed),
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
    fn propagate_equality_params(&self, component: &[&DatatypeHir], needed: &mut HashSet<u32>) {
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

/// Visits a type through the grounding constructors, each datatype instance once.
///
/// A codatatype may contain itself, but not with other type arguments: Dafny gives up in that
/// case. Because an instance is visited once, a path between two instances of one codatatype can
/// stay hidden, so [`holds_for_grounding_ctors`] also starts at each of them.
#[derive(Default)]
pub struct GroundingWalk {
    seen: HashMap<DefId, HashSet<Vec<Ty>>>,
    codatatypes: HashSet<DefId>,
    on_path: HashSet<DefId>,
}

impl GroundingWalk {
    /// Whether `holds` accepts all fields of the grounding constructor for the instance `args`.
    pub fn visit(
        &mut self,
        rules: &DatatypeRules,
        dt: &DatatypeHir,
        args: &[Ty],
        mut holds: impl FnMut(&DatatypeFieldHir, &Ty, &mut Self) -> bool,
    ) -> bool {
        let Some(ctor) = rules.grounding_ctor(dt) else {
            return false;
        };
        let instances = self.seen.entry(dt.id).or_default();
        let is_new = instances.insert(args.to_vec());
        if dt.is_codatatype && self.on_path.contains(&dt.id) {
            return !is_new;
        }
        if !is_new {
            return true;
        }
        if dt.is_codatatype {
            self.codatatypes.insert(dt.id);
            self.on_path.insert(dt.id);
        }
        let mapping: Vec<(u32, Ty)> = dt
            .type_params
            .iter()
            .map(|p| p.id)
            .zip(args.iter().cloned())
            .collect();
        let ok = ctor
            .params
            .iter()
            .all(|p| holds(p, &p.ty.substitute_params(&mapping), self));
        if dt.is_codatatype {
            self.on_path.remove(&dt.id);
        }
        ok
    }
}

/// Decide a query that holds for a datatype if it holds for the fields of its grounding
/// constructor. `holds` must use [`GroundingWalk::visit`] for datatypes.
pub fn holds_for_grounding_ctors(
    ty: &Ty,
    mut holds: impl FnMut(&Ty, &mut GroundingWalk) -> bool,
) -> bool {
    let mut walk = GroundingWalk::default();
    if !holds(ty, &mut walk) {
        return false;
    }
    let GroundingWalk {
        mut seen,
        codatatypes,
        ..
    } = walk;
    codatatypes
        .into_iter()
        .filter_map(|id| seen.remove(&id).map(|instances| (id, instances)))
        .filter(|(_, instances)| instances.len() > 1)
        .flat_map(|(id, instances)| instances.into_iter().map(move |args| (id, args)))
        .all(|(id, args)| {
            let name = String::new();
            let instance = Ty::Datatype { id, name, args };
            holds(&instance, &mut GroundingWalk::default())
        })
}

fn field_types(dt: &DatatypeHir) -> impl Iterator<Item = &Ty> {
    dt.ctors.iter().flat_map(|c| &c.params).map(|p| &p.ty)
}

fn collect_inductive(
    ty: &Ty,
    datatypes: &[&DatatypeHir],
    index: &HashMap<DefId, usize>,
    out: &mut BTreeSet<usize>,
) {
    if let Ty::Datatype { id, .. } = ty
        && let Some(&i) = index.get(id)
        && !datatypes[i].is_codatatype
    {
        out.insert(i);
    }
    for_each_part(ty, &mut |part| {
        collect_inductive(part, datatypes, index, out)
    });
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
