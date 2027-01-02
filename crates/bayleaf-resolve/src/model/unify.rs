use std::collections::HashSet;

use bayleaf_syntax::ArrowKind;

use crate::model::types::{DefId, Ty};

/// Union-find type unification engine matching Dafny's legacy `TypeProxy` semantics.
#[derive(Debug, Default, Clone)]
pub struct TypeUnifier {
    bindings: Vec<Option<Ty>>,
    numeric_proxies: HashSet<u32>,
    /// Unannotated binders in the refreshed type system infer a base type.
    bound_proxies: HashSet<u32>,
    /// Positions where pre-type inference can drop the subset constraints of a type argument.
    pub(super) variant_type_arguments: HashSet<(DefId, usize)>,
    /// The numeric proxies that come from real literals.
    real_proxies: HashSet<u32>,
    /// The numeric proxies that come from approximate `~` floating-point literals.
    fp_proxies: HashSet<u32>,
    /// Changes made while a checkpoint is open, oldest first.
    trail: Vec<UndoStep>,
    open_checkpoints: usize,
    /// See `ResolvedProgram::value_traits`.
    pub value_traits: HashSet<DefId>,
}

#[derive(Debug, Clone)]
enum UndoStep {
    Binding { id: u32, previous: Option<Ty> },
    NumericMark(u32),
    BoundMark(u32),
}

/// A state that [`TypeUnifier::rollback`] can restore. Checkpoints must close in LIFO order.
#[derive(Debug)]
#[must_use = "a checkpoint stays open until it is committed or rolled back"]
pub struct UnifierCheckpoint {
    trail_len: usize,
    bindings_len: usize,
}

impl TypeUnifier {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn fresh_proxy(&mut self) -> Ty {
        let id = u32::try_from(self.bindings.len()).unwrap_or(u32::MAX);
        self.bindings.push(None);
        Ty::Proxy(id)
    }

    /// A use in a narrower parameter position creates a well-formedness
    /// obligation. It cannot silently narrow the quantified domain.
    pub fn fresh_bound_proxy(&mut self) -> Ty {
        let proxy = self.fresh_proxy();
        if let Ty::Proxy(id) = proxy {
            self.mark_bound(id);
        }
        proxy
    }

    /// Erase constraints in the domain inferred for an unannotated binder.
    /// A class, array, or invariant argument keeps its exact type arguments.
    fn binder_base_type(&self, ty: &Ty) -> Ty {
        let mut base = match ty {
            Ty::Nat => Ty::Int,
            Ty::Subset { base, .. } => self.binder_base_type(base),
            Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. } | Ty::Newtype { .. } => {
                ty.clone()
            }
            Ty::Datatype { id, .. } | Ty::Opaque { id, .. } => {
                let mut position = 0;
                ty.map_children(&mut |arg| {
                    let index = position;
                    position += 1;
                    if self.variant_type_arguments.contains(&(*id, index)) {
                        self.binder_base_type(arg)
                    } else {
                        arg.clone()
                    }
                })
            }
            _ => ty.map_children(&mut |part| self.binder_base_type(part)),
        };
        match &mut base {
            Ty::Class { nullable, .. } | Ty::Array { nullable, .. } | Ty::Object { nullable } => {
                *nullable = true;
            }
            Ty::Trait { id, nullable, .. } if !self.value_traits.contains(id) => *nullable = true,
            Ty::Arrow { kind, .. } => *kind = ArrowKind::Total,
            _ => {}
        }
        base
    }

    fn mark_bound(&mut self, id: u32) {
        if self.bound_proxies.insert(id) && self.open_checkpoints > 0 {
            self.trail.push(UndoStep::BoundMark(id));
        }
    }

    pub fn fresh_int_proxy(&mut self) -> Ty {
        let proxy = self.fresh_proxy();
        if let Ty::Proxy(id) = proxy {
            self.mark_numeric(id);
        }
        proxy
    }

    /// Start recording changes so that they can be undone.
    /// The type of a real literal, which can still become a newtype, `fp32`, or `fp64`.
    pub fn fresh_real_proxy(&mut self) -> Ty {
        let proxy = self.fresh_int_proxy();
        if let Ty::Proxy(id) = proxy {
            self.real_proxies.insert(id);
        }
        proxy
    }

    /// The type of an approximate `~` floating-point literal (`fp32` or `fp64`, defaulting to `fp64`).
    pub fn fresh_fp_proxy(&mut self) -> Ty {
        let proxy = self.fresh_int_proxy();
        if let Ty::Proxy(id) = proxy {
            self.fp_proxies.insert(id);
        }
        proxy
    }

    /// The type of a number when nothing else is known about it.
    #[must_use]
    pub fn default_number(&self, id: u32) -> Option<Ty> {
        if self.fp_proxies.contains(&id) {
            Some(Ty::Fp64)
        } else if self.real_proxies.contains(&id) {
            Some(Ty::Real)
        } else {
            self.numeric_proxies.contains(&id).then_some(Ty::Int)
        }
    }

    /// Gives `fp64` to open approximate literals and `real` to open real literals.
    pub fn bind_open_reals(&mut self) {
        let mut open_fp: Vec<u32> = self.fp_proxies.iter().copied().collect();
        open_fp.sort_unstable();
        for id in open_fp {
            if let (root, None) = self.follow_proxies(id) {
                self.set_binding(root, Ty::Fp64);
            }
        }
        let mut open: Vec<u32> = self.real_proxies.iter().copied().collect();
        open.sort_unstable();
        for id in open {
            if let (root, None) = self.follow_proxies(id) {
                self.set_binding(root, Ty::Real);
            }
        }
    }

    pub fn checkpoint(&mut self) -> UnifierCheckpoint {
        self.open_checkpoints += 1;
        UnifierCheckpoint {
            trail_len: self.trail.len(),
            bindings_len: self.bindings.len(),
        }
    }

    /// Keep all changes made since `checkpoint`.
    #[allow(clippy::needless_pass_by_value)] // A checkpoint closes only once.
    pub fn commit(&mut self, checkpoint: UnifierCheckpoint) {
        let UnifierCheckpoint { trail_len, .. } = checkpoint;
        debug_assert!(self.trail.len() >= trail_len);
        self.open_checkpoints -= 1;
        // An enclosing checkpoint still needs the recorded changes.
        if self.open_checkpoints == 0 {
            self.trail.clear();
        }
    }

    /// Undo all changes made since `checkpoint`, including the proxies it created.
    #[allow(clippy::needless_pass_by_value)] // A checkpoint closes only once.
    pub fn rollback(&mut self, checkpoint: UnifierCheckpoint) {
        let UnifierCheckpoint {
            trail_len,
            bindings_len,
        } = checkpoint;
        for step in self.trail.drain(trail_len..).rev() {
            match step {
                UndoStep::Binding { id, previous } => {
                    if let Some(slot) = self.bindings.get_mut(id as usize) {
                        *slot = previous;
                    }
                }
                UndoStep::BoundMark(id) => {
                    self.bound_proxies.remove(&id);
                }
                UndoStep::NumericMark(id) => {
                    self.numeric_proxies.remove(&id);
                    self.real_proxies.remove(&id);
                }
            }
        }
        self.bindings.truncate(bindings_len);
        self.open_checkpoints -= 1;
    }

    fn mark_numeric(&mut self, id: u32) {
        if self.numeric_proxies.insert(id) && self.open_checkpoints > 0 {
            self.trail.push(UndoStep::NumericMark(id));
        }
    }

    fn set_binding(&mut self, id: u32, ty: Ty) -> bool {
        let Some(slot) = self.bindings.get_mut(id as usize) else {
            return false;
        };
        let previous = slot.replace(ty);
        if self.open_checkpoints > 0 {
            self.trail.push(UndoStep::Binding { id, previous });
        }
        true
    }

    #[must_use]
    pub fn is_numeric_proxy(&self, id: u32) -> bool {
        self.numeric_proxies.contains(&id)
    }

    /// Whether a type variable, which is not for a number, has no type.
    #[must_use]
    pub fn has_open_proxies(&self) -> bool {
        (0..)
            .zip(&self.bindings)
            .any(|(id, bound)| bound.is_none() && !self.is_numeric_proxy(id))
    }

    /// The type variables of a type. A number has a default type.
    #[must_use]
    pub(crate) fn open_variables(&self, ty: &Ty) -> HashSet<u32> {
        let mut open = HashSet::new();
        if !self.is_open(ty) {
            return open;
        }
        self.resolve(ty).collect_proxy_ids(&mut open);
        open.retain(|id| !self.is_numeric_proxy(*id));
        open
    }

    /// Whether `ty` has a type variable without a type, which is not for a number.
    #[must_use]
    pub fn is_open(&self, ty: &Ty) -> bool {
        if let Ty::Proxy(id) = ty {
            return match self.follow_proxies(*id) {
                (_, Some(bound)) => self.is_open(bound),
                (root, None) => !self.is_numeric_proxy(root),
            };
        }
        let mut is_open = false;
        ty.for_each_child(&mut |child| is_open = is_open || self.is_open(child));
        is_open
    }

    /// Resolve any bound type proxies recursively.
    #[must_use]
    pub fn resolve(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Proxy(id) => match self.follow_proxies(*id) {
                (_, Some(bound)) => self.resolve(bound),
                (root, None) => Ty::Proxy(root),
            },
            _ => ty.map_children(&mut |child| self.resolve(child)),
        }
    }

    fn bind_proxy(&mut self, id: u32, target: &Ty) -> bool {
        let resolved_target = self.resolve(target);
        if matches!(resolved_target, Ty::Proxy(tid) if tid == id) {
            return true;
        }
        if contains_proxy(&resolved_target, id) {
            return false;
        }
        if self.numeric_proxies.contains(&id) {
            let is_fp = self.fp_proxies.contains(&id);
            let is_real = self.real_proxies.contains(&id);
            match resolved_target.unwrap_ghost() {
                Ty::Proxy(tid) => {
                    let other_is_fp = self.fp_proxies.contains(tid);
                    let other_is_real = self.real_proxies.contains(tid);
                    if self.numeric_proxies.contains(tid)
                        && (is_fp || is_real) != (other_is_fp || other_is_real)
                    {
                        return false;
                    }
                    self.mark_numeric(*tid);
                    if is_fp {
                        // Approximate FP wins over plain real when both meet (`~0.1 + 1.0`).
                        self.fp_proxies.insert(*tid);
                        self.real_proxies.remove(tid);
                    } else if is_real && !other_is_fp {
                        self.real_proxies.insert(*tid);
                    }
                }
                t if is_fp => {
                    if !matches!(
                        t.unwrap_newtype_and_subset_base(),
                        Ty::Fp32 | Ty::Fp64 | Ty::Proxy(_) | Ty::Error
                    ) {
                        return false;
                    }
                }
                t if is_real => {
                    if !matches!(
                        t.unwrap_newtype_and_subset_base(),
                        Ty::Real | Ty::Fp32 | Ty::Fp64 | Ty::Proxy(_) | Ty::Error
                    ) {
                        return false;
                    }
                }
                t if t.is_int_family()
                    || matches!(
                        t.unwrap_newtype_and_subset_base(),
                        Ty::Ordinal | Ty::Proxy(_) | Ty::Error
                    ) => {}
                _ => return false,
            }
        }
        if self.bound_proxies.contains(&id) {
            match resolved_target.unwrap_subset_base() {
                Ty::Proxy(other) => self.mark_bound(*other),
                base @ Ty::Newtype { .. } => return self.set_binding(id, base.clone()),
                // A pre-type forgets subset constraints on the arguments
                // too. In particular, a use against seq<nat> does not
                // exclude negative entries from an implicit binder.
                base => return self.set_binding(id, self.binder_base_type(base)),
            }
        }
        self.set_binding(id, resolved_target)
    }

    fn widen_proxy_binding(&mut self, orig: &Ty, other_resolved: &Ty) {
        let Ty::Proxy(id) = orig else { return };
        let (root, bound) = self.follow_proxies(*id);
        let widen = match bound {
            Some(Ty::Nat) => matches!(other_resolved, Ty::Int),
            Some(Ty::Subset { base, .. }) => self.resolve(base) == *other_resolved,
            _ => false,
        };
        if widen {
            self.set_binding(root, other_resolved.clone());
        }
    }

    /// Walk the proxy-to-proxy chain from `id`, returning the last proxy and its concrete binding.
    fn follow_proxies(&self, id: u32) -> (u32, Option<&Ty>) {
        let mut curr = id;
        for _ in 0..self.bindings.len() {
            match self.bindings.get(curr as usize).and_then(Option::as_ref) {
                Some(Ty::Proxy(next)) if *next != curr => curr = *next,
                bound => return (curr, bound),
            }
        }
        (curr, None)
    }

    /// Unify two types structurally, allowing Dafny subtyping (`nat <-> int`, subset <-> base).
    #[allow(clippy::too_many_lines)]
    pub fn unify(&mut self, left: &Ty, right: &Ty) -> bool {
        let lhs = self.resolve(left);
        let rhs = self.resolve(right);
        if matches!(lhs, Ty::Error) || matches!(rhs, Ty::Error) {
            return true;
        }
        self.widen_proxy_binding(left, &rhs);
        self.widen_proxy_binding(right, &lhs);
        match (lhs, rhs) {
            (Ty::Proxy(id), other) | (other, Ty::Proxy(id)) => self.bind_proxy(id, &other),
            (Ty::Trait { id, .. }, Ty::Object { .. })
            | (Ty::Object { .. }, Ty::Trait { id, .. })
                if self.value_traits.contains(&id) =>
            {
                false
            }
            (Ty::Bool, Ty::Bool)
            | (Ty::Field, Ty::Field)
            | (Ty::Int | Ty::Nat, Ty::Int | Ty::Nat)
            | (Ty::Ordinal, Ty::Ordinal)
            | (Ty::Real, Ty::Real)
            | (Ty::Fp32, Ty::Fp32)
            | (Ty::Fp64, Ty::Fp64)
            | (Ty::Char, Ty::Char)
            | (
                Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. } | Ty::Object { .. },
                Ty::Object { .. },
            )
            | (Ty::Object { .. }, Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. }) => true,
            (Ty::BitVec(a), Ty::BitVec(b))
            | (Ty::TypeParam { id: a, .. }, Ty::TypeParam { id: b, .. }) => a == b,
            (Ty::Seq(a), Ty::Seq(b))
            | (Ty::Set(a), Ty::Set(b))
            | (Ty::ISet(a), Ty::ISet(b))
            | (Ty::MultiSet(a), Ty::MultiSet(b))
            | (Ty::Ghost(a), Ty::Ghost(b)) => self.unify(&a, &b),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
                self.unify(&k1, &k2) && self.unify(&v1, &v2)
            }
            (Ty::Tuple(a), Ty::Tuple(b)) => self.unify_all(&a, &b),
            (Ty::Ghost(a), ref b) => self.unify(&a, b),
            (ref a, Ty::Ghost(b)) => self.unify(a, &b),
            (
                Ty::Arrow {
                    params: p1,
                    ret: r1,
                    ..
                },
                Ty::Arrow {
                    params: p2,
                    ret: r2,
                    ..
                },
            ) => {
                let params_match = if p1.len() == p2.len() {
                    self.unify_all(&p1, &p2)
                } else if p1.len() == 1
                    && let Ty::Tuple(ts) = self.resolve(&p1[0])
                    && ts.len() == p2.len()
                {
                    self.unify_all(&ts, &p2)
                } else if p2.len() == 1
                    && let Ty::Tuple(ts) = self.resolve(&p2[0])
                    && ts.len() == p1.len()
                {
                    self.unify_all(&p1, &ts)
                } else {
                    false
                };
                params_match && self.unify(&r1, &r2)
            }
            (
                Ty::Datatype {
                    id: id1, args: a1, ..
                },
                Ty::Datatype {
                    id: id2, args: a2, ..
                },
            )
            | (
                Ty::Opaque {
                    id: id1, args: a1, ..
                },
                Ty::Opaque {
                    id: id2, args: a2, ..
                },
            )
            | (
                Ty::Class {
                    id: id1, args: a1, ..
                },
                Ty::Class {
                    id: id2, args: a2, ..
                },
            )
            | (
                Ty::Trait {
                    id: id1, args: a1, ..
                },
                Ty::Trait {
                    id: id2, args: a2, ..
                },
            ) => id1 == id2 && self.unify_all(&a1, &a2),
            (
                Ty::Subset {
                    id: id1,
                    base: b1,
                    args: a1,
                    ..
                },
                Ty::Subset {
                    id: id2,
                    base: b2,
                    args: a2,
                    ..
                },
            ) => {
                if id1 == id2 && a1.len() == a2.len() {
                    self.unify_all(&a1, &a2)
                } else {
                    self.unify(&b1, &b2)
                }
            }
            (Ty::Subset { base, .. }, other) | (other, Ty::Subset { base, .. }) => {
                self.unify(&base, &other)
            }
            (Ty::Newtype { id: a, .. }, Ty::Newtype { id: b, .. }) => a == b,
            (
                Ty::Array {
                    dims: d1, elem: e1, ..
                },
                Ty::Array {
                    dims: d2, elem: e2, ..
                },
            ) => d1 == d2 && self.unify_invariant(&e1, &e2),
            _ => false,
        }
    }

    fn unify_all_invariant(&mut self, left: &[Ty], right: &[Ty]) -> bool {
        left.len() == right.len()
            && left
                .iter()
                .zip(right)
                .all(|(l, r)| self.unify_invariant(l, r))
    }

    #[allow(clippy::too_many_lines)]
    fn unify_invariant(&mut self, left: &Ty, right: &Ty) -> bool {
        let l = self.resolve(left);
        let r = self.resolve(right);
        if matches!(l, Ty::Proxy(_) | Ty::Error) || matches!(r, Ty::Proxy(_) | Ty::Error) {
            return self.unify(&l, &r);
        }
        match (l, r) {
            (Ty::Bool, Ty::Bool)
            | (Ty::Int, Ty::Int)
            | (Ty::Nat, Ty::Nat)
            | (Ty::Real, Ty::Real)
            | (Ty::Fp32, Ty::Fp32)
            | (Ty::Fp64, Ty::Fp64)
            | (Ty::Char, Ty::Char)
            | (Ty::Ordinal, Ty::Ordinal)
            | (Ty::Field, Ty::Field) => true,
            (Ty::Object { nullable: a }, Ty::Object { nullable: b }) => a == b,
            (Ty::BitVec(a), Ty::BitVec(b))
            | (Ty::TypeParam { id: a, .. }, Ty::TypeParam { id: b, .. }) => a == b,
            (Ty::Newtype { id: a, .. }, Ty::Newtype { id: b, .. }) => a == b,
            (Ty::Seq(a), Ty::Seq(b))
            | (Ty::Set(a), Ty::Set(b))
            | (Ty::ISet(a), Ty::ISet(b))
            | (Ty::MultiSet(a), Ty::MultiSet(b))
            | (Ty::Ghost(a), Ty::Ghost(b)) => self.unify_invariant(&a, &b),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
                self.unify_invariant(&k1, &k2) && self.unify_invariant(&v1, &v2)
            }
            (Ty::Tuple(a), Ty::Tuple(b)) => self.unify_all_invariant(&a, &b),
            (
                Ty::Datatype {
                    id: a, args: a1, ..
                },
                Ty::Datatype {
                    id: b, args: a2, ..
                },
            )
            | (
                Ty::Opaque {
                    id: a, args: a1, ..
                },
                Ty::Opaque {
                    id: b, args: a2, ..
                },
            )
            | (
                Ty::Subset {
                    id: a, args: a1, ..
                },
                Ty::Subset {
                    id: b, args: a2, ..
                },
            ) => a == b && self.unify_all_invariant(&a1, &a2),
            (
                Ty::Class {
                    id: a,
                    args: a1,
                    nullable: n1,
                    ..
                },
                Ty::Class {
                    id: b,
                    args: a2,
                    nullable: n2,
                    ..
                },
            )
            | (
                Ty::Trait {
                    id: a,
                    args: a1,
                    nullable: n1,
                    ..
                },
                Ty::Trait {
                    id: b,
                    args: a2,
                    nullable: n2,
                    ..
                },
            ) => a == b && n1 == n2 && self.unify_all_invariant(&a1, &a2),
            (
                Ty::Array {
                    dims: d1,
                    elem: e1,
                    nullable: n1,
                },
                Ty::Array {
                    dims: d2,
                    elem: e2,
                    nullable: n2,
                },
            ) => d1 == d2 && n1 == n2 && self.unify_invariant(&e1, &e2),
            (
                Ty::Arrow {
                    kind: k1,
                    params: p1,
                    ret: r1,
                },
                Ty::Arrow {
                    kind: k2,
                    params: p2,
                    ret: r2,
                },
            ) => k1 == k2 && self.unify_all_invariant(&p1, &p2) && self.unify_invariant(&r1, &r2),
            _ => false,
        }
    }

    fn unify_all(&mut self, left: &[Ty], right: &[Ty]) -> bool {
        left.len() == right.len() && left.iter().zip(right).all(|(x, y)| self.unify(x, y))
    }
}

fn contains_proxy(ty: &Ty, target: u32) -> bool {
    match ty {
        Ty::Proxy(id) => *id == target,
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Array { elem: t, .. }
        | Ty::Newtype { base: t, .. }
        | Ty::Ghost(t) => contains_proxy(t, target),
        Ty::Map(a, b) | Ty::IMap(a, b) => contains_proxy(a, target) || contains_proxy(b, target),
        Ty::Tuple(xs)
        | Ty::Datatype { args: xs, .. }
        | Ty::Opaque { args: xs, .. }
        | Ty::Class { args: xs, .. }
        | Ty::Trait { args: xs, .. } => xs.iter().any(|x| contains_proxy(x, target)),
        Ty::Subset { base, args, .. } => {
            contains_proxy(base, target) || args.iter().any(|x| contains_proxy(x, target))
        }
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(|p| contains_proxy(p, target)) || contains_proxy(ret, target)
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type State = (Vec<Option<Ty>>, HashSet<u32>, HashSet<u32>, HashSet<u32>);

    fn state(u: &TypeUnifier) -> State {
        (
            u.bindings.clone(),
            u.numeric_proxies.clone(),
            u.real_proxies.clone(),
            u.bound_proxies.clone(),
        )
    }

    #[test]
    fn rollback_restores_inferred_domains() {
        let mut u = TypeUnifier::default();
        let alias = u.fresh_proxy();
        let before = state(&u);
        let cp = u.checkpoint();
        let binder = u.fresh_bound_proxy();
        assert!(u.unify(&binder, &alias));
        assert!(u.unify(&alias, &Ty::Nat));
        assert_eq!(u.resolve(&binder), Ty::Int);
        u.rollback(cp);
        assert_eq!(state(&u), before);
        assert!(u.unify(&alias, &Ty::Nat));
        assert_eq!(u.resolve(&alias), Ty::Nat);
    }

    fn seq(ty: &Ty) -> Ty {
        Ty::Seq(Box::new(ty.clone()))
    }

    #[test]
    fn an_inferred_domain_erases_nested_constraints() {
        let mut u = TypeUnifier::default();
        let binder = u.fresh_bound_proxy();
        let ordinary = u.fresh_proxy();
        assert!(u.unify(&binder, &seq(&seq(&Ty::Nat))));
        assert!(u.unify(&ordinary, &seq(&seq(&Ty::Nat))));
        assert_eq!(u.resolve(&binder), seq(&seq(&Ty::Int)));
        assert_eq!(u.resolve(&ordinary), seq(&seq(&Ty::Nat)));
    }

    /// Changes old bindings, old numeric marks and new proxies.
    fn mutate(u: &mut TypeUnifier, old: &[Ty]) {
        let fresh = u.fresh_int_proxy();
        assert!(u.unify(&old[0], &seq(&fresh)));
        assert!(u.unify(&fresh, &Ty::Int));
        // A numeric proxy passes its mark on to the older proxy that it is bound to.
        assert!(u.unify(&old[1], &old[2]));
        // `nat` widens to `int` in a slot that was bound before the checkpoint.
        assert!(u.unify(&old[3], &Ty::Int));
        let _ = u.fresh_proxy();
    }

    fn unifier_with_old_proxies() -> (TypeUnifier, Vec<Ty>) {
        let mut u = TypeUnifier::new();
        let old = vec![
            u.fresh_proxy(),
            u.fresh_int_proxy(),
            u.fresh_proxy(),
            u.fresh_proxy(),
        ];
        assert!(u.unify(&old[3], &Ty::Nat));
        (u, old)
    }

    #[test]
    fn rollback_restores_the_exact_state() {
        let (mut u, old) = unifier_with_old_proxies();
        let before = state(&u);
        let cp = u.checkpoint();
        mutate(&mut u, &old);
        let after = state(&u);
        assert_ne!(after.0[..4], before.0[..]);
        assert_ne!(after.1, before.1);
        u.rollback(cp);
        assert_eq!(state(&u), before);
        assert!(u.trail.is_empty());
        // The same operations give the same proxies again.
        mutate(&mut u, &old);
        assert_eq!(state(&u), after);
        assert!(u.trail.is_empty());
    }

    #[test]
    fn nested_checkpoints_undo_only_their_own_changes() {
        let (mut u, old) = unifier_with_old_proxies();
        let before = state(&u);
        let outer = u.checkpoint();
        assert!(u.unify(&old[3], &Ty::Int));
        let middle = state(&u);

        let inner = u.checkpoint();
        mutate(&mut u, &old);
        u.rollback(inner);
        assert_eq!(state(&u), middle);

        let inner = u.checkpoint();
        mutate(&mut u, &old);
        u.commit(inner);
        assert_ne!(state(&u), middle);
        u.rollback(outer);
        assert_eq!(state(&u), before);
    }

    #[test]
    fn commit_keeps_changes_and_clears_the_trail() {
        let (mut u, old) = unifier_with_old_proxies();
        let cp = u.checkpoint();
        mutate(&mut u, &old);
        let after = state(&u);
        u.commit(cp);
        assert_eq!(state(&u), after);
        assert!(u.trail.is_empty());
    }
}
