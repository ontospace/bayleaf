use std::collections::HashSet;

use crate::model::types::Ty;

/// Union-find type unification engine matching Dafny's legacy `TypeProxy` semantics.
#[derive(Debug, Default, Clone)]
pub struct TypeUnifier {
    bindings: Vec<Option<Ty>>,
    numeric_proxies: HashSet<u32>,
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

    pub fn fresh_int_proxy(&mut self) -> Ty {
        let proxy = self.fresh_proxy();
        if let Ty::Proxy(id) = proxy {
            self.numeric_proxies.insert(id);
        }
        proxy
    }

    #[must_use]
    pub fn is_numeric_proxy(&self, id: u32) -> bool {
        self.numeric_proxies.contains(&id)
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
            match resolved_target.unwrap_ghost() {
                Ty::Proxy(tid) => {
                    self.numeric_proxies.insert(*tid);
                }
                t if t.is_int_family()
                    || matches!(
                        t.unwrap_newtype_and_subset_base(),
                        Ty::Ordinal | Ty::Proxy(_) | Ty::Error
                    ) => {}
                _ => return false,
            }
        }
        self.bindings.get_mut(id as usize).is_some_and(|slot| {
            *slot = Some(resolved_target);
            true
        })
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
            self.bindings[root as usize] = Some(other_resolved.clone());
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
            (Ty::Bool, Ty::Bool)
            | (Ty::Field, Ty::Field)
            | (Ty::Int | Ty::Nat | Ty::Ordinal, Ty::Int | Ty::Nat | Ty::Ordinal)
            | (Ty::Real, Ty::Real)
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
            ) => {
                k1 == k2 && self.unify_all_invariant(&p1, &p2) && self.unify_invariant(&r1, &r2)
            }
            _ => false,
        }
    }

    fn unify_all(&mut self, left: &[Ty], right: &[Ty]) -> bool {
        left.len() == right.len() && left.iter().zip(right).all(|(x, y)| self.unify(x, y))
    }

    fn unify_all_invariant(&mut self, left: &[Ty], right: &[Ty]) -> bool {
        left.len() == right.len()
            && left
                .iter()
                .zip(right)
                .all(|(x, y)| self.unify_invariant(x, y))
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
