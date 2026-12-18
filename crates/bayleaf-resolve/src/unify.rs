use std::collections::HashSet;

use crate::types::Ty;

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
        let id = u32::try_from(self.bindings.len()).unwrap_or(u32::MAX);
        self.bindings.push(None);
        self.numeric_proxies.insert(id);
        Ty::Proxy(id)
    }

    #[must_use]
    pub fn is_numeric_proxy(&self, id: u32) -> bool {
        self.numeric_proxies.contains(&id)
    }

    /// Resolve any bound type proxies recursively.
    #[must_use]
    pub fn resolve(&self, ty: &Ty) -> Ty {
        match ty {
            Ty::Proxy(id) => {
                let mut curr = *id;
                let mut steps = 0_usize;
                while steps < self.bindings.len() {
                    steps += 1;
                    match self.bindings.get(curr as usize).and_then(|b| b.as_ref()) {
                        Some(Ty::Proxy(next)) if *next != curr => curr = *next,
                        Some(bound) => return self.resolve(bound),
                        None => return Ty::Proxy(curr),
                    }
                }
                Ty::Proxy(curr)
            }
            Ty::Seq(t) => Ty::Seq(Box::new(self.resolve(t))),
            Ty::Set(t) => Ty::Set(Box::new(self.resolve(t))),
            Ty::ISet(t) => Ty::ISet(Box::new(self.resolve(t))),
            Ty::MultiSet(t) => Ty::MultiSet(Box::new(self.resolve(t))),
            Ty::Map(k, v) => Ty::Map(Box::new(self.resolve(k)), Box::new(self.resolve(v))),
            Ty::IMap(k, v) => Ty::IMap(Box::new(self.resolve(k)), Box::new(self.resolve(v))),
            Ty::Tuple(elems) => Ty::Tuple(elems.iter().map(|e| self.resolve(e)).collect()),
            Ty::Ghost(t) => Ty::Ghost(Box::new(self.resolve(t))),
            Ty::Arrow { kind, params, ret } => Ty::Arrow {
                kind: *kind,
                params: params.iter().map(|p| self.resolve(p)).collect(),
                ret: Box::new(self.resolve(ret)),
            },
            Ty::Datatype { id, name, args } => Ty::Datatype {
                id: *id,
                name: name.clone(),
                args: args.iter().map(|a| self.resolve(a)).collect(),
            },
            Ty::Subset {
                id,
                name,
                base,
                args,
            } => Ty::Subset {
                id: *id,
                name: name.clone(),
                base: Box::new(self.resolve(base)),
                args: args.iter().map(|a| self.resolve(a)).collect(),
            },
            Ty::Opaque { id, name, args } => Ty::Opaque {
                id: *id,
                name: name.clone(),
                args: args.iter().map(|a| self.resolve(a)).collect(),
            },
            Ty::Newtype { id, name, base } => Ty::Newtype {
                id: *id,
                name: name.clone(),
                base: Box::new(self.resolve(base)),
            },
            Ty::Class {
                id,
                name,
                args,
                nullable,
            } => Ty::Class {
                id: *id,
                name: name.clone(),
                args: args.iter().map(|a| self.resolve(a)).collect(),
                nullable: *nullable,
            },
            Ty::Trait {
                id,
                name,
                args,
                nullable,
            } => Ty::Trait {
                id: *id,
                name: name.clone(),
                args: args.iter().map(|a| self.resolve(a)).collect(),
                nullable: *nullable,
            },
            Ty::Array {
                dims,
                elem,
                nullable,
            } => Ty::Array {
                dims: *dims,
                elem: Box::new(self.resolve(elem)),
                nullable: *nullable,
            },
            other => other.clone(),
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
        if let Ty::Proxy(id) = orig {
            let mut curr = *id;
            let mut steps = 0_usize;
            while steps < self.bindings.len() {
                steps += 1;
                match self.bindings.get(curr as usize).and_then(|b| b.as_ref()) {
                    Some(Ty::Proxy(next)) if *next != curr => curr = *next,
                    Some(Ty::Nat) if matches!(other_resolved, Ty::Int) => {
                        self.bindings[curr as usize] = Some(Ty::Int);
                        return;
                    }
                    Some(Ty::Subset { base, .. }) => {
                        let base_resolved = self.resolve(base);
                        if base_resolved == *other_resolved {
                            self.bindings[curr as usize] = Some(other_resolved.clone());
                        }
                        return;
                    }
                    _ => return,
                }
            }
        }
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
            (Ty::Tuple(a), Ty::Tuple(b)) => {
                a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| self.unify(x, y))
            }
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
                    p1.iter().zip(p2.iter()).all(|(x, y)| self.unify(x, y))
                } else if p1.len() == 1
                    && let Ty::Tuple(ts) = self.resolve(&p1[0])
                    && ts.len() == p2.len()
                {
                    ts.iter().zip(p2.iter()).all(|(x, y)| self.unify(x, y))
                } else if p2.len() == 1
                    && let Ty::Tuple(ts) = self.resolve(&p2[0])
                    && ts.len() == p1.len()
                {
                    p1.iter().zip(ts.iter()).all(|(x, y)| self.unify(x, y))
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
            ) => {
                id1 == id2
                    && a1.len() == a2.len()
                    && a1.iter().zip(a2.iter()).all(|(x, y)| self.unify(x, y))
            }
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
                    a1.iter().zip(a2.iter()).all(|(x, y)| self.unify(x, y))
                } else {
                    self.unify(&b1, &b2)
                }
            }
            (Ty::Subset { base, .. }, other) | (other, Ty::Subset { base, .. }) => {
                self.unify(&base, &other)
            }
            (Ty::Newtype { id: a, .. }, Ty::Newtype { id: b, .. }) => a == b,
            (
                Ty::Class {
                    id: a, args: a1, ..
                },
                Ty::Class {
                    id: b, args: a2, ..
                },
            )
            | (
                Ty::Trait {
                    id: a, args: a1, ..
                },
                Ty::Trait {
                    id: b, args: a2, ..
                },
            ) => {
                a == b
                    && a1.len() == a2.len()
                    && a1.iter().zip(a2.iter()).all(|(x, y)| self.unify(x, y))
            }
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
            | (Ty::Object { .. }, Ty::Object { .. })
            | (Ty::Field, Ty::Field) => true,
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
            (Ty::Tuple(a), Ty::Tuple(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .zip(b.iter())
                        .all(|(x, y)| self.unify_invariant(x, y))
            }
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
                Ty::Class {
                    id: a, args: a1, ..
                },
                Ty::Class {
                    id: b, args: a2, ..
                },
            )
            | (
                Ty::Trait {
                    id: a, args: a1, ..
                },
                Ty::Trait {
                    id: b, args: a2, ..
                },
            ) => {
                a == b
                    && a1.len() == a2.len()
                    && a1
                        .iter()
                        .zip(a2.iter())
                        .all(|(x, y)| self.unify_invariant(x, y))
            }
            (
                Ty::Subset {
                    id: a, args: a1, ..
                },
                Ty::Subset {
                    id: b, args: a2, ..
                },
            ) => {
                a == b
                    && a1.len() == a2.len()
                    && a1
                        .iter()
                        .zip(a2.iter())
                        .all(|(x, y)| self.unify_invariant(x, y))
            }
            (
                Ty::Array {
                    dims: d1, elem: e1, ..
                },
                Ty::Array {
                    dims: d2, elem: e2, ..
                },
            ) => d1 == d2 && self.unify_invariant(&e1, &e2),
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
                k1 == k2
                    && p1.len() == p2.len()
                    && p1
                        .iter()
                        .zip(p2.iter())
                        .all(|(x, y)| self.unify_invariant(x, y))
                    && self.unify_invariant(&r1, &r2)
            }
            _ => false,
        }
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
