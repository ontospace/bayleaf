//! The rules for `e as T` and `e is T`, as Dafny's two type resolvers apply them.

use std::collections::{HashMap, HashSet};

use bayleaf_syntax::TypeVariance;

use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty, arrow_generality};
use crate::passes::decl_resolve::PendingUnits;

pub(super) struct CastRules<'a> {
    ctx: &'a ResolverCtx,
    /// The variances of the type parameters of each datatype and abstract type.
    variances: HashMap<DefId, Vec<TypeVariance>>,
}

impl<'a> CastRules<'a> {
    pub(super) fn new(ctx: &'a ResolverCtx, pending: &PendingUnits) -> Self {
        let datatypes = pending
            .datatypes
            .iter()
            .map(|d| (d.id, &d.decl.type_params));
        let opaques = pending.opaques.iter().map(|o| (o.id, &o.decl.type_params));
        let variances = datatypes
            .chain(opaques)
            .map(|(id, params)| (id, params.iter().map(|p| p.variance).collect()))
            .collect();
        Self { ctx, variances }
    }

    /// Dafny's error for `e as to`, where `e` has the type `from`.
    pub(super) fn cast_error(&self, from: &Ty, to: &Ty) -> Option<String> {
        if is_unknown(from) || is_unknown(to) {
            return None;
        }
        let refresh = self.ctx.type_system_refresh;
        if let Some(target) = numeric_family(to) {
            // A newtype can have a trait as its parent.
            let is_allowed = self.is_convertible(from, to) || self.are_related(from, to);
            return (!is_allowed).then(|| match (target, to.unwrap_subset_base()) {
                ("a real-based", Ty::Newtype { .. }) if self.ctx.general_newtypes => {
                    format!(
                        "type conversion to a real-based type is allowed only from real (got {from})"
                    )
                }
                ("a real-based", _) if self.ctx.general_newtypes => {
                    format!(
                        "type conversion to real is allowed only from numeric-based types (got {from})"
                    )
                }
                _ => format!(
                    "type conversion to {target} type is allowed only from numeric and bitvector types, char, and ORDINAL (got {from})"
                ),
            });
        }
        if self.are_related(from, to)
            || (self.ctx.general_newtypes
                && self.are_related(
                    from.unwrap_newtype_and_subset_base(),
                    to.unwrap_newtype_and_subset_base(),
                ))
        {
            return self.is_hopeless(from, to).then(|| {
                format!(
                    "a type cast to a reference type ({to}) must be from a compatible type (got {from}); this cast could never succeed"
                )
            });
        }
        if is_reference(to) {
            return Some(if refresh {
                format!(
                    "type cast to reference type '{to}' must be from an expression of a compatible type (got '{from}')"
                )
            } else {
                format!(
                    "type cast to reference type '{to}' must be from an expression assignable to it (got '{from}'){}",
                    nonvariance_hint(from, to)
                )
            });
        }
        if !refresh {
            return Some(format!(
                "type conversions are not supported to this type (got {to})"
            ));
        }
        let (base, to_base) = (
            from.unwrap_newtype_and_subset_base(),
            to.unwrap_newtype_and_subset_base(),
        );
        (!self.is_subtype(base, to_base) && !self.is_subtype(to_base, base))
        .then(|| {
            format!(
                "type cast to type '{to}' must be from an expression of a compatible type (got '{from}')"
            )
        })
    }

    /// Dafny's error for `e is to`, where `e` has the type `from`.
    pub(super) fn test_error(&self, from: &Ty, to: &Ty) -> Option<String> {
        if is_unknown(from) || is_unknown(to) {
            return None;
        }
        let incompatible =
            || format!("a type test to '{to}' must be from a compatible type (got '{from}')");
        if self.are_related(from, to) {
            return self.is_hopeless(from, to).then(incompatible);
        }
        let refresh = self.ctx.type_system_refresh;
        let is_assignable = if is_reference(to) {
            false
        } else if refresh {
            self.cast_error(from, to).is_none()
        } else {
            self.is_comparable(from, to)
        };
        if !is_assignable {
            return Some(format!(
                "type test for type '{to}' must be from an expression assignable to it (got '{from}'){}",
                if refresh {
                    String::new()
                } else {
                    nonvariance_hint(from, to)
                }
            ));
        }
        if refresh || self.is_subtype(from, to) {
            return None;
        }
        Some(if self.is_subtype(to, from) {
            format!(
                "a non-trivial type test is allowed only for reference types (tried to test if '{from}' is a '{to}')"
            )
        } else {
            incompatible()
        })
    }

    /// Whether the constraint of a subset type makes two related reference types incomparable, which
    /// only the old resolver reports.
    fn is_hopeless(&self, from: &Ty, to: &Ty) -> bool {
        !self.ctx.type_system_refresh && !self.is_subtype(from, to) && !self.is_subtype(to, from)
    }

    /// Whether Dafny converts between two types with numeric conversions.
    fn is_convertible(&self, from: &Ty, to: &Ty) -> bool {
        let is_numeric = |ty| numeric_family(ty).is_some();
        if !is_numeric(from) || !self.ctx.general_newtypes {
            return is_numeric(from);
        }
        let is_newtype = |ty: &Ty| matches!(ty.unwrap_subset_base(), Ty::Newtype { .. });
        let a = supertype(from.unwrap_newtype_and_subset_base());
        let b = supertype(to.unwrap_newtype_and_subset_base());
        match (a, b) {
            (Ty::Real, Ty::Real)
            | (Ty::Fp32 | Ty::Fp64, Ty::Fp32 | Ty::Fp64 | Ty::Real | Ty::Int)
            | (Ty::Real | Ty::Int, Ty::Fp32 | Ty::Fp64) => true,
            (Ty::Real, Ty::Int) => !is_newtype(from),
            (Ty::Int, Ty::Real) => !is_newtype(to),
            (Ty::Real, _)
            | (_, Ty::Real)
            | (Ty::BitVec(_), Ty::Ordinal)
            | (Ty::Ordinal, Ty::BitVec(_)) => false,
            _ => true,
        }
    }

    /// Whether the old resolver compares two types in `is`: each pair of type arguments that can vary
    /// is related in one direction or the other.
    fn is_comparable(&self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (supertype(a), supertype(b));
        if same_shape(a, b, true) || self.are_related(a, b) {
            return true;
        }
        let all = |xs: &[Ty], ys: &[Ty]| {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.is_comparable(x, y))
        };
        match (a, b) {
            (Ty::Seq(a), Ty::Seq(b))
            | (Ty::Set(a), Ty::Set(b))
            | (Ty::ISet(a), Ty::ISet(b))
            | (Ty::MultiSet(a), Ty::MultiSet(b)) => self.is_comparable(a, b),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
                self.is_comparable(k1, k2) && self.is_comparable(v1, v2)
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) => all(xs, ys),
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
            ) => all(p1, p2) && self.is_comparable(r1, r2),
            (
                Ty::Datatype {
                    id: d1, args: a1, ..
                }
                | Ty::Opaque {
                    id: d1, args: a1, ..
                },
                Ty::Datatype {
                    id: d2, args: a2, ..
                }
                | Ty::Opaque {
                    id: d2, args: a2, ..
                },
            ) if d1 == d2 => {
                let variances = self.variances.get(d1).into_iter().flatten();
                a1.iter().zip(a2).zip(variances).all(|((x, y), variance)| {
                    if matches!(
                        variance,
                        TypeVariance::Covariant | TypeVariance::Contravariant
                    ) {
                        self.is_comparable(x, y)
                    } else {
                        same_shape(x, y, true)
                    }
                })
            }
            _ => false,
        }
    }

    /// Whether one type is a parent of the other one.
    fn are_related(&self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (a.unwrap_subset_base(), b.unwrap_subset_base());
        self.has_parent(a, b) || self.has_parent(b, a)
    }

    fn has_parent(&self, ty: &Ty, parent: &Ty) -> bool {
        self.has_unseen_parent(ty, parent, &mut HashSet::new())
    }

    /// `seen` has the declarations that the search went through. A program with a cycle has an error,
    /// but gets here.
    fn has_unseen_parent(&self, ty: &Ty, parent: &Ty, seen: &mut HashSet<ParentKey>) -> bool {
        let loose = self.ctx.type_system_refresh;
        match (ty, parent) {
            (_, Ty::Object { .. }) => {
                is_reference(ty)
                    || matches!(ty, Ty::TypeParam { .. })
                        && self.parents(ty).iter().any(is_reference)
            }
            (Ty::Array { .. }, Ty::Array { .. }) | (Ty::Class { .. }, Ty::Class { .. }) => {
                same_shape(ty, parent, loose)
            }
            (_, Ty::Trait { .. }) => {
                same_shape(ty, parent, loose) || self.has_parent_above(ty, parent, seen)
            }
            // A bound of a type parameter counts only for the new resolver.
            (Ty::TypeParam { .. }, Ty::Class { .. } | Ty::TypeParam { .. }) if loose => {
                ty == parent || self.has_parent_above(ty, parent, seen)
            }
            _ => false,
        }
    }

    fn has_parent_above(&self, ty: &Ty, parent: &Ty, seen: &mut HashSet<ParentKey>) -> bool {
        parent_key(ty).is_none_or(|key| seen.insert(key))
            && self
                .parents(ty)
                .iter()
                .any(|p| self.has_unseen_parent(p.unwrap_subset_base(), parent, seen))
    }

    fn parents(&self, ty: &Ty) -> Vec<Ty> {
        let ctx = self.ctx;
        let decl = match ty {
            Ty::Class { id, args, .. } => {
                (ctx.class_decl(*id)).map(|c| (args.as_slice(), &c.type_params, &c.extends))
            }
            Ty::Trait { id, args, .. } => {
                (ctx.trait_decl(*id)).map(|t| (args.as_slice(), &t.type_params, &t.extends))
            }
            Ty::Datatype { id, args, .. } => {
                (ctx.datatype(*id)).map(|d| (args.as_slice(), &d.type_params, &d.extends))
            }
            Ty::Opaque { id, args, .. } => {
                (ctx.opaque(*id)).map(|o| (args.as_slice(), &o.type_params, &o.extends))
            }
            Ty::Newtype { id, .. } => ctx
                .newtype(*id)
                .map(|n| ([].as_slice(), &n.type_params, &n.extends)),
            Ty::TypeParam { id, .. } if ctx.type_system_refresh => {
                let bounds = ctx.program.type_param_bounds.get(id);
                return bounds.cloned().unwrap_or_default();
            }
            _ => None,
        };
        let Some((args, params, extends)) = decl else {
            return Vec::new();
        };
        let ids = params.iter().map(|p| p.id);
        let mapping: Vec<_> = ids.zip(args.iter().cloned()).collect();
        extends
            .iter()
            .map(|p| p.substitute_params(&mapping))
            .collect()
    }

    /// The new resolver does not look at the constraints of subset types here.
    fn is_subtype(&self, a: &Ty, b: &Ty) -> bool {
        let loose = self.ctx.type_system_refresh;
        if same_shape(a, b, loose) {
            return true;
        }
        let all = |xs: &[Ty], ys: &[Ty]| {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.is_subtype(x, y))
        };
        match (a, b) {
            (Ty::Subset { base, .. }, _) => self.is_subtype(base, b),
            (_, Ty::Subset { base, .. }) if loose => self.is_subtype(a, base),
            (Ty::Nat, Ty::Int) => true,
            (Ty::Ghost(a), _) => self.is_subtype(a, b),
            (_, Ty::Ghost(b)) => self.is_subtype(a, b),
            (Ty::Seq(a), Ty::Seq(b))
            | (Ty::Set(a), Ty::Set(b))
            | (Ty::ISet(a), Ty::ISet(b))
            | (Ty::MultiSet(a), Ty::MultiSet(b)) => self.is_subtype(a, b),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
                self.is_subtype(k1, k2) && self.is_subtype(v1, v2)
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) => all(xs, ys),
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
                (loose || arrow_generality(*k1) <= arrow_generality(*k2))
                    && all(p2, p1)
                    && self.is_subtype(r1, r2)
            }
            (
                Ty::Datatype {
                    id: d1, args: a1, ..
                }
                | Ty::Opaque {
                    id: d1, args: a1, ..
                },
                Ty::Datatype {
                    id: d2, args: a2, ..
                }
                | Ty::Opaque {
                    id: d2, args: a2, ..
                },
            ) if d1 == d2 => {
                let Some(variances) = self.variances.get(d1) else {
                    return false;
                };
                let mut args = a1.iter().zip(a2).zip(variances);
                args.all(|((x, y), variance)| match variance {
                    TypeVariance::Covariant => self.is_subtype(x, y),
                    TypeVariance::Contravariant => self.is_subtype(y, x),
                    TypeVariance::Invariant | TypeVariance::Nonvariant => same_shape(x, y, loose),
                })
            }
            _ => self.has_parent(a, b),
        }
    }
}

/// A declaration with parents: a type or a type parameter.
#[derive(PartialEq, Eq, Hash)]
enum ParentKey {
    Decl(DefId),
    Param(u32),
}

const fn parent_key(ty: &Ty) -> Option<ParentKey> {
    match ty {
        Ty::Class { id, .. }
        | Ty::Trait { id, .. }
        | Ty::Datatype { id, .. }
        | Ty::Newtype { id, .. } => Some(ParentKey::Decl(*id)),
        Ty::TypeParam { id, .. } => Some(ParentKey::Param(*id)),
        _ => None,
    }
}

const fn is_unknown(ty: &Ty) -> bool {
    matches!(ty, Ty::Proxy(_) | Ty::Error)
}

/// The words that Dafny uses for a type with numeric conversions.
fn numeric_family(ty: &Ty) -> Option<&'static str> {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Int | Ty::Nat => Some("an int-based"),
        Ty::Real => Some("a real-based"),
        Ty::Fp32 => Some("an fp32"),
        Ty::Fp64 => Some("an fp64"),
        Ty::Char => Some("a char"),
        Ty::BitVec(_) => Some("a bitvector-based"),
        Ty::Ordinal => Some("an ORDINAL"),
        _ => None,
    }
}

fn is_reference(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_subset_base(),
        Ty::Object { .. } | Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. }
    )
}

/// `ty` without its subset types, but not inside its type arguments.
fn supertype(ty: &Ty) -> &Ty {
    match ty.unwrap_subset_base() {
        Ty::Nat => &Ty::Int,
        Ty::Ghost(inner) => supertype(inner),
        base => base,
    }
}

/// Whether two types are equal; with `loose`, a subset type is equal to its base at any depth.
fn same_shape(a: &Ty, b: &Ty, loose: bool) -> bool {
    let (a, b) = if loose {
        (supertype(a), supertype(b))
    } else {
        (a.unwrap_ghost(), b.unwrap_ghost())
    };
    if is_unknown(a) || is_unknown(b) {
        return true;
    }
    let all = |xs: &[Ty], ys: &[Ty]| {
        xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same_shape(x, y, loose))
    };
    match (a, b) {
        (Ty::Seq(a), Ty::Seq(b))
        | (Ty::Set(a), Ty::Set(b))
        | (Ty::ISet(a), Ty::ISet(b))
        | (Ty::MultiSet(a), Ty::MultiSet(b)) => same_shape(a, b, loose),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
            same_shape(k1, k2, loose) && same_shape(v1, v2, loose)
        }
        (Ty::Tuple(xs), Ty::Tuple(ys)) => all(xs, ys),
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
        ) => (loose || k1 == k2) && all(p1, p2) && same_shape(r1, r2, loose),
        (
            Ty::Array {
                dims: d1, elem: e1, ..
            },
            Ty::Array {
                dims: d2, elem: e2, ..
            },
        ) => d1 == d2 && same_shape(e1, e2, loose),
        (Ty::Object { .. }, Ty::Object { .. }) => true,
        (
            Ty::Datatype {
                id: d1, args: a1, ..
            },
            Ty::Datatype {
                id: d2, args: a2, ..
            },
        )
        | (
            Ty::Opaque {
                id: d1, args: a1, ..
            },
            Ty::Opaque {
                id: d2, args: a2, ..
            },
        )
        | (
            Ty::Subset {
                id: d1, args: a1, ..
            },
            Ty::Subset {
                id: d2, args: a2, ..
            },
        )
        | (
            Ty::Class {
                id: d1, args: a1, ..
            },
            Ty::Class {
                id: d2, args: a2, ..
            },
        )
        | (
            Ty::Trait {
                id: d1, args: a1, ..
            },
            Ty::Trait {
                id: d2, args: a2, ..
            },
        ) => d1 == d2 && all(a1, a2),
        (Ty::Newtype { id: d1, .. }, Ty::Newtype { id: d2, .. }) => d1 == d2,
        _ => a == b,
    }
}

/// Dafny's note for two instances of one reference type that differ in a type argument.
fn nonvariance_hint(from: &Ty, to: &Ty) -> String {
    let differing = match (from.unwrap_subset_base(), to.unwrap_subset_base()) {
        (
            Ty::Class {
                id: d1, args: a1, ..
            },
            Ty::Class {
                id: d2, args: a2, ..
            },
        )
        | (
            Ty::Trait {
                id: d1, args: a1, ..
            },
            Ty::Trait {
                id: d2, args: a2, ..
            },
        ) if d1 == d2 => a1.iter().zip(a2).find(|(x, y)| !same_shape(x, y, false)),
        (
            Ty::Array {
                dims: d1, elem: e1, ..
            },
            Ty::Array {
                dims: d2, elem: e2, ..
            },
        ) if d1 == d2 => Some((&**e1, &**e2)),
        _ => None,
    };
    differing.map_or_else(String::new, |(from, to)| {
        format!(" (nonvariance for type parameter expects {to} = {from})")
    })
}
