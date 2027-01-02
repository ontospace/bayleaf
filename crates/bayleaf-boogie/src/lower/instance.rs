//! Dynamic types of references: type tests, the facts that values carry, and the static subtype
//! relation that decides when no test is necessary.
//!
//! A class or an array fixes `dtype` and the tag of each type argument. The set of types that
//! implement a trait is open, so a trait has an uninterpreted predicate, with facts only for the
//! declared parents.

use std::collections::HashSet;

use bayleaf_resolve::{DefId, Ty, TypedExpr};
use bayleaf_syntax::ArrowKind;

use super::expr::ty_contains_type_param;
use super::{LowerCtx, conjoin};
use crate::ir::ast::{BBinOp, BoogieDecl, BoogieExpr, BoogieSort};

const TYPE_ARG: &str = "$TypeArg";
pub(super) const IS_TYPE: &str = "$IsType";
const MAX_DEPTH: usize = 16;

fn trait_predicate(id: DefId) -> String {
    format!("$IsTrait_{}", id.0)
}

/// The tag of type argument `idx` of the object `obj` of a class or an array type.
pub(super) fn type_arg_of(obj: BoogieExpr, idx: usize) -> BoogieExpr {
    let idx = i64::try_from(idx).unwrap_or(i64::MAX);
    BoogieExpr::app(TYPE_ARG, vec![obj, BoogieExpr::int(idx)])
}

/// Arrays use negative dynamic type identifiers, one per dimension count.
pub(super) fn array_dtype(dims: usize) -> i64 {
    -i64::try_from(dims).unwrap_or(1)
}

fn non_null(expr: &BoogieExpr) -> BoogieExpr {
    BoogieExpr::neq(expr.clone(), BoogieExpr::var("null"))
}

pub(super) fn is_nullable(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Class { nullable: true, .. }
            | Ty::Trait { nullable: true, .. }
            | Ty::Array { nullable: true, .. }
            | Ty::Object { nullable: true }
    )
}

fn without_null(ty: &Ty) -> Ty {
    let mut ty = ty.clone();
    if let Ty::Class { nullable, .. }
    | Ty::Trait { nullable, .. }
    | Ty::Array { nullable, .. }
    | Ty::Object { nullable } = &mut ty
    {
        *nullable = false;
    }
    ty
}

impl LowerCtx<'_> {
    /// Dafny's text for a value whose static type does not imply the type that is needed.
    #[must_use]
    pub fn type_check_message(&self, src: &Ty, dst: &Ty) -> String {
        if matches!(dst, Ty::Nat | Ty::Subset { .. }) {
            return format!("value does not satisfy the subset constraints of '{dst}'");
        }
        if let Ty::Arrow { kind, .. } = dst
            && *kind != ArrowKind::Total
        {
            let cause = if *kind == ArrowKind::Pure {
                "it may be partial or have read effects"
            } else {
                "it may have read effects"
            };
            return format!(
                "value does not satisfy the subset constraints of '{dst}' (possible cause: {cause})"
            );
        }
        let reason = if is_nullable(src) && without_null(src) == *dst {
            match dst {
                Ty::Class { args, .. } | Ty::Trait { args, .. } if args.is_empty() => {
                    ", because it could not be proved to be non-null"
                }
                Ty::Object { .. } => ", because it could not be proved to be non-null",
                _ => " (possible cause: it may be null)",
            }
        } else {
            ""
        };
        format!(
            "value of expression (of type '{src}') is not known to be an instance of type '{dst}'{reason}"
        )
    }

    /// The tag of a type argument, or `None` for a type parameter that has no value here. Such a
    /// parameter must not become a constant, because an axiom holds for all its instances.
    fn known_type_tag(&self, ty: &Ty) -> Option<BoogieExpr> {
        if !self.type_tag_is_known(ty, 0) {
            return None;
        }
        // In a procedure, each parameter of the class has one value, which `this` also has.
        let is_constant = |(id, _): (&u32, _)| self.constant_type_params.contains(id);
        let uses_this = self
            .class_type_params
            .iter()
            .any(|(id, pos)| super::ty_mentions_param(ty, *id) && !is_constant((id, pos)));
        Some(if uses_this {
            self.owner_tag_expr(ty)
        } else {
            self.type_tag_expr(ty)
        })
    }

    fn type_tag_is_known(&self, ty: &Ty, depth: usize) -> bool {
        if depth > MAX_DEPTH {
            return false;
        }
        let all = |tys: &[Ty]| tys.iter().all(|t| self.type_tag_is_known(t, depth + 1));
        match ty {
            Ty::TypeParam { id, .. } => {
                self.constant_type_params.contains(id)
                    || self.active_type_param_tags.contains_key(id)
                    || (self.cur_this.is_some() && self.class_type_params.contains_key(id))
            }
            Ty::Proxy(_) | Ty::Error => false,
            Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Ghost(t) => {
                self.type_tag_is_known(t, depth + 1)
            }
            Ty::Array { elem, .. } => self.type_tag_is_known(elem, depth + 1),
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.type_tag_is_known(k, depth + 1) && self.type_tag_is_known(v, depth + 1)
            }
            Ty::Tuple(tys) => all(tys),
            Ty::Arrow { params, ret, .. } => all(params) && self.type_tag_is_known(ret, depth + 1),
            Ty::Datatype { args, .. }
            | Ty::Class { args, .. }
            | Ty::Trait { args, .. }
            | Ty::Opaque { args, .. } => all(args),
            Ty::Subset { base, args, .. } => {
                all(args) && (!args.is_empty() || self.type_tag_is_known(base, depth + 1))
            }
            Ty::Newtype { base, .. } => self.type_tag_is_known(base, depth + 1),
            _ => true,
        }
    }

    /// A test that nothing can prove. It stands for a condition that cannot be expressed.
    fn unprovable_type_test(&self, expr: &BoogieExpr, ty: &Ty) -> BoogieExpr {
        BoogieExpr::app(
            IS_TYPE,
            vec![self.box_expr(expr.clone(), ty), self.type_tag_expr(ty)],
        )
    }

    /// The result for a type without an expressible condition: nothing for a fact, and an
    /// unprovable condition for a test.
    pub(super) fn inexpressible(&self, expr: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        self.strict_type_tests
            .get()
            .then(|| self.unprovable_type_test(expr, ty))
    }

    fn type_arg_is(&self, expr: &BoogieExpr, idx: usize, ty: &Ty) -> Option<BoogieExpr> {
        let Some(tag) = self.known_type_tag(ty) else {
            return self.strict_type_tests.get().then(|| {
                BoogieExpr::app(
                    IS_TYPE,
                    vec![
                        BoogieExpr::app("Box_Ref", vec![expr.clone()]),
                        self.type_tag_expr(ty),
                    ],
                )
            });
        };
        Some(BoogieExpr::eq(type_arg_of(expr.clone(), idx), tag))
    }

    /// The dynamic type condition of a reference that is not null; `None` for `object`.
    fn dynamic_type_is(&self, expr: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        let (dtype, args) = match ty {
            Ty::Class { id, args, .. } => (i64::from(id.0), args.as_slice()),
            Ty::Array { dims, elem, .. } => {
                (array_dtype(*dims), std::slice::from_ref(elem.as_ref()))
            }
            Ty::Trait { id, args, .. } => return self.trait_condition(expr, *id, args, ty),
            _ => return None,
        };
        let mut acc = Some(BoogieExpr::eq(
            BoogieExpr::app("dtype", vec![expr.clone()]),
            BoogieExpr::int(dtype),
        ));
        for (i, arg) in args.iter().enumerate() {
            // The type argument of an object is equal to itself: that says nothing.
            if let Some(c) = self.type_arg_is(expr, i, arg)
                && !matches!(&c, BoogieExpr::Binary(BBinOp::Eq, a, b) if a == b)
            {
                conjoin(&mut acc, c);
            }
        }
        acc
    }

    /// True if the axiom of the field `name` of the class or trait `owner` gives the type of each
    /// value of the field. It does not know the value of a type parameter in an instance.
    pub(super) fn field_axiom_gives_type(&self, owner: DefId, name: &str) -> bool {
        let (own, extends) = if let Some(c) = self.classes_by_id.get(&owner) {
            (&c.fields, &c.extends)
        } else if let Some(t) = self.traits_by_id.get(&owner) {
            (&t.fields, &t.extends)
        } else {
            return false;
        };
        own.iter()
            .chain(
                self.collect_trait_ancestors(extends)
                    .into_iter()
                    .filter_map(|id| self.traits_by_id.get(&id))
                    .flat_map(|t| &t.fields),
            )
            .find(|f| f.name == name)
            .is_some_and(|f| self.is_ref_ty(&f.ty) || !ty_contains_type_param(&f.ty))
    }

    fn trait_condition(
        &self,
        expr: &BoogieExpr,
        id: DefId,
        args: &[Ty],
        ty: &Ty,
    ) -> Option<BoogieExpr> {
        let Some(tags) = args
            .iter()
            .map(|a| self.known_type_tag(a))
            .collect::<Option<Vec<_>>>()
        else {
            return self.inexpressible(expr, ty);
        };
        self.tested_traits.borrow_mut().insert(id);
        let mut call = vec![expr.clone()];
        call.extend(tags);
        Some(BoogieExpr::app(trait_predicate(id), call))
    }

    /// The condition for a value of a class, trait, array or `object` type.
    pub(super) fn reference_type_constraint(
        &self,
        expr: &BoogieExpr,
        ty: &Ty,
    ) -> Option<BoogieExpr> {
        let mut instance = self.dynamic_type_is(expr, ty);
        if !self.strict_type_tests.get()
            && let Some(args) = self.type_args_fact(expr, ty)
        {
            conjoin(&mut instance, args);
        }
        if !self.is_ref_ty(ty) {
            return instance;
        }
        if is_nullable(ty) {
            instance.map(|c| BoogieExpr::implies(non_null(expr), c))
        } else {
            let mut acc = Some(non_null(expr));
            if let Some(c) = instance {
                conjoin(&mut acc, c);
            }
            acc
        }
    }

    /// The SMT carrier Box is nonempty. A fixed type parameter denotes an
    /// arbitrary subset of it, including the empty set and singletons.
    /// Instantiated quantifiers already use the actual argument's sort.
    pub(super) fn param_domain(&self, value: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        let Ty::TypeParam { id, .. } = ty else {
            return None;
        };
        (self.constant_type_params.contains(id) && !self.active_type_param_tys.contains_key(id))
            .then(|| self.unprovable_type_test(value, ty))
    }

    pub(super) fn param_inhabited(&self, ty: &Ty) -> Option<BoogieExpr> {
        let var = "$element";
        let domain = self.param_domain(&BoogieExpr::var(var), ty)?;
        Some(BoogieExpr::Quant {
            is_forall: false,
            vars: vec![(var.to_owned(), BoogieSort::Box)],
            triggers: Vec::new(),
            weight: None,
            body: Box::new(domain),
        })
    }

    /// The bounds of a type parameter hold for each of its values.
    pub(super) fn type_param_constraint(
        &self,
        expr: &BoogieExpr,
        ty: &Ty,
        depth: usize,
    ) -> Option<BoogieExpr> {
        let Ty::TypeParam { id, .. } = ty else {
            return self.inexpressible(expr, ty);
        };
        if self.strict_type_tests.get() || depth > 3 {
            return self.inexpressible(expr, ty);
        }
        let mut acc = self.param_domain(expr, ty);
        let Some(bounds) = self.prog.program.type_param_bounds.get(id) else {
            return acc;
        };
        for bound in bounds {
            let value = self.coerce_to_expected_sort(expr.clone(), ty, bound);
            if let Some(c) = self.unboxed_from(&value, bound) {
                conjoin(&mut acc, c);
            }
            if let Some(c) = self.type_constraint_at(&value, bound, depth + 1, false) {
                conjoin(&mut acc, c);
            }
        }
        acc
    }

    /// `value` was taken out of a box. The box must hold a value of that sort.
    pub(super) fn unboxed_from(&self, value: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        let BoogieExpr::App(func, args) = value else {
            return None;
        };
        let [inner] = args.as_slice() else {
            return None;
        };
        (func.strip_prefix("Unbox_")? == self.box_suffix(ty)?)
            .then(|| BoogieExpr::eq(self.box_expr(value.clone(), ty), inner.clone()))
    }

    /// The condition of `value is dst`, where `value` has the sort of `dst`. Parts that cannot be
    /// expressed are unprovable and never dropped.
    #[must_use]
    pub fn type_test(&self, value: &BoogieExpr, e: &TypedExpr, dst: &Ty) -> BoogieExpr {
        if self.is_static_subtype(&e.ty, dst) && self.has_checked_type(e) {
            return BoogieExpr::BoolLit(true);
        }
        self.full_type_test(value, &e.ty, dst)
    }

    /// The same condition when the static type `src` does not imply it.
    pub(super) fn full_type_test(&self, value: &BoogieExpr, src: &Ty, dst: &Ty) -> BoogieExpr {
        let prev = self.strict_type_tests.replace(true);
        let mut acc = self.is_constraint(value, dst);
        self.strict_type_tests.set(prev);
        if let Some(c) = self.arrow_constraint(value, src, dst) {
            conjoin(&mut acc, c);
        }
        if self.sort_of_ty(src) == BoogieSort::Box
            && self.sort_of_ty(dst) != BoogieSort::Box
            && let Some(c) = self.unboxed_from(value, dst)
        {
            conjoin(&mut acc, c);
        }
        acc.unwrap_or(BoogieExpr::BoolLit(true))
    }

    /// True when a reference type occurs in a position that a test examines.
    pub(super) fn mentions_reference(&self, ty: &Ty, depth: usize) -> bool {
        if depth > MAX_DEPTH {
            return true;
        }
        let any = |tys: &[Ty]| tys.iter().any(|t| self.mentions_reference(t, depth + 1));
        match ty {
            Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. } | Ty::Object { .. } => true,
            Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Ghost(t) => {
                self.mentions_reference(t, depth + 1)
            }
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.mentions_reference(k, depth + 1) || self.mentions_reference(v, depth + 1)
            }
            Ty::Tuple(tys) => any(tys),
            Ty::Datatype { args, .. } => any(args),
            Ty::Subset { base, .. } | Ty::Newtype { base, .. } => {
                self.mentions_reference(base, depth + 1)
            }
            Ty::Opaque { .. } => {
                let under = self.resolve_opaque_underlying(ty);
                !matches!(under, Ty::Opaque { .. }) && self.mentions_reference(under, depth + 1)
            }
            _ => false,
        }
    }

    /// True when a value of type `ty` must satisfy the condition of a subset type.
    pub(super) fn mentions_subset(&self, ty: &Ty, depth: usize) -> bool {
        if depth > MAX_DEPTH {
            return true;
        }
        let any = |tys: &[Ty]| tys.iter().any(|t| self.mentions_subset(t, depth + 1));
        match ty {
            Ty::Nat | Ty::Subset { .. } => true,
            Ty::Newtype { id, base, .. } => {
                self.newtypes_by_id
                    .get(id)
                    .is_some_and(|n| n.constraint.is_some())
                    || self.mentions_subset(base, depth + 1)
            }
            Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Ghost(t) => {
                self.mentions_subset(t, depth + 1)
            }
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.mentions_subset(k, depth + 1) || self.mentions_subset(v, depth + 1)
            }
            Ty::Tuple(tys) => any(tys),
            Ty::Datatype { args, .. } => any(args),
            Ty::Opaque { .. } => {
                let under = self.resolve_opaque_underlying(ty);
                !matches!(under, Ty::Opaque { .. }) && self.mentions_subset(under, depth + 1)
            }
            _ => false,
        }
    }

    /// The declared parents of `ty`, with its type arguments.
    fn declared_parents(&self, ty: &Ty) -> Vec<Ty> {
        let program = &self.prog.program;
        let (params, args, extends) = match ty {
            Ty::Class { id, args, .. } => match self.classes_by_id.get(id) {
                Some(c) => (&c.type_params, args.as_slice(), &c.extends),
                None => return Vec::new(),
            },
            Ty::Trait { id, args, .. } => match self.traits_by_id.get(id) {
                Some(t) => (&t.type_params, args.as_slice(), &t.extends),
                None => return Vec::new(),
            },
            Ty::Datatype { id, args, .. } => match self.datatypes_by_id.get(id) {
                Some(d) => (&d.type_params, args.as_slice(), &d.extends),
                None => return Vec::new(),
            },
            Ty::Newtype { id, .. } => match self.newtypes_by_id.get(id) {
                Some(n) => (&n.type_params, [].as_slice(), &n.extends),
                None => return Vec::new(),
            },
            Ty::Opaque { id, args, .. } => match program.opaques.iter().find(|o| o.id == *id) {
                Some(o) => (&o.type_params, args.as_slice(), &o.extends),
                None => return Vec::new(),
            },
            Ty::TypeParam { id, .. } => {
                return program
                    .type_param_bounds
                    .get(id)
                    .cloned()
                    .unwrap_or_default();
            }
            _ => return Vec::new(),
        };
        let mapping: Vec<(u32, Ty)> = params
            .iter()
            .map(|p| p.id)
            .zip(args.iter().cloned())
            .collect();
        extends
            .iter()
            .map(|p| p.substitute_params(&mapping))
            .collect()
    }

    /// All trait types above `ty`, with their type arguments.
    fn trait_supertypes(&self, ty: &Ty) -> Vec<Ty> {
        let mut out: Vec<Ty> = Vec::new();
        let mut work = self.declared_parents(ty);
        while let Some(p) = work.pop() {
            let p = p.unwrap_subset_base().clone();
            if matches!(p, Ty::Trait { .. }) && !out.contains(&p) && out.len() < 256 {
                work.extend(self.declared_parents(&p));
                out.push(p);
            }
        }
        out
    }

    /// Whether each value of type `src` has type `dst` by the declarations alone.
    #[must_use]
    pub fn is_static_subtype(&self, src: &Ty, dst: &Ty) -> bool {
        self.static_subtype_at(src, dst, 0)
    }

    #[allow(clippy::too_many_lines)]
    fn static_subtype_at(&self, src: &Ty, dst: &Ty, depth: usize) -> bool {
        if depth > MAX_DEPTH || matches!(src, Ty::Proxy(_) | Ty::Error) {
            return false;
        }
        if src == dst {
            return true;
        }
        let sub = |a: &Ty, b: &Ty| self.static_subtype_at(a, b, depth + 1);
        let same = |a: &[Ty], b: &[Ty]| {
            a.len() == b.len()
                && a.iter()
                    .zip(b)
                    .all(|(x, y)| x == y || (sub(x, y) && sub(y, x)))
        };
        let null_ok = is_nullable(dst) || !is_nullable(src);
        match (src, dst) {
            (Ty::Ghost(a), _) => sub(a, dst),
            (_, Ty::Ghost(b)) => sub(src, b),
            (
                Ty::Subset {
                    id: i1, args: a1, ..
                },
                Ty::Subset {
                    id: i2, args: a2, ..
                },
            ) if i1 == i2 && same(a1, a2) => true,
            (Ty::Subset { base, .. }, _) => sub(base, dst),
            (Ty::Nat, Ty::Int) => true,
            // The kind in the type of a function itself can be wrong, but not the one in its use.
            (Ty::Arrow { .. }, Ty::Arrow { .. }) => {
                depth > 0 && self.is_wider_arrow(src, dst, depth)
            }
            (Ty::Seq(a), Ty::Seq(b))
            | (Ty::Set(a), Ty::Set(b))
            | (Ty::ISet(a), Ty::ISet(b))
            | (Ty::MultiSet(a), Ty::MultiSet(b)) => sub(a, b),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
                sub(k1, k2) && sub(v1, v2)
            }
            (Ty::Tuple(a), Ty::Tuple(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(x, y)| sub(x, y))
            }
            (
                Ty::Datatype {
                    id: i1, args: a1, ..
                },
                Ty::Datatype {
                    id: i2, args: a2, ..
                },
            ) => i1 == i2 && self.variant_args_below(*i1, a1, a2, depth),
            (
                Ty::Array {
                    dims: d1, elem: e1, ..
                },
                Ty::Array {
                    dims: d2, elem: e2, ..
                },
            ) => {
                d1 == d2
                    && null_ok
                    && same(
                        std::slice::from_ref(e1.as_ref()),
                        std::slice::from_ref(e2.as_ref()),
                    )
            }
            // A bound can allow null.
            (Ty::TypeParam { .. }, Ty::Object { .. } | Ty::Trait { .. }) => {
                self.declared_parents(src).iter().any(|p| sub(p, dst))
            }
            (_, Ty::Object { .. }) => {
                null_ok
                    && (self.is_ref_ty(src)
                        || self.declared_parents(src).iter().any(|p| sub(p, dst)))
            }
            (
                Ty::Class {
                    id: i1, args: a1, ..
                },
                Ty::Class {
                    id: i2, args: a2, ..
                },
            )
            | (
                Ty::Trait {
                    id: i1, args: a1, ..
                },
                Ty::Trait {
                    id: i2, args: a2, ..
                },
            ) if i1 == i2 => null_ok && same(a1, a2),
            (_, Ty::Trait { id, args, .. }) => {
                null_ok
                    && self.trait_supertypes(src).iter().any(|p| {
                        matches!(p, Ty::Trait { id: pid, args: pargs, .. }
                            if pid == id && same(pargs, args))
                    })
            }
            (
                Ty::Opaque {
                    id: i1, args: a1, ..
                },
                Ty::Opaque {
                    id: i2, args: a2, ..
                },
            ) if i1 == i2 && self.variant_args_below(*i1, a1, a2, depth) => true,
            (Ty::Opaque { .. }, _) | (_, Ty::Opaque { .. }) => {
                let (a, b) = (
                    self.resolve_opaque_underlying(src),
                    self.resolve_opaque_underlying(dst),
                );
                (a != src || b != dst) && sub(a, b)
            }
            _ => false,
        }
    }

    /// Each value of type `src` inside another value has the type `dst`.
    pub(super) fn is_wider_part(&self, src: &Ty, dst: &Ty) -> bool {
        self.static_subtype_at(src, dst, 1)
    }

    /// Each function of type `src` is a value of the arrow type `dst`, which has a kind that is not
    /// more specific. Only `~>` also allows other types, in the direction of the variance.
    pub(super) fn is_wider_arrow(&self, src: &Ty, dst: &Ty, depth: usize) -> bool {
        let (
            Ty::Arrow {
                params: own,
                ret,
                kind: from,
            },
            Ty::Arrow {
                params,
                ret: to_ret,
                kind,
            },
        ) = (src, dst)
        else {
            return false;
        };
        if super::arrow_freedom(*from) > super::arrow_freedom(*kind) {
            return false;
        }
        let sub = |a: &Ty, b: &Ty| self.static_subtype_at(a, b, depth + 1);
        own == params && ret == to_ret
            || *kind == ArrowKind::Total
                && own.len() == params.len()
                && params.iter().zip(own).all(|(to, from)| sub(to, from))
                && sub(ret, to_ret)
    }

    fn variant_args_below(&self, id: DefId, a: &[Ty], b: &[Ty], depth: usize) -> bool {
        let opaque = || (self.prog.program.find_opaque(id)).map(|o| &o.type_params);
        let datatype = (self.datatypes_by_id.get(&id)).map(|d| &d.type_params);
        let params = (datatype.or_else(opaque)).map_or(&[][..], Vec::as_slice);
        a.len() == b.len()
            && a.iter().zip(b).enumerate().all(|(i, (x, y))| {
                let up = || self.static_subtype_at(x, y, depth + 1);
                let down = || self.static_subtype_at(y, x, depth + 1);
                let variance = params
                    .get(i)
                    .and_then(|p| self.prog.program.type_param_variances.get(&p.id));
                match variance {
                    // The second one is the variance of `*`.
                    Some(
                        bayleaf_syntax::TypeVariance::Covariant
                        | bayleaf_syntax::TypeVariance::Nonvariant,
                    ) => up(),
                    Some(bayleaf_syntax::TypeVariance::Contravariant) => down(),
                    _ => x == y || (up() && down()),
                }
            })
    }

    /// Starts a procedure. Its type parameters, and those of the type that contains it, have one
    /// value each in the procedure.
    pub(super) fn fix_type_params(
        &mut self,
        owner: Option<DefId>,
        own: &[bayleaf_resolve::TypeParamHir],
    ) {
        let of_owner = owner.map_or(&[][..], |id| self.type_params_of(id));
        self.constant_type_params = of_owner.iter().chain(own).map(|p| p.id).collect();
    }

    /// Ends a procedure: an axiom must not mention its fixed type parameters.
    pub(super) fn release_type_params(&mut self) {
        self.constant_type_params.clear();
    }

    /// Runs `f` while the type parameters of a declaration stand for the type arguments of the
    /// object `owner`.
    pub(super) fn with_type_args_of<R>(
        &mut self,
        owner: &BoogieExpr,
        params: &[u32],
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let saved = self.active_type_param_tags.clone();
        for (i, id) in params.iter().enumerate() {
            self.active_type_param_tags
                .insert(*id, type_arg_of(owner.clone(), i));
        }
        let out = f(self);
        self.active_type_param_tags = saved;
        out
    }

    /// Declares the trait predicates in use, with one fact for each declared descendant.
    pub(super) fn emit_trait_predicates(&mut self) {
        let mut emitted: HashSet<DefId> = HashSet::new();
        loop {
            let next = self
                .tested_traits
                .borrow()
                .iter()
                .copied()
                .find(|id| !emitted.contains(id));
            let Some(id) = next else { break };
            emitted.insert(id);
            self.emit_trait_predicate(id);
        }
    }

    /// An instance of a trait is an instance for its own type arguments, `$TyArgOf`.
    fn emit_own_type_args(
        &mut self,
        id: DefId,
        name: &str,
        sort: BoogieSort,
        arg_vars: &[(String, BoogieSort)],
    ) {
        if !(self.ty_arg_fns.borrow().values()).any(|(owner, _)| *owner == id) {
            return;
        }
        let o = BoogieExpr::var("o");
        let mut args = vec![o.clone()];
        args.extend(arg_vars.iter().map(|(a, _)| BoogieExpr::var(a)));
        let given = BoogieExpr::app(name, args);
        let mut own = vec![o.clone()];
        own.extend((0..arg_vars.len()).map(|i| self.ty_arg_of(id, i, o.clone())));
        let mut vars = vec![("o".to_owned(), sort)];
        vars.extend(arg_vars.iter().cloned());
        self.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vars,
                vec![vec![given.clone()]],
                None,
                BoogieExpr::implies(given, BoogieExpr::app(name, own)),
            ),
            uses: vec![name.to_owned()],
        });
    }

    fn emit_trait_predicate(&mut self, id: DefId) {
        let Some(tr) = self.traits_by_id.get(&id).copied() else {
            return;
        };
        let name = trait_predicate(id);
        let sort = if self.trait_is_ref_trait(id) {
            BoogieSort::Ref
        } else {
            BoogieSort::Box
        };
        let arg_vars: Vec<(String, BoogieSort)> = (0..tr.type_params.len())
            .map(|i| (format!("$x{i}"), BoogieSort::Int))
            .collect();
        let mut params = vec![("o".to_owned(), sort.clone())];
        params.extend(arg_vars.iter().cloned());
        self.decls.push(BoogieDecl::Function {
            name: name.clone(),
            params,
            ret: BoogieSort::Bool,
            body: None,
            uses: vec![name.clone()],
        });
        self.emit_own_type_args(id, &name, sort, &arg_vars);
        let program = &self.prog.program;
        let own = |ps: &[bayleaf_resolve::TypeParamHir]| -> Vec<Ty> {
            ps.iter()
                .map(|p| Ty::TypeParam {
                    id: p.id,
                    name: p.name.clone(),
                })
                .collect()
        };
        for c in &program.classes {
            let ty = Ty::Class {
                id: c.id,
                name: c.name.clone(),
                args: own(&c.type_params),
                nullable: false,
            };
            let ids: Vec<u32> = c.type_params.iter().map(|p| p.id).collect();
            self.emit_implementer(id, &arg_vars, &ty, &ids);
        }
        for d in &program.datatypes {
            // The type arguments of a datatype value are not recorded in the value.
            if d.type_params.is_empty() {
                let ty = Ty::Datatype {
                    id: d.id,
                    name: d.name.clone(),
                    args: Vec::new(),
                };
                self.emit_implementer(id, &arg_vars, &ty, &[]);
            }
        }
        for n in &program.newtypes {
            if n.type_params.is_empty() {
                let ty = Ty::Newtype {
                    id: n.id,
                    name: n.name.clone(),
                    base: Box::new(n.base.clone()),
                };
                self.emit_implementer(id, &arg_vars, &ty, &[]);
            }
        }
        for t in &program.traits {
            let ty = Ty::Trait {
                id: t.id,
                name: t.name.clone(),
                args: own(&t.type_params),
                nullable: false,
            };
            self.emit_child_trait(id, &t.type_params, &ty);
        }
    }

    /// `o` has type `ty` ==> the predicate of the trait `id` holds for `o`.
    fn emit_implementer(
        &mut self,
        id: DefId,
        arg_vars: &[(String, BoogieSort)],
        ty: &Ty,
        params: &[u32],
    ) {
        let parents: Vec<Vec<Ty>> = self
            .trait_supertypes(ty)
            .into_iter()
            .filter_map(|p| match p {
                Ty::Trait { id: pid, args, .. } if pid == id => Some(args),
                _ => None,
            })
            .collect();
        for args in parents {
            let o = BoogieExpr::var("o");
            let value = if self.trait_is_ref_trait(id) {
                o.clone()
            } else {
                self.box_expr(o.clone(), ty)
            };
            let sort = self.sort_of_ty(ty);
            let axiom = self.with_type_args_of(&o, params, |ctx| {
                let mut guard = ctx.type_constraint(&o, ty);
                for ((x, _), arg) in arg_vars.iter().zip(&args) {
                    let tag = ctx.known_type_tag(arg)?;
                    conjoin(&mut guard, BoogieExpr::eq(BoogieExpr::var(x), tag));
                }
                let mut call = vec![value];
                call.extend(arg_vars.iter().map(|(x, _)| BoogieExpr::var(x)));
                let goal = BoogieExpr::app(trait_predicate(id), call);
                let mut vars = vec![("o".to_owned(), sort)];
                vars.extend(arg_vars.iter().cloned());
                Some(BoogieExpr::forall(
                    vars,
                    vec![vec![goal.clone()]],
                    None,
                    match guard {
                        Some(g) => BoogieExpr::implies(g, goal),
                        None => goal,
                    },
                ))
            });
            if let Some(expr) = axiom {
                self.decls.push(BoogieDecl::Axiom {
                    expr,
                    uses: vec![trait_predicate(id)],
                });
            }
        }
    }

    /// The predicate of a trait implies the predicate of each trait above it.
    fn emit_child_trait(&mut self, id: DefId, params: &[bayleaf_resolve::TypeParamHir], ty: &Ty) {
        let Ty::Trait { id: child, .. } = ty else {
            return;
        };
        let child = *child;
        if child == id {
            return;
        }
        for parent in self.trait_supertypes(ty) {
            let Ty::Trait { id: pid, args, .. } = &parent else {
                continue;
            };
            if *pid != id {
                continue;
            }
            let saved = self.active_type_param_tags.clone();
            let sort = self.sort_of_ty(ty);
            let mut vars = vec![("o".to_owned(), sort)];
            let mut child_call = vec![BoogieExpr::var("o")];
            for (i, p) in params.iter().enumerate() {
                let y = format!("$y{i}");
                self.active_type_param_tags
                    .insert(p.id, BoogieExpr::var(&y));
                child_call.push(BoogieExpr::var(&y));
                vars.push((y, BoogieSort::Int));
            }
            let tags: Option<Vec<_>> = args.iter().map(|a| self.known_type_tag(a)).collect();
            let o = BoogieExpr::var("o");
            let value = self.coerce_to_expected_sort(o.clone(), ty, &parent);
            self.active_type_param_tags = saved;
            let Some(tags) = tags else { continue };
            let premise = BoogieExpr::app(trait_predicate(child), child_call);
            let mut guard = premise.clone();
            if self.sort_of_ty(ty) == BoogieSort::Ref && !self.trait_is_ref_trait(id) {
                guard = BoogieExpr::and(non_null(&o), guard);
            }
            let mut call = vec![value];
            call.extend(tags);
            self.tested_traits.borrow_mut().insert(child);
            self.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    vars,
                    vec![vec![premise]],
                    None,
                    BoogieExpr::implies(guard, BoogieExpr::app(trait_predicate(id), call)),
                ),
                uses: vec![trait_predicate(child)],
            });
        }
    }
}
