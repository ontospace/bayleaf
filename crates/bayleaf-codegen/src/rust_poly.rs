use std::collections::{HashMap, HashSet};

use bayleaf_resolve::hir::{
    ClassHir, DatatypeFieldHir, DatatypeHir, FunctionHir, MethodHir, NewtypeHir, TraitHir,
    TypeParamHir, TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedStmt, TypedStmtKind, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};

use crate::common::{CodegenCtx, RUST_RESERVED, is_ghost_stmt_in};
use crate::dast::{
    CompiledProgram, binder_type_constraints, collect_transitive_traits, infer_enclosing_type_args,
    owner_type_params, sanitize_ident, subst_ty_params,
};
use crate::rust_gen::{
    ImplKind, RustGen, emit_function_ex, emit_method_ex, emit_method_stmt, fmt_type_params_decl,
    fmt_type_params_use, has_unused_dt_type_param, is_boxed_field, rust_cast_str, rust_default,
    rust_expr, rust_ty, setup_proxy_type_params,
};

pub const RUST_POLY_PRELUDE: &str = r#"
trait DafnyDyn: Any {
    fn as_any(&self) -> &dyn Any;
    fn dafny_has_type(&self, tag: &str) -> bool;
    fn dafny_is_ref(&self) -> bool;
    fn dafny_ptr_addr(&self) -> usize;
    fn dafny_type_tag(&self) -> &'static str;
    fn dafny_eq(&self, other: &dyn DafnyDyn) -> bool;
    fn dafny_cmp(&self, other: &dyn DafnyDyn) -> Ordering;
    fn dafny_fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result;
}

impl DafnyClassName for u8 {
    fn dafny_class_name() -> &'static str { "<object>" }
    fn dafny_type_tags() -> &'static [&'static str] { &["object"] }
}

struct DafnyRefDyn<T: DafnyClassName + 'static> {
    inner: DafnyRef<T>,
}
impl<T: DafnyClassName + 'static> DafnyDyn for DafnyRefDyn<T> {
    fn as_any(&self) -> &dyn Any { self }
    fn dafny_has_type(&self, tag: &str) -> bool {
        tag == "object" || T::dafny_type_tags().contains(&tag)
    }
    fn dafny_is_ref(&self) -> bool { true }
    fn dafny_ptr_addr(&self) -> usize { self.inner.ptr_addr() }
    fn dafny_type_tag(&self) -> &'static str { T::dafny_class_name() }
    fn dafny_eq(&self, other: &dyn DafnyDyn) -> bool {
        other.dafny_is_ref() && self.inner.ptr_addr() == other.dafny_ptr_addr()
    }
    fn dafny_cmp(&self, other: &dyn DafnyDyn) -> Ordering {
        if other.dafny_is_ref() {
            self.inner.ptr_addr().cmp(&other.dafny_ptr_addr())
        } else {
            Ordering::Less
        }
    }
    fn dafny_fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { self.inner.fmt_dafny(f) }
}

struct DafnyValDyn<T: Clone + PartialEq + Ord + DafnyPrint + 'static> {
    val: T,
    tags: &'static [&'static str],
}
impl<T: Clone + PartialEq + Ord + DafnyPrint + 'static> DafnyDyn for DafnyValDyn<T> {
    fn as_any(&self) -> &dyn Any { self }
    fn dafny_has_type(&self, tag: &str) -> bool { self.tags.contains(&tag) }
    fn dafny_is_ref(&self) -> bool { false }
    fn dafny_ptr_addr(&self) -> usize { 0 }
    fn dafny_type_tag(&self) -> &'static str { self.tags.first().copied().unwrap_or("<value>") }
    fn dafny_eq(&self, other: &dyn DafnyDyn) -> bool {
        other.as_any().downcast_ref::<Self>().is_some_and(|o| self.val == o.val)
    }
    fn dafny_cmp(&self, other: &dyn DafnyDyn) -> Ordering {
        if other.dafny_is_ref() {
            Ordering::Greater
        } else if let std::option::Option::Some(o) = other.as_any().downcast_ref::<Self>() {
            self.val.cmp(&o.val)
        } else {
            self.dafny_type_tag().cmp(other.dafny_type_tag())
        }
    }
    fn dafny_fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { self.val.fmt_dafny(f) }
}

#[derive(Clone)]
struct DafnyObject(std::option::Option<Rc<dyn DafnyDyn>>);
impl Default for DafnyObject {
    fn default() -> Self { Self(std::option::Option::None) }
}
impl DafnyObject {
    fn null() -> Self { Self(std::option::Option::None) }
    fn is_null(&self) -> bool { self.0.is_none() }
    fn plain() -> Self { Self::from_ref(DafnyRef::new(0_u8)) }
    fn from_ref<T: DafnyClassName + 'static>(r: DafnyRef<T>) -> Self {
        if r.is_null() {
            Self::null()
        } else {
            Self(std::option::Option::Some(Rc::new(DafnyRefDyn { inner: r })))
        }
    }
    fn from_val<T: Clone + PartialEq + Ord + DafnyPrint + 'static>(
        v: T,
        tags: &'static [&'static str],
    ) -> Self {
        Self(std::option::Option::Some(Rc::new(DafnyValDyn { val: v, tags })))
    }
    fn has_type(&self, tag: &str) -> bool {
        self.0.as_ref().is_some_and(|d| d.dafny_has_type(tag))
    }
    fn downcast_ref_opt<T: DafnyClassName + 'static>(&self) -> std::option::Option<DafnyRef<T>> {
        self.0
            .as_ref()
            .and_then(|d| d.as_any().downcast_ref::<DafnyRefDyn<T>>())
            .map(|w| w.inner.clone())
    }
    fn downcast_ref<T: DafnyClassName + 'static>(&self) -> DafnyRef<T> {
        if self.0.is_none() {
            return DafnyRef::null();
        }
        self.downcast_ref_opt::<T>().expect("invalid object downcast")
    }
    fn downcast_val_opt<T: Clone + PartialEq + Ord + DafnyPrint + 'static>(
        &self,
    ) -> std::option::Option<T> {
        self.0
            .as_ref()
            .and_then(|d| d.as_any().downcast_ref::<DafnyValDyn<T>>())
            .map(|w| w.val.clone())
    }
    fn downcast_val<T: Clone + PartialEq + Ord + DafnyPrint + 'static>(&self) -> T {
        self.downcast_val_opt::<T>().expect("invalid trait value downcast")
    }
}
impl PartialEq for DafnyObject {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (std::option::Option::None, std::option::Option::None) => true,
            (std::option::Option::Some(a), std::option::Option::Some(b)) => a.dafny_eq(&**b),
            _ => false,
        }
    }
}
impl Eq for DafnyObject {}
impl PartialOrd for DafnyObject {
    fn partial_cmp(&self, other: &Self) -> std::option::Option<Ordering> {
        std::option::Option::Some(self.cmp(other))
    }
}
impl Ord for DafnyObject {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (std::option::Option::None, std::option::Option::None) => Ordering::Equal,
            (std::option::Option::None, std::option::Option::Some(_)) => Ordering::Less,
            (std::option::Option::Some(_), std::option::Option::None) => Ordering::Greater,
            (std::option::Option::Some(a), std::option::Option::Some(b)) => a.dafny_cmp(&**b),
        }
    }
}
impl fmt::Debug for DafnyObject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            std::option::Option::None => f.write_str("null"),
            std::option::Option::Some(d) => write!(f, "DafnyObject({})", d.dafny_type_tag()),
        }
    }
}
impl DafnyPrint for DafnyObject {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            std::option::Option::None => write!(f, "null"),
            std::option::Option::Some(d) => d.dafny_fmt(f),
        }
    }
}

fn dafny_coerce_any<A: 'static, B: Clone + 'static>(v: A) -> B {
    let any_ref: &dyn Any = &v;
    any_ref
        .downcast_ref::<B>()
        .expect("invalid generic trait specialization")
        .clone()
}
"#;

pub fn type_tags_for_def(cp: &CompiledProgram<'_>, id: DefId) -> Vec<String> {
    let mut tags = Vec::new();
    let own_tag = if cp.classes.contains_key(&id) {
        format!("cls:{}", id.0)
    } else if cp.datatypes.contains_key(&id) {
        format!("dt:{}", id.0)
    } else if cp.newtypes.contains_key(&id) {
        format!("nt:{}", id.0)
    } else if cp.traits.contains_key(&id) {
        format!("tr:{}", id.0)
    } else {
        return tags;
    };
    tags.push(own_tag);
    for (tr, _) in collect_transitive_traits(cp, id, &[]) {
        let tt = format!("tr:{}", tr.id.0);
        if !tags.contains(&tt) {
            tags.push(tt);
        }
    }
    tags
}

pub fn format_tags_slice_lit(tags: &[String]) -> String {
    let quoted: Vec<String> = tags.iter().map(|t| format!("\"{t}\"")).collect();
    format!("&[{}]", quoted.join(", "))
}

pub fn is_ref_or_trait_ty(cp: &CompiledProgram<'_>, ty: &Ty) -> bool {
    matches!(
        cp.unwrap_ty(ty),
        Ty::Class { .. } | Ty::Trait { .. } | Ty::Object { .. } | Ty::Array { .. }
    )
}

pub fn is_assignable_ty(cp: &CompiledProgram<'_>, from: &Ty, to: &Ty) -> bool {
    let f = cp.unwrap_ty(from);
    let t = cp.unwrap_ty(to);
    if f == t {
        return true;
    }
    match (f, t) {
        (_, Ty::Object { .. }) if is_ref_or_trait_ty(cp, f) => true,
        (Ty::Class { id: fid, .. }, Ty::Trait { id: tid, .. })
        | (Ty::Datatype { id: fid, .. }, Ty::Trait { id: tid, .. })
        | (Ty::Newtype { id: fid, .. }, Ty::Trait { id: tid, .. })
        | (Ty::Trait { id: fid, .. }, Ty::Trait { id: tid, .. }) => {
            *fid == *tid
                || collect_transitive_traits(cp, *fid, &[])
                    .iter()
                    .any(|(tr, _)| tr.id == *tid)
        }
        (Ty::Seq(a), Ty::Seq(b))
        | (Ty::Set(a) | Ty::ISet(a), Ty::Set(b) | Ty::ISet(b))
        | (Ty::MultiSet(a), Ty::MultiSet(b)) => is_assignable_ty(cp, a, b),
        (Ty::Map(k1, v1) | Ty::IMap(k1, v1), Ty::Map(k2, v2) | Ty::IMap(k2, v2)) => {
            is_assignable_ty(cp, k1, k2) && is_assignable_ty(cp, v1, v2)
        }
        (
            Ty::Datatype {
                id: i1, args: a1, ..
            },
            Ty::Datatype {
                id: i2, args: a2, ..
            },
        ) if i1 == i2 && a1.len() == a2.len() => true,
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
        ) if p1.len() == p2.len() => is_assignable_ty(cp, r1, r2),
        (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => xs
            .iter()
            .zip(ys.iter())
            .all(|(x, y)| is_assignable_ty(cp, x, y)),
        _ => false,
    }
}

pub fn common_supertype(cp: &CompiledProgram<'_>, a: &Ty, b: &Ty) -> Ty {
    let ua = cp.unwrap_ty(a);
    let ub = cp.unwrap_ty(b);
    if ua == ub {
        return ua.clone();
    }
    if is_assignable_ty(cp, ua, ub) {
        return ub.clone();
    }
    if is_assignable_ty(cp, ub, ua) {
        return ua.clone();
    }
    match (ua, ub) {
        (Ty::Seq(x), Ty::Seq(y)) => Ty::Seq(Box::new(common_supertype(cp, x, y))),
        (Ty::Set(x), Ty::Set(y)) => Ty::Set(Box::new(common_supertype(cp, x, y))),
        (Ty::ISet(x), Ty::ISet(y)) => Ty::ISet(Box::new(common_supertype(cp, x, y))),
        (Ty::MultiSet(x), Ty::MultiSet(y)) => Ty::MultiSet(Box::new(common_supertype(cp, x, y))),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) => Ty::Map(
            Box::new(common_supertype(cp, k1, k2)),
            Box::new(common_supertype(cp, v1, v2)),
        ),
        (
            Ty::Datatype {
                id: i1,
                name,
                args: a1,
            },
            Ty::Datatype {
                id: i2, args: a2, ..
            },
        ) if i1 == i2 && a1.len() == a2.len() => {
            let args = a1
                .iter()
                .zip(a2.iter())
                .map(|(x, y)| common_supertype(cp, x, y))
                .collect();
            Ty::Datatype {
                id: *i1,
                name: name.clone(),
                args,
            }
        }
        (x, y) if is_ref_or_trait_ty(cp, x) && is_ref_or_trait_ty(cp, y) => {
            find_common_trait(cp, x, y).unwrap_or(Ty::Object { nullable: true })
        }
        _ => ua.clone(),
    }
}

fn is_nullable_ref_ty(cp: &CompiledProgram<'_>, ty: &Ty) -> bool {
    matches!(
        cp.unwrap_ty(ty),
        Ty::Object { nullable: true }
            | Ty::Class { nullable: true, .. }
            | Ty::Trait { nullable: true, .. }
            | Ty::Array { nullable: true, .. }
    )
}

fn collect_self_and_traits<'a>(
    cp: &'a CompiledProgram<'a>,
    ty: &Ty,
) -> Vec<(&'a TraitHir, Vec<Ty>)> {
    let mut out = Vec::new();
    match cp.unwrap_ty(ty) {
        Ty::Trait { id, args, .. } => {
            if let Some(tr) = cp.traits.get(id).copied() {
                out.push((tr, args.clone()));
            }
            out.extend(collect_transitive_traits(cp, *id, args));
        }
        Ty::Class { id, args, .. } | Ty::Datatype { id, args, .. } => {
            out = collect_transitive_traits(cp, *id, args);
        }
        Ty::Newtype { id, .. } => {
            out = collect_transitive_traits(cp, *id, &[]);
        }
        _ => {}
    }
    out
}

fn find_common_trait(cp: &CompiledProgram<'_>, x: &Ty, y: &Ty) -> Option<Ty> {
    let x_traits = collect_self_and_traits(cp, x);
    let y_traits = collect_self_and_traits(cp, y);
    if x_traits.is_empty() || y_traits.is_empty() {
        return None;
    }
    let nullable = is_nullable_ref_ty(cp, x) || is_nullable_ref_ty(cp, y);
    for (tr_x, args_x) in &x_traits {
        if let Some((_, args_y)) = y_traits.iter().find(|(tr_y, _)| tr_y.id == tr_x.id) {
            let args = if args_x.len() == args_y.len() {
                args_x
                    .iter()
                    .zip(args_y.iter())
                    .map(|(a, b)| common_supertype(cp, a, b))
                    .collect()
            } else {
                args_x.clone()
            };
            return Some(Ty::Trait {
                id: tr_x.id,
                name: tr_x.name.clone(),
                args,
                nullable,
            });
        }
    }
    None
}

fn trait_wrap_ctor(
    cp: &CompiledProgram<'_>,
    ctx: &CodegenCtx<'_>,
    id: DefId,
    args: &[Ty],
    inner: &str,
) -> String {
    let tname = ctx.ty_name(id);
    if args.is_empty() {
        format!("{tname}({inner})")
    } else {
        let ps: Vec<String> = args.iter().map(|a| rust_ty(cp, ctx, a)).collect();
        format!(
            "{tname}::<{}>({inner}, std::marker::PhantomData)",
            ps.join(", ")
        )
    }
}

fn wrap_obj_to_target(
    cp: &CompiledProgram<'_>,
    ctx: &CodegenCtx<'_>,
    obj_expr: &str,
    to: &Ty,
) -> String {
    match cp.unwrap_ty(to) {
        Ty::Trait { id, args, .. } => trait_wrap_ctor(cp, ctx, *id, args, obj_expr),
        _ => obj_expr.to_owned(),
    }
}

pub fn rust_coerce(
    g: &mut RustGen<'_>,
    expr_s: &str,
    from_ty: &Ty,
    to_ty: &Ty,
) -> Result<String, String> {
    let cp = g.ctx.cp;
    let from_sub;
    let to_sub;
    let (from_ty, to_ty) = if g.ctx.tp_subst.is_empty() {
        (from_ty, to_ty)
    } else {
        from_sub = subst_ty_params(from_ty, &g.ctx.tp_subst);
        to_sub = subst_ty_params(to_ty, &g.ctx.tp_subst);
        (&from_sub, &to_sub)
    };
    let src = cp.unwrap_ty(from_ty);
    let dst = cp.unwrap_ty(to_ty);
    let src_rust = rust_ty(cp, &g.ctx, src);
    let dst_rust = rust_ty(cp, &g.ctx, dst);
    if expr_s == "DafnyRef::null()" {
        return rust_coerce_null(g, expr_s, dst);
    }
    if src_rust == dst_rust {
        return Ok(expr_s.to_owned());
    }
    if matches!(dst, Ty::Proxy(_) | Ty::Error) {
        return Ok(expr_s.to_owned());
    }
    if matches!(src, Ty::Proxy(_) | Ty::Error) {
        return Ok(format!(
            "dafny_coerce_any::<{src_rust}, {dst_rust}>({expr_s})"
        ));
    }
    rust_coerce_pair(g, expr_s, src, dst, &src_rust, &dst_rust)
}

fn rust_coerce_pair(
    g: &mut RustGen<'_>,
    expr_s: &str,
    src: &Ty,
    dst: &Ty,
    src_rust: &str,
    dst_rust: &str,
) -> Result<String, String> {
    let cp = g.ctx.cp;
    match (src, dst) {
        (Ty::Class { .. } | Ty::Array { .. }, Ty::Object { .. } | Ty::Trait { .. }) => {
            let obj = format!("DafnyObject::from_ref({expr_s})");
            Ok(wrap_obj_to_target(cp, &g.ctx, &obj, dst))
        }
        (
            Ty::Datatype { id, .. } | Ty::Newtype { id, .. },
            Ty::Object { .. } | Ty::Trait { .. },
        ) => {
            let tags = format_tags_slice_lit(&type_tags_for_def(cp, *id));
            let obj = format!("DafnyObject::from_val({expr_s}, {tags})");
            Ok(wrap_obj_to_target(cp, &g.ctx, &obj, dst))
        }
        (Ty::Trait { .. }, Ty::Object { .. }) => Ok(format!("({expr_s}).0")),
        (Ty::Trait { .. }, Ty::Trait { id, args, .. }) => Ok(trait_wrap_ctor(
            cp,
            &g.ctx,
            *id,
            args,
            &format!("({expr_s}).0"),
        )),
        (Ty::Object { .. }, Ty::Trait { id, args, .. }) => {
            Ok(trait_wrap_ctor(cp, &g.ctx, *id, args, expr_s))
        }
        (Ty::Object { .. }, Ty::Class { .. } | Ty::Array { .. }) => {
            let target_inner = rust_inner_ref_ty(cp, &g.ctx, dst);
            Ok(format!("({expr_s}).downcast_ref::<{target_inner}>()"))
        }
        (Ty::Trait { .. }, Ty::Class { .. } | Ty::Array { .. }) => {
            let target_inner = rust_inner_ref_ty(cp, &g.ctx, dst);
            Ok(format!("({expr_s}).0.downcast_ref::<{target_inner}>()"))
        }
        (Ty::Object { .. }, Ty::Datatype { .. } | Ty::Newtype { .. }) => {
            Ok(format!("({expr_s}).downcast_val::<{dst_rust}>()"))
        }
        (Ty::Trait { .. }, Ty::Datatype { .. } | Ty::Newtype { .. }) => {
            Ok(format!("({expr_s}).0.downcast_val::<{dst_rust}>()"))
        }
        (Ty::Seq(a), Ty::Seq(b)) => {
            if expr_s == "Vec::<i128>::new()" || expr_s == "Vec::new()" {
                Ok(format!("Vec::<{}>::new()", rust_ty(cp, &g.ctx, b)))
            } else {
                let step = rust_coerce(g, "_e", a, b)?;
                Ok(format!(
                    "({expr_s}).into_iter().map(|_e| {step}).collect::<Vec<_>>()"
                ))
            }
        }
        (Ty::Set(a) | Ty::ISet(a), Ty::Set(b) | Ty::ISet(b)) => {
            if expr_s == "BTreeSet::<i128>::new()" || expr_s == "BTreeSet::new()" {
                Ok(format!("BTreeSet::<{}>::new()", rust_ty(cp, &g.ctx, b)))
            } else {
                let step = rust_coerce(g, "_e", a, b)?;
                Ok(format!(
                    "({expr_s}).into_iter().map(|_e| {step}).collect::<BTreeSet<_>>()"
                ))
            }
        }
        (Ty::MultiSet(a), Ty::MultiSet(b)) => {
            if expr_s == "DafnyMultiSet::<i128>::new()" || expr_s == "DafnyMultiSet::new()" {
                Ok(format!(
                    "DafnyMultiSet::<{}>::new()",
                    rust_ty(cp, &g.ctx, b)
                ))
            } else {
                let step = rust_coerce(g, "_e.clone()", a, b)?;
                Ok(format!("({expr_s}).map_keys(|_e| {step})"))
            }
        }
        (Ty::Map(k1, v1) | Ty::IMap(k1, v1), Ty::Map(k2, v2) | Ty::IMap(k2, v2)) => {
            rust_coerce_map(g, expr_s, k1, v1, k2, v2)
        }
        (Ty::Tuple(xs), Ty::Tuple(ys)) => rust_coerce_tuple(g, expr_s, xs, ys),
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
        ) => rust_coerce_arrow(g, expr_s, p1, r1, p2, r2),
        (
            Ty::Datatype {
                id: i1, args: a1, ..
            },
            Ty::Datatype {
                id: i2, args: a2, ..
            },
        ) if i1 == i2 && a1.len() == a2.len() => rust_coerce_datatype(g, expr_s, *i1, a1, a2),
        (Ty::TypeParam { .. }, _) | (_, Ty::TypeParam { .. }) => Ok(format!(
            "dafny_coerce_any::<{src_rust}, {dst_rust}>({expr_s})"
        )),
        _ => Ok(expr_s.to_owned()),
    }
}

fn rust_coerce_map(
    g: &mut RustGen<'_>,
    expr_s: &str,
    k1: &Ty,
    v1: &Ty,
    k2: &Ty,
    v2: &Ty,
) -> Result<String, String> {
    if expr_s == "BTreeMap::<i128, i128>::new()" || expr_s == "BTreeMap::new()" {
        return Ok(format!(
            "BTreeMap::<{}, {}>::new()",
            rust_ty(g.ctx.cp, &g.ctx, k2),
            rust_ty(g.ctx.cp, &g.ctx, v2)
        ));
    }
    let ks = rust_coerce(g, "_k", k1, k2)?;
    let vs = rust_coerce(g, "_v", v1, v2)?;
    Ok(format!(
        "({expr_s}).into_iter().map(|(_k, _v)| ({ks}, {vs})).collect::<BTreeMap<_, _>>()"
    ))
}

fn rust_coerce_null(g: &mut RustGen<'_>, expr_s: &str, dst: &Ty) -> Result<String, String> {
    match dst {
        Ty::Object { .. } => Ok("DafnyObject::null()".to_owned()),
        Ty::Trait { .. } => rust_default(g, dst),
        Ty::Arrow { .. } => Ok("DafnyFn::null()".to_owned()),
        Ty::Class { .. } | Ty::Array { .. } => Ok("DafnyRef::null()".to_owned()),
        Ty::TypeParam { .. } => Ok("Default::default()".to_owned()),
        _ => Ok(expr_s.to_owned()),
    }
}

pub fn rust_inner_ref_ty(cp: &CompiledProgram<'_>, ctx: &CodegenCtx<'_>, ty: &Ty) -> String {
    match cp.unwrap_ty(ty) {
        Ty::Class { id, args, .. } => {
            let base = ctx.ty_name(*id);
            if args.is_empty() {
                base
            } else {
                let ps: Vec<String> = args.iter().map(|a| rust_ty(cp, ctx, a)).collect();
                format!("{base}<{}>", ps.join(", "))
            }
        }
        Ty::Array { dims, elem, .. } => {
            let ety = rust_ty(cp, ctx, elem);
            if *dims <= 1 {
                format!("Vec<{ety}>")
            } else {
                format!("DafnyMdArray<{ety}>")
            }
        }
        other => rust_ty(cp, ctx, other),
    }
}

fn rust_coerce_tuple(
    g: &mut RustGen<'_>,
    expr_s: &str,
    xs: &[Ty],
    ys: &[Ty],
) -> Result<String, String> {
    let fxs: Vec<&Ty> = xs.iter().filter(|t| !matches!(t, Ty::Ghost(_))).collect();
    let fys: Vec<&Ty> = ys.iter().filter(|t| !matches!(t, Ty::Ghost(_))).collect();
    if fxs.is_empty() || fxs.len() != fys.len() {
        return Ok(expr_s.to_owned());
    }
    let tmp = g.ctx.fresh_tmp("_tup");
    let mut parts = Vec::with_capacity(fxs.len());
    for (idx, (a, b)) in fxs.iter().zip(fys.iter()).enumerate() {
        parts.push(rust_coerce(g, &format!("{tmp}.{idx}.clone()"), a, b)?);
    }
    let tup_body = if parts.len() == 1 {
        format!("({},)", parts[0])
    } else {
        format!("({})", parts.join(", "))
    };
    Ok(format!("{{ let {tmp} = {expr_s}; {tup_body} }}"))
}

fn rust_coerce_arrow(
    g: &mut RustGen<'_>,
    expr_s: &str,
    p1: &[Ty],
    r1: &Ty,
    p2: &[Ty],
    r2: &Ty,
) -> Result<String, String> {
    let cp1: Vec<&Ty> = p1.iter().filter(|t| !matches!(t, Ty::Ghost(_))).collect();
    let cp2: Vec<&Ty> = p2.iter().filter(|t| !matches!(t, Ty::Ghost(_))).collect();
    if cp1.len() != cp2.len() {
        return Ok(expr_s.to_owned());
    }
    let ptys2: Vec<String> = cp2.iter().map(|t| rust_ty(g.ctx.cp, &g.ctx, t)).collect();
    let rty2 = rust_ty(g.ctx.cp, &g.ctx, r2);
    let mut binds = Vec::with_capacity(cp2.len());
    let mut call_args = Vec::with_capacity(cp2.len());
    for (i, (src_p, dst_p)) in cp1.iter().zip(cp2.iter()).enumerate() {
        let pname = format!("_ca_{i}");
        binds.push(format!("{pname}: {}", ptys2[i]));
        call_args.push(rust_coerce(g, &pname, dst_p, src_p)?);
    }
    let res_s = rust_coerce(g, &format!("(_fn)({})", call_args.join(", ")), r1, r2)?;
    Ok(format!(
        "{{ let _fn = {expr_s}; if _fn.is_null() {{ DafnyFn::<dyn Fn({}) -> {rty2}>::null() }} else {{ DafnyFn::<dyn Fn({}) -> {rty2}>::new(Rc::new(move |{}| {res_s})) }} }}",
        ptys2.join(", "),
        ptys2.join(", "),
        binds.join(", ")
    ))
}

fn rust_coerce_datatype(
    g: &mut RustGen<'_>,
    expr_s: &str,
    dt_id: DefId,
    from_args: &[Ty],
    to_args: &[Ty],
) -> Result<String, String> {
    let mut f_closures = Vec::with_capacity(from_args.len() * 2);
    let new_tps: Vec<String> = to_args
        .iter()
        .map(|t| rust_ty(g.ctx.cp, &g.ctx, t))
        .collect();
    for (fa, ta) in from_args.iter().zip(to_args.iter()) {
        let f_rust = rust_ty(g.ctx.cp, &g.ctx, fa);
        let t_rust = rust_ty(g.ctx.cp, &g.ctx, ta);
        let fwd_body = rust_coerce(g, "_x.clone()", fa, ta)?;
        let inv_body = rust_coerce(g, "_x.clone()", ta, fa)?;
        f_closures.push(format!("Rc::new(|_x: &{f_rust}| {fwd_body})"));
        f_closures.push(format!("Rc::new(|_x: &{t_rust}| {inv_body})"));
    }
    if g.ctx.cp.datatypes.contains_key(&dt_id) {
        Ok(format!(
            "({expr_s})._dafny_convert::<{}>({})",
            new_tps.join(", "),
            f_closures.join(", ")
        ))
    } else {
        Ok(expr_s.to_owned())
    }
}

pub fn emit_datatype_convert(g: &mut RustGen<'_>, dt: &DatatypeHir, name: &str, tp_use: &str) {
    if dt.type_params.is_empty() {
        return;
    }
    let tp_bounds = fmt_type_params_decl(&dt.type_params, ": Clone + 'static");
    g.ctx.line(&format!("impl{tp_bounds} {name}{tp_use} {{"));
    g.ctx.indent();
    let new_tps_decl: Vec<String> = (0..dt.type_params.len())
        .map(|i| format!("__T{i}: Clone + Ord + Default + DafnyPrint + 'static"))
        .collect();
    let new_tps_use: Vec<String> = (0..dt.type_params.len())
        .map(|i| format!("__T{i}"))
        .collect();
    let mut fn_params = Vec::with_capacity(dt.type_params.len() * 2);
    for (i, tp) in dt.type_params.iter().enumerate() {
        let tname = sanitize_ident(&tp.name, RUST_RESERVED);
        fn_params.push(format!("_f{i}: Rc<dyn Fn(&{tname}) -> __T{i}>"));
        fn_params.push(format!("_inv{i}: Rc<dyn Fn(&__T{i}) -> {tname}>"));
    }
    let target_ty = format!("{name}<{}>", new_tps_use.join(", "));
    g.ctx.line(&format!(
        "fn _dafny_convert<{}>(&self, {}) -> {target_ty} {{",
        new_tps_decl.join(", "),
        fn_params.join(", ")
    ));
    g.ctx.indent();
    if dt.is_codatatype {
        let args_pass: Vec<String> = (0..dt.type_params.len())
            .flat_map(|i| [format!("_f{i}.clone()"), format!("_inv{i}.clone()")])
            .collect();
        g.ctx.line(&format!(
            "let _repr = self.force()._dafny_convert::<{}>({});",
            new_tps_use.join(", "),
            args_pass.join(", ")
        ));
        g.ctx.line(&format!("{name}::eager(_repr)"));
    } else {
        emit_datatype_enum_convert_body(g, dt, name, &new_tps_use, false);
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
    if dt.is_codatatype {
        let repr_name = format!("{name}Repr");
        g.ctx
            .line(&format!("impl{tp_bounds} {repr_name}{tp_use} {{"));
        g.ctx.indent();
        g.ctx.line(&format!(
            "fn _dafny_convert<{}>(&self, {}) -> {repr_name}<{}> {{",
            new_tps_decl.join(", "),
            fn_params.join(", "),
            new_tps_use.join(", ")
        ));
        g.ctx.indent();
        emit_datatype_enum_convert_body(g, dt, &repr_name, &new_tps_use, true);
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.dedent();
        g.ctx.line("}");
    }
}

fn emit_datatype_enum_convert_body(
    g: &mut RustGen<'_>,
    dt: &DatatypeHir,
    enum_name: &str,
    new_tps: &[String],
    _is_repr: bool,
) {
    let tp_map: HashMap<u32, usize> = dt
        .type_params
        .iter()
        .enumerate()
        .map(|(i, tp)| (tp.id, i))
        .collect();
    let new_map: HashMap<u32, String> = dt
        .type_params
        .iter()
        .enumerate()
        .map(|(i, tp)| (tp.id, new_tps[i].clone()))
        .collect();
    g.ctx.line("match self {");
    g.ctx.indent();
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
        let exec_params: Vec<&DatatypeFieldHir> =
            ctor.params.iter().filter(|p| !p.is_ghost).collect();
        if exec_params.is_empty() {
            g.ctx
                .line(&format!("{enum_name}::{cname} => {enum_name}::{cname},"));
            continue;
        }
        let mut pat_fields = Vec::with_capacity(exec_params.len());
        let mut ctor_fields = Vec::with_capacity(exec_params.len());
        for p in exec_params {
            let pname = sanitize_ident(&p.name, RUST_RESERVED);
            pat_fields.push(pname.clone());
            let boxed = is_boxed_field(g.ctx.cp, dt.id, &p.ty);
            let src_val = if boxed {
                format!("(&**{pname})")
            } else {
                pname.clone()
            };
            let mut val_expr = convert_field_for_dt(
                g.ctx.cp, &g.ctx, &src_val, &p.ty, &tp_map, &new_map, true, true,
            );
            if boxed {
                val_expr = format!("Box::new({val_expr})");
            }
            ctor_fields.push(format!("{pname}: {val_expr}"));
        }
        g.ctx.line(&format!(
            "{enum_name}::{cname} {{ {} }} => {enum_name}::{cname} {{ {} }},",
            pat_fields.join(", "),
            ctor_fields.join(", ")
        ));
    }
    if has_unused_dt_type_param(g.ctx.cp, dt) {
        g.ctx
            .line(&format!("{enum_name}::_Phantom(_) => unreachable!(),"));
    }
    g.ctx.dedent();
    g.ctx.line("}");
}

#[allow(clippy::too_many_arguments)]
fn convert_field_for_dt(
    cp: &CompiledProgram<'_>,
    ctx: &CodegenCtx<'_>,
    val_s: &str,
    ty: &Ty,
    tp_map: &HashMap<u32, usize>,
    new_map: &HashMap<u32, String>,
    covariant: bool,
    by_ref: bool,
) -> String {
    let clone_suffix = if by_ref { ".clone()" } else { "" };
    if !ty_mentions_tp(cp, ty, tp_map) {
        return format!("{val_s}{clone_suffix}");
    }
    match cp.unwrap_ty(ty) {
        Ty::TypeParam { id, .. } => {
            if let Some(&idx) = tp_map.get(id) {
                let fn_prefix = if covariant { "_f" } else { "_inv" };
                if by_ref {
                    format!("{fn_prefix}{idx}({val_s})")
                } else {
                    format!("{fn_prefix}{idx}(&({val_s}))")
                }
            } else {
                format!("{val_s}{clone_suffix}")
            }
        }
        Ty::Seq(inner) => {
            let step = convert_field_for_dt(cp, ctx, "_e", inner, tp_map, new_map, covariant, true);
            format!("({val_s}).iter().map(|_e| {step}).collect::<Vec<_>>()")
        }
        Ty::Set(inner) | Ty::ISet(inner) => {
            let step = convert_field_for_dt(cp, ctx, "_e", inner, tp_map, new_map, covariant, true);
            format!("({val_s}).iter().map(|_e| {step}).collect::<BTreeSet<_>>()")
        }
        Ty::MultiSet(inner) => {
            let step = convert_field_for_dt(cp, ctx, "_e", inner, tp_map, new_map, covariant, true);
            format!("({val_s}).map_keys(|_e| {step})")
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            let ks = convert_field_for_dt(cp, ctx, "_k", k, tp_map, new_map, covariant, true);
            let vs = convert_field_for_dt(cp, ctx, "_v", v, tp_map, new_map, covariant, true);
            format!("({val_s}).iter().map(|(_k, _v)| ({ks}, {vs})).collect::<BTreeMap<_, _>>()")
        }
        Ty::Tuple(elems) => convert_tuple_field_for_dt(
            cp,
            ctx,
            val_s,
            elems,
            tp_map,
            new_map,
            covariant,
            clone_suffix,
        ),
        Ty::Trait { id, args, .. } => {
            let base = ctx.ty_name(*id);
            let obj = format!("({val_s}).0.clone()");
            if args.is_empty() {
                format!("{base}({obj})")
            } else {
                let ps: Vec<String> = args
                    .iter()
                    .map(|a| rust_ty_with_tp_map(cp, ctx, a, new_map, covariant))
                    .collect();
                format!(
                    "{base}::<{}>({obj}, std::marker::PhantomData)",
                    ps.join(", ")
                )
            }
        }
        Ty::Datatype { id, args, .. } if !args.is_empty() && cp.datatypes.contains_key(id) => {
            convert_nested_dt_field(cp, ctx, val_s, args, tp_map, new_map, covariant)
        }
        Ty::Arrow { params, ret, .. } => convert_arrow_field_for_dt(
            cp,
            ctx,
            val_s,
            params,
            ret,
            tp_map,
            new_map,
            covariant,
            clone_suffix,
        ),
        _ => {
            let old_t = rust_ty_with_tp_map(cp, ctx, ty, &HashMap::new(), covariant);
            let new_t = rust_ty_with_tp_map(cp, ctx, ty, new_map, covariant);
            if old_t == new_t {
                format!("{val_s}{clone_suffix}")
            } else {
                format!("dafny_coerce_any::<{old_t}, {new_t}>({val_s}{clone_suffix})")
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn convert_tuple_field_for_dt(
    cp: &CompiledProgram<'_>,
    ctx: &CodegenCtx<'_>,
    val_s: &str,
    elems: &[Ty],
    tp_map: &HashMap<u32, usize>,
    new_map: &HashMap<u32, String>,
    covariant: bool,
    clone_suffix: &str,
) -> String {
    let non_ghost: Vec<&Ty> = elems
        .iter()
        .filter(|e| !matches!(e, Ty::Ghost(_)))
        .collect();
    let steps: Vec<String> = non_ghost
        .iter()
        .enumerate()
        .map(|(i, e)| {
            convert_field_for_dt(
                cp,
                ctx,
                &format!("&_dt_t.{i}"),
                e,
                tp_map,
                new_map,
                covariant,
                true,
            )
        })
        .collect();
    let body = if steps.len() == 1 {
        format!("({},)", steps[0])
    } else {
        format!("({})", steps.join(", "))
    };
    format!("{{ let _dt_t = {val_s}{clone_suffix}; {body} }}")
}

#[allow(clippy::too_many_arguments)]
fn convert_nested_dt_field(
    cp: &CompiledProgram<'_>,
    ctx: &CodegenCtx<'_>,
    val_s: &str,
    args: &[Ty],
    tp_map: &HashMap<u32, usize>,
    new_map: &HashMap<u32, String>,
    covariant: bool,
) -> String {
    let new_arg_tys: Vec<String> = args
        .iter()
        .map(|a| rust_ty_with_tp_map(cp, ctx, a, new_map, covariant))
        .collect();
    let mut closures = Vec::with_capacity(args.len() * 2);
    for a in args {
        let old_a = rust_ty_with_tp_map(cp, ctx, a, &HashMap::new(), covariant);
        let new_a = rust_ty_with_tp_map(cp, ctx, a, new_map, covariant);
        let fwd = convert_field_for_dt(cp, ctx, "_x", a, tp_map, new_map, covariant, true);
        let inv = convert_field_for_dt(cp, ctx, "_x", a, tp_map, new_map, !covariant, true);
        let c_binds: Vec<String> = (0..tp_map.len())
            .flat_map(|i| {
                [
                    format!("let _f{i} = _f{i}.clone();"),
                    format!("let _inv{i} = _inv{i}.clone();"),
                ]
            })
            .collect();
        closures.push(format!(
            "{{ {} Rc::new(move |_x: &{old_a}| {fwd}) }}",
            c_binds.join(" ")
        ));
        closures.push(format!(
            "{{ {} Rc::new(move |_x: &{new_a}| {inv}) }}",
            c_binds.join(" ")
        ));
    }
    format!(
        "({val_s})._dafny_convert::<{}>({})",
        new_arg_tys.join(", "),
        closures.join(", ")
    )
}

#[allow(clippy::too_many_arguments)]
fn convert_arrow_field_for_dt(
    cp: &CompiledProgram<'_>,
    ctx: &CodegenCtx<'_>,
    val_s: &str,
    params: &[Ty],
    ret: &Ty,
    tp_map: &HashMap<u32, usize>,
    new_map: &HashMap<u32, String>,
    covariant: bool,
    clone_suffix: &str,
) -> String {
    let cp_ps: Vec<&Ty> = params
        .iter()
        .filter(|p| !matches!(p, Ty::Ghost(_)))
        .collect();
    let new_ptys: Vec<String> = cp_ps
        .iter()
        .map(|p| rust_ty_with_tp_map(cp, ctx, p, new_map, !covariant))
        .collect();
    let new_rty = rust_ty_with_tp_map(cp, ctx, ret, new_map, covariant);
    let mut arg_binds = Vec::with_capacity(cp_ps.len());
    let mut call_args = Vec::with_capacity(cp_ps.len());
    for (i, p) in cp_ps.iter().enumerate() {
        let aname = format!("_da_{i}");
        arg_binds.push(format!("{aname}: {}", new_ptys[i]));
        call_args.push(convert_field_for_dt(
            cp, ctx, &aname, p, tp_map, new_map, !covariant, false,
        ));
    }
    let rconv = convert_field_for_dt(
        cp,
        ctx,
        &format!("(_fn)({})", call_args.join(", ")),
        ret,
        tp_map,
        new_map,
        covariant,
        false,
    );
    let c_binds: Vec<String> = (0..tp_map.len())
        .flat_map(|i| {
            [
                format!("let _f{i} = _f{i}.clone();"),
                format!("let _inv{i} = _inv{i}.clone();"),
            ]
        })
        .collect();
    format!(
        "{{ let _fn = {val_s}{clone_suffix}; if _fn.is_null() {{ DafnyFn::<dyn Fn({}) -> {new_rty}>::null() }} else {{ {} DafnyFn::<dyn Fn({}) -> {new_rty}>::new(Rc::new(move |{}| {rconv})) }} }}",
        new_ptys.join(", "),
        c_binds.join(" "),
        new_ptys.join(", "),
        arg_binds.join(", ")
    )
}

fn ty_mentions_tp(cp: &CompiledProgram<'_>, ty: &Ty, tp_map: &HashMap<u32, usize>) -> bool {
    match cp.unwrap_ty(ty) {
        Ty::TypeParam { id, .. } => tp_map.contains_key(id),
        Ty::Seq(a) | Ty::Set(a) | Ty::ISet(a) | Ty::MultiSet(a) | Ty::Array { elem: a, .. } => {
            ty_mentions_tp(cp, a, tp_map)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_mentions_tp(cp, k, tp_map) || ty_mentions_tp(cp, v, tp_map)
        }
        Ty::Datatype { args, .. } | Ty::Class { args, .. } | Ty::Trait { args, .. } => {
            args.iter().any(|a| ty_mentions_tp(cp, a, tp_map))
        }
        Ty::Tuple(ts) => ts
            .iter()
            .filter(|t| !matches!(t, Ty::Ghost(_)))
            .any(|t| ty_mentions_tp(cp, t, tp_map)),
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(|p| ty_mentions_tp(cp, p, tp_map)) || ty_mentions_tp(cp, ret, tp_map)
        }
        _ => false,
    }
}

fn rust_ty_with_tp_map(
    cp: &CompiledProgram<'_>,
    ctx: &CodegenCtx<'_>,
    ty: &Ty,
    new_map: &HashMap<u32, String>,
    _covariant: bool,
) -> String {
    match cp.unwrap_ty(ty) {
        Ty::TypeParam { id, name } => new_map
            .get(id)
            .cloned()
            .unwrap_or_else(|| sanitize_ident(name, RUST_RESERVED)),
        Ty::Seq(i) => format!("Vec<{}>", rust_ty_with_tp_map(cp, ctx, i, new_map, true)),
        Ty::Set(i) | Ty::ISet(i) => {
            format!(
                "BTreeSet<{}>",
                rust_ty_with_tp_map(cp, ctx, i, new_map, true)
            )
        }
        Ty::MultiSet(i) => format!(
            "DafnyMultiSet<{}>",
            rust_ty_with_tp_map(cp, ctx, i, new_map, true)
        ),
        Ty::Map(k, v) | Ty::IMap(k, v) => format!(
            "BTreeMap<{}, {}>",
            rust_ty_with_tp_map(cp, ctx, k, new_map, true),
            rust_ty_with_tp_map(cp, ctx, v, new_map, true)
        ),
        Ty::Tuple(elems) => {
            let ps: Vec<String> = elems
                .iter()
                .filter(|e| !matches!(e, Ty::Ghost(_)))
                .map(|e| rust_ty_with_tp_map(cp, ctx, e, new_map, true))
                .collect();
            match ps.len() {
                0 => "()".to_owned(),
                1 => format!("({},)", ps[0]),
                _ => format!("({})", ps.join(", ")),
            }
        }
        Ty::Class { id, args, .. } => {
            let base = ctx.ty_name(*id);
            if args.is_empty() {
                format!("DafnyRef<{base}>")
            } else {
                let ps: Vec<String> = args
                    .iter()
                    .map(|a| rust_ty_with_tp_map(cp, ctx, a, new_map, true))
                    .collect();
                format!("DafnyRef<{base}<{}>>", ps.join(", "))
            }
        }
        Ty::Array { dims, elem, .. } => {
            let ety = rust_ty_with_tp_map(cp, ctx, elem, new_map, true);
            if *dims <= 1 {
                format!("DafnyRef<Vec<{ety}>>")
            } else {
                format!("DafnyRef<DafnyMdArray<{ety}>>")
            }
        }
        Ty::Trait { id, args, .. } => {
            let base = ctx.ty_name(*id);
            if args.is_empty() {
                base
            } else {
                let ps: Vec<String> = args
                    .iter()
                    .map(|a| rust_ty_with_tp_map(cp, ctx, a, new_map, true))
                    .collect();
                format!("{base}<{}>", ps.join(", "))
            }
        }
        Ty::Datatype { id, args, .. } => {
            let base = ctx.ty_name(*id);
            if args.is_empty() {
                base
            } else {
                let ps: Vec<String> = args
                    .iter()
                    .map(|a| rust_ty_with_tp_map(cp, ctx, a, new_map, true))
                    .collect();
                format!("{base}<{}>", ps.join(", "))
            }
        }
        Ty::Arrow { params, ret, .. } => {
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !matches!(p, Ty::Ghost(_)))
                .map(|p| rust_ty_with_tp_map(cp, ctx, p, new_map, true))
                .collect();
            let r = rust_ty_with_tp_map(cp, ctx, ret, new_map, true);
            format!("DafnyFn<dyn Fn({}) -> {r}>", ps.join(", "))
        }
        other => rust_ty(cp, ctx, other),
    }
}

pub fn emit_trait_wrapper_and_impl(g: &mut RustGen<'_>, tr: &TraitHir) -> Result<(), String> {
    let name = g.ctx.ty_name(tr.id);
    let prev_tps = g.in_scope_type_params.clone();
    for tp in &tr.type_params {
        g.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }
    let tp_bounds = fmt_type_params_decl(&tr.type_params, ": Clone + 'static");
    let tp_use = fmt_type_params_use(&tr.type_params);
    if tr.type_params.is_empty() {
        g.ctx.line("#[derive(Clone)]");
        g.ctx.line(&format!("struct {name}(DafnyObject);"));
    } else {
        let tup = phantom_tuple(&tr.type_params);
        g.ctx.line(&format!(
            "struct {name}{tp_bounds}(DafnyObject, std::marker::PhantomData<{tup}>);"
        ));
    }
    emit_trait_std_impls(g, tr, &name, &tp_bounds, &tp_use);
    let member_bounds = fmt_type_params_decl(
        &tr.type_params,
        ": Clone + Ord + Default + DafnyPrint + 'static",
    );
    let prev_owner = g.owner_def_id.replace(tr.id);
    g.ctx
        .line(&format!("impl{member_bounds} {name}{tp_use} {{"));
    g.ctx.indent();
    let res = emit_trait_members(g, tr);
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.blank();
    g.in_scope_type_params = prev_tps;
    g.owner_def_id = prev_owner;
    res
}

fn phantom_tuple(tps: &[TypeParamHir]) -> String {
    if tps.len() == 1 {
        format!("({},)", sanitize_ident(&tps[0].name, RUST_RESERVED))
    } else {
        let ps: Vec<String> = tps
            .iter()
            .map(|tp| sanitize_ident(&tp.name, RUST_RESERVED))
            .collect();
        format!("({})", ps.join(", "))
    }
}

fn emit_trait_std_impls(
    g: &mut RustGen<'_>,
    tr: &TraitHir,
    name: &str,
    tp_bounds: &str,
    tp_use: &str,
) {
    if !tr.type_params.is_empty() {
        g.ctx.line(&format!(
            "impl{tp_bounds} Clone for {name}{tp_use} {{ fn clone(&self) -> Self {{ Self(self.0.clone(), std::marker::PhantomData) }} }}"
        ));
    }
    let def_ctor = if tr.type_params.is_empty() {
        "Self(DafnyObject::null())"
    } else {
        "Self(DafnyObject::null(), std::marker::PhantomData)"
    };
    g.ctx.line(&format!(
        "impl{tp_bounds} Default for {name}{tp_use} {{ fn default() -> Self {{ {def_ctor} }} }}"
    ));
    g.ctx.line(&format!(
        "impl{tp_bounds} PartialEq for {name}{tp_use} {{ fn eq(&self, other: &Self) -> bool {{ self.0 == other.0 }} }}"
    ));
    g.ctx
        .line(&format!("impl{tp_bounds} Eq for {name}{tp_use} {{}}"));
    g.ctx.line(&format!(
        "impl{tp_bounds} PartialOrd for {name}{tp_use} {{ fn partial_cmp(&self, other: &Self) -> std::option::Option<Ordering> {{ self.0.partial_cmp(&other.0) }} }}"
    ));
    g.ctx.line(&format!(
        "impl{tp_bounds} Ord for {name}{tp_use} {{ fn cmp(&self, other: &Self) -> Ordering {{ self.0.cmp(&other.0) }} }}"
    ));
    g.ctx.line(&format!(
        "impl{tp_bounds} fmt::Debug for {name}{tp_use} {{ fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {{ self.0.fmt(f) }} }}"
    ));
    g.ctx.line(&format!(
        "impl{tp_bounds} DafnyPrint for {name}{tp_use} {{ fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {{ self.0.fmt_dafny(f) }} }}"
    ));
}

#[derive(Clone)]
enum TraitImplKind<'a> {
    Class(&'a ClassHir),
    Datatype(&'a DatatypeHir),
    Newtype(&'a NewtypeHir),
}

struct TraitImplMatch<'a> {
    kind: TraitImplKind<'a>,
    imp_tp_args: Vec<Ty>,
}

fn find_trait_implementors<'a>(
    cp: &'a CompiledProgram<'a>,
    tr: &'a TraitHir,
) -> Vec<TraitImplMatch<'a>> {
    let mut out = Vec::new();
    for cls in &cp.program.classes {
        if let Some(args) = resolve_impl_for_trait(cp, cls.id, &cls.type_params, tr) {
            out.push(TraitImplMatch {
                kind: TraitImplKind::Class(cls),
                imp_tp_args: args,
            });
        }
    }
    for dt in &cp.program.datatypes {
        if let Some(args) = resolve_impl_for_trait(cp, dt.id, &dt.type_params, tr) {
            out.push(TraitImplMatch {
                kind: TraitImplKind::Datatype(dt),
                imp_tp_args: args,
            });
        }
    }
    for nt in &cp.program.newtypes {
        if let Some(args) = resolve_impl_for_trait(cp, nt.id, &[], tr) {
            out.push(TraitImplMatch {
                kind: TraitImplKind::Newtype(nt),
                imp_tp_args: args,
            });
        }
    }
    out
}

fn resolve_impl_for_trait(
    cp: &CompiledProgram<'_>,
    imp_id: DefId,
    imp_tps: &[TypeParamHir],
    tr: &TraitHir,
) -> Option<Vec<Ty>> {
    let owner_tp_tys: Vec<Ty> = imp_tps
        .iter()
        .map(|tp| Ty::TypeParam {
            id: tp.id,
            name: tp.name.clone(),
        })
        .collect();
    let traits = collect_transitive_traits(cp, imp_id, &owner_tp_tys);
    let (_, tr_args) = traits.into_iter().find(|(t, _)| t.id == tr.id)?;
    let mut tp_to_tr_tp: HashMap<u32, Ty> = HashMap::new();
    for (tr_tp, concrete_arg) in tr.type_params.iter().zip(tr_args.iter()) {
        if let Ty::TypeParam { id: imp_tp_id, .. } = cp.unwrap_ty(concrete_arg) {
            tp_to_tr_tp.insert(
                *imp_tp_id,
                Ty::TypeParam {
                    id: tr_tp.id,
                    name: tr_tp.name.clone(),
                },
            );
        }
    }
    let mut out = Vec::with_capacity(imp_tps.len());
    for tp in imp_tps {
        out.push(tp_to_tr_tp.get(&tp.id)?.clone());
    }
    Some(out)
}

pub fn trait_tp_subst_map(tr: &TraitHir, tr_args: &[Ty]) -> HashMap<u32, Ty> {
    tr.type_params
        .iter()
        .zip(tr_args.iter())
        .map(|(tp, arg)| (tp.id, arg.clone()))
        .collect()
}

pub fn emit_inherited_trait_this_binding(
    g: &mut RustGen<'_>,
    enclosing: Option<DefId>,
    is_static: bool,
) {
    if is_static || g.impl_kind == ImplKind::None {
        return;
    }
    let Some(tr_id) = enclosing else {
        return;
    };
    if g.owner_def_id == Some(tr_id) {
        return;
    }
    let Some(tr) = g.ctx.cp.traits.get(&tr_id).copied() else {
        return;
    };
    let obj_expr = match g.impl_kind {
        ImplKind::Class => "DafnyObject::from_ref(_dafny_this.clone())".to_owned(),
        ImplKind::Datatype => {
            let tags = g.owner_def_id.map_or_else(
                || "&[]".to_owned(),
                |oid| format_tags_slice_lit(&type_tags_for_def(g.ctx.cp, oid)),
            );
            format!("DafnyObject::from_val(self.clone(), {tags})")
        }
        ImplKind::Newtype => {
            let tags = g.owner_def_id.map_or_else(
                || "&[]".to_owned(),
                |oid| format_tags_slice_lit(&type_tags_for_def(g.ctx.cp, oid)),
            );
            format!("DafnyObject::from_val(_this.clone(), {tags})")
        }
        ImplKind::None => return,
    };
    let resolved_tr_args: Vec<Ty> = tr
        .type_params
        .iter()
        .map(|tp| {
            let raw = Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            };
            subst_ty_params(&raw, &g.ctx.tp_subst)
        })
        .collect();
    let wrapped = trait_wrap_ctor(g.ctx.cp, &g.ctx, tr.id, &resolved_tr_args, &obj_expr);
    g.ctx.line(&format!("let _trait_this = {wrapped};"));
    g.this_override = Some("_trait_this.clone()".to_owned());
}

fn emit_trait_members(g: &mut RustGen<'_>, tr: &TraitHir) -> Result<(), String> {
    let imps = find_trait_implementors(g.ctx.cp, tr);
    let super_traits = collect_transitive_traits(g.ctx.cp, tr.id, &[]);
    let mut seen_fields: HashSet<String> = HashSet::new();
    emit_trait_fields_for_owner(g, tr, tr, &[], &imps, &mut seen_fields);
    for (st, st_args) in &super_traits {
        let subst = trait_tp_subst_map(st, st_args);
        let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst);
        emit_trait_fields_for_owner(g, tr, st, st_args, &imps, &mut seen_fields);
        g.ctx.tp_subst = prev_subst;
    }
    let mut seen_fns: HashSet<String> = HashSet::new();
    emit_trait_fns_for_owner(g, tr, tr, true, &imps, &mut seen_fns)?;
    for (st, st_args) in &super_traits {
        let subst = trait_tp_subst_map(st, st_args);
        let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst);
        let res = emit_trait_fns_for_owner(g, tr, st, false, &imps, &mut seen_fns);
        g.ctx.tp_subst = prev_subst;
        res?;
    }
    let mut seen_ms: HashSet<String> = HashSet::new();
    emit_trait_methods_for_owner(g, tr, tr, true, &imps, &mut seen_ms)?;
    for (st, st_args) in &super_traits {
        let subst = trait_tp_subst_map(st, st_args);
        let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst);
        let res = emit_trait_methods_for_owner(g, tr, st, false, &imps, &mut seen_ms);
        g.ctx.tp_subst = prev_subst;
        res?;
    }
    Ok(())
}

fn emit_trait_fields_for_owner(
    g: &mut RustGen<'_>,
    tr: &TraitHir,
    owner: &TraitHir,
    _owner_args: &[Ty],
    imps: &[TraitImplMatch<'_>],
    seen_fields: &mut HashSet<String>,
) {
    for fld in &owner.fields {
        if seen_fields.insert(fld.name.clone()) {
            emit_trait_field_accessors(g, tr, &fld.name, &fld.ty, true, imps);
        }
    }
    for c in g
        .ctx
        .cp
        .program
        .consts
        .iter()
        .filter(|c| !c.is_ghost && !c.is_static && c.enclosing_type == Some(owner.id))
    {
        if seen_fields.insert(c.name.clone()) {
            emit_trait_field_accessors(g, tr, &c.name, &c.ty, false, imps);
        }
    }
}

fn emit_trait_fns_for_owner(
    g: &mut RustGen<'_>,
    tr: &TraitHir,
    owner: &TraitHir,
    emit_static: bool,
    imps: &[TraitImplMatch<'_>],
    seen_fns: &mut HashSet<String>,
) -> Result<(), String> {
    for fid in &owner.functions {
        let Some(f) = g.ctx.cp.functions.get(fid).copied() else {
            continue;
        };
        if (f.is_ghost && f.by_method.is_none()) || g.abstract_dead.contains(&f.id) {
            continue;
        }
        if f.is_static {
            if emit_static && f.enclosing_datatype == Some(tr.id) && g.ctx.is_fn_emitted(f) {
                emit_function_ex(g, f, ImplKind::None, None)?;
            }
        } else if seen_fns.insert(f.name.clone()) {
            emit_trait_instance_fn(g, tr, f, imps)?;
        }
    }
    Ok(())
}

fn emit_trait_methods_for_owner(
    g: &mut RustGen<'_>,
    tr: &TraitHir,
    owner: &TraitHir,
    emit_static: bool,
    imps: &[TraitImplMatch<'_>],
    seen_ms: &mut HashSet<String>,
) -> Result<(), String> {
    for mid in &owner.methods {
        let Some(m) = g.ctx.cp.methods.get(mid).copied() else {
            continue;
        };
        if m.is_ghost || g.abstract_dead.contains(&m.id) {
            continue;
        }
        if m.is_static {
            if emit_static && m.enclosing_datatype == Some(tr.id) && g.ctx.is_method_emitted(m) {
                emit_method_ex(g, m, ImplKind::None, None)?;
            }
        } else if seen_ms.insert(m.name.clone()) {
            emit_trait_instance_method(g, tr, m, imps)?;
        }
    }
    Ok(())
}

fn format_imp_concrete_ty(
    g: &RustGen<'_>,
    id: DefId,
    tp_args: &[Ty],
    as_ref_inner: bool,
) -> String {
    let base = g.ctx.ty_name(id);
    if tp_args.is_empty() {
        base
    } else {
        let ps: Vec<String> = tp_args
            .iter()
            .map(|a| rust_ty(g.ctx.cp, &g.ctx, a))
            .collect();
        if as_ref_inner {
            format!("{base}<{}>", ps.join(", "))
        } else {
            format!("{base}::<{}>", ps.join(", "))
        }
    }
}

pub fn cls_has_computed_const(cp: &CompiledProgram<'_>, cls_id: DefId, field_name: &str) -> bool {
    if cp.program.consts.iter().any(|c| {
        !c.is_ghost
            && !c.is_static
            && c.enclosing_type == Some(cls_id)
            && c.name == field_name
            && c.init.is_some()
    }) {
        return true;
    }
    collect_transitive_traits(cp, cls_id, &[])
        .into_iter()
        .any(|(tr, _)| {
            cp.program.consts.iter().any(|c| {
                !c.is_ghost
                    && !c.is_static
                    && c.enclosing_type == Some(tr.id)
                    && c.name == field_name
                    && c.init.is_some()
            })
        })
}

fn emit_trait_field_accessors(
    g: &mut RustGen<'_>,
    _tr: &TraitHir,
    raw_name: &str,
    fty: &Ty,
    is_mutable: bool,
    imps: &[TraitImplMatch<'_>],
) {
    let fname = sanitize_ident(raw_name, RUST_RESERVED);
    let rty = rust_ty(g.ctx.cp, &g.ctx, fty);
    g.ctx.line(&format!("fn _get_{fname}(&self) -> {rty} {{"));
    g.ctx.indent();
    for m in imps {
        if let TraitImplKind::Class(cls) = m.kind {
            let imp_ty = format_imp_concrete_ty(g, cls.id, &m.imp_tp_args, true);
            let val_expr = if !is_mutable && cls_has_computed_const(g.ctx.cp, cls.id, raw_name) {
                let cls_name = g.ctx.ty_name(cls.id);
                format!("{cls_name}::_get_{fname}(_imp.clone())")
            } else {
                format!("_imp.borrow().{fname}.clone()")
            };
            g.ctx.line(&format!(
                "if let std::option::Option::Some(_imp) = self.0.downcast_ref_opt::<{imp_ty}>() {{ return dafny_coerce_any::<_, {rty}>({val_expr}); }}"
            ));
        }
    }
    g.ctx
        .line("unreachable!(\"invalid trait field read target\")");
    g.ctx.dedent();
    g.ctx.line("}");
    if is_mutable {
        g.ctx
            .line(&format!("fn _set_{fname}(&self, _val: {rty}) {{"));
        g.ctx.indent();
        for m in imps {
            if let TraitImplKind::Class(cls) = m.kind {
                let imp_ty = format_imp_concrete_ty(g, cls.id, &m.imp_tp_args, true);
                g.ctx.line(&format!(
                    "if let std::option::Option::Some(_imp) = self.0.downcast_ref_opt::<{imp_ty}>() {{ _imp.borrow_mut().{fname} = dafny_coerce_any::<{rty}, _>(_val); return; }}"
                ));
            }
        }
        g.ctx
            .line("unreachable!(\"invalid trait field write target\")");
        g.ctx.dedent();
        g.ctx.line("}");
    }
}

fn find_imp_function<'a>(
    cp: &'a CompiledProgram<'a>,
    fn_ids: &[DefId],
    target_name: &str,
) -> Option<&'a FunctionHir> {
    fn_ids
        .iter()
        .filter_map(|id| cp.functions.get(id).copied())
        .find(|f| !f.is_static && f.name == target_name)
}

fn find_imp_method<'a>(
    cp: &'a CompiledProgram<'a>,
    m_ids: &[DefId],
    target_name: &str,
) -> Option<&'a MethodHir> {
    m_ids
        .iter()
        .filter_map(|id| cp.methods.get(id).copied())
        .find(|m| !m.is_static && m.name == target_name)
}

fn emit_trait_instance_fn(
    g: &mut RustGen<'_>,
    _tr: &TraitHir,
    f: &FunctionHir,
    imps: &[TraitImplMatch<'_>],
) -> Result<(), String> {
    let prev_tps = g.in_scope_type_params.clone();
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let prev_this = g.this_override.take();
    let prev_impl = g.impl_kind;
    g.impl_kind = ImplKind::Datatype;
    g.this_override = Some("self.clone()".to_owned());
    for tp in &f.type_params {
        g.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }
    let fn_name = g.ctx.fn_name(f.id);
    let mut sig_tys: Vec<&Ty> = f
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| &p.ty)
        .collect();
    sig_tys.push(&f.return_ty);
    let (prev_proxies, tp_decl) = setup_proxy_type_params(&mut g.ctx, &f.type_params, &sig_tys);
    let mut sig_params = vec!["&self".to_owned()];
    let mut arg_forwards = Vec::new();
    for tp in &f.type_params {
        if tp.is_auto_init {
            let td = format!("_td_{}", tp.id);
            let tp_ty = sanitize_ident(&tp.name, RUST_RESERVED);
            g.type_param_defaults.insert(tp.id, format!("{td}.clone()"));
            sig_params.push(format!("{td}: {tp_ty}"));
            arg_forwards.push((td, tp_ty));
        }
    }
    for p in &f.params {
        if !p.is_ghost {
            let pname = sanitize_ident(&p.name, RUST_RESERVED);
            let pty = rust_ty(g.ctx.cp, &g.ctx, &p.ty);
            sig_params.push(format!("{pname}: {pty}"));
            arg_forwards.push((format!("{pname}.clone()"), pty));
        }
    }
    let ret_ty = rust_ty(g.ctx.cp, &g.ctx, &f.return_ty);
    let fn_targs_pass = if f.type_params.is_empty() {
        String::new()
    } else {
        format!("::{}", fmt_type_params_use(&f.type_params))
    };
    g.ctx.line(&format!(
        "fn {fn_name}{tp_decl}({}) -> {ret_ty} {{",
        sig_params.join(", ")
    ));
    g.ctx.indent();
    for m in imps {
        emit_trait_fn_arm(g, f, m, &fn_targs_pass, &arg_forwards, &ret_ty);
    }
    let fallback_res = (|| -> Result<(), String> {
        if f.body.is_some() || f.by_method.is_some() {
            g.ctx.locals.clear();
            for p in &f.params {
                if !p.is_ghost {
                    g.ctx
                        .locals
                        .insert(p.id, sanitize_ident(&p.name, RUST_RESERVED));
                }
            }
            if let Some(stmts) = &f.by_method {
                let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
                for rv in &rets {
                    let rname = g.ctx.local_name(rv);
                    let def = rust_default(g, &rv.ty)?;
                    g.ctx.line(&format!("let mut {rname}: {ret_ty} = {def};"));
                }
                crate::rust_gen::emit_method_stmt_seq(g, stmts, &rets, false)?;
                if let Some(rv) = f.return_var.as_ref() {
                    let rname = g.ctx.local_name(rv);
                    g.ctx.line(&rname);
                } else {
                    let def = rust_default(g, &f.return_ty)?;
                    g.ctx.line(&def);
                }
            } else if let Some(body) = &f.body {
                let bs = rust_expr(g, body)?;
                g.ctx.line(&bs);
            }
        } else {
            g.ctx.line("unreachable!(\"unimplemented trait function\")");
        }
        Ok(())
    })();
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.blank();
    g.in_scope_type_params = prev_tps;
    g.type_param_defaults = prev_td;
    g.this_override = prev_this;
    g.impl_kind = prev_impl;
    g.ctx.proxy_type_params = prev_proxies;
    fallback_res
}

fn emit_trait_fn_arm(
    g: &mut RustGen<'_>,
    tr_fn: &FunctionHir,
    m: &TraitImplMatch<'_>,
    fn_targs_pass: &str,
    arg_forwards: &[(String, String)],
    ret_ty: &str,
) {
    let args_coerced: Vec<String> = arg_forwards
        .iter()
        .map(|(a, src_ty)| format!("dafny_coerce_any::<{src_ty}, _>({a})"))
        .collect();
    match m.kind {
        TraitImplKind::Class(cls) => {
            let target = find_imp_function(g.ctx.cp, &cls.functions, &tr_fn.name).unwrap_or(tr_fn);
            let cname_turbo = format_imp_concrete_ty(g, cls.id, &m.imp_tp_args, false);
            let imp_ty = format_imp_concrete_ty(g, cls.id, &m.imp_tp_args, true);
            let mname = g.ctx.fn_name(target.id);
            let mut full = vec!["_imp.clone()".to_owned()];
            full.extend(args_coerced);
            g.ctx.line(&format!(
                "if let std::option::Option::Some(_imp) = self.0.downcast_ref_opt::<{imp_ty}>() {{ return dafny_coerce_any::<_, {ret_ty}>({cname_turbo}::{mname}{fn_targs_pass}({})); }}",
                full.join(", ")
            ));
        }
        TraitImplKind::Datatype(dt) => {
            let target = find_imp_function(g.ctx.cp, &dt.functions, &tr_fn.name).unwrap_or(tr_fn);
            let imp_ty = format_imp_concrete_ty(g, dt.id, &m.imp_tp_args, true);
            let mname = g.ctx.fn_name(target.id);
            g.ctx.line(&format!(
                "if let std::option::Option::Some(_imp) = self.0.downcast_val_opt::<{imp_ty}>() {{ return dafny_coerce_any::<_, {ret_ty}>(_imp.{mname}{fn_targs_pass}({})); }}",
                args_coerced.join(", ")
            ));
        }
        TraitImplKind::Newtype(nt) => {
            let target = find_imp_function(g.ctx.cp, &nt.functions, &tr_fn.name).unwrap_or(tr_fn);
            let base_ty = rust_ty(g.ctx.cp, &g.ctx, &nt.base);
            let nt_name = g.ctx.ty_name(nt.id);
            let mname = g.ctx.fn_name(target.id);
            let mut full = vec!["_imp".to_owned()];
            full.extend(args_coerced);
            g.ctx.line(&format!(
                "if let std::option::Option::Some(_imp) = self.0.downcast_val_opt::<{base_ty}>() {{ return dafny_coerce_any::<_, {ret_ty}>({nt_name}::{mname}{fn_targs_pass}({})); }}",
                full.join(", ")
            ));
        }
    }
}

fn emit_trait_instance_method(
    g: &mut RustGen<'_>,
    _tr: &TraitHir,
    m: &MethodHir,
    imps: &[TraitImplMatch<'_>],
) -> Result<(), String> {
    let prev_tps = g.in_scope_type_params.clone();
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let prev_this = g.this_override.take();
    let prev_impl = g.impl_kind;
    g.impl_kind = ImplKind::Datatype;
    g.this_override = Some("self.clone()".to_owned());
    for tp in &m.type_params {
        g.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }
    let mname = g.ctx.method_name(m.id);
    let sig_tys: Vec<&Ty> = m
        .params
        .iter()
        .chain(m.returns.iter())
        .filter(|p| !p.is_ghost)
        .map(|p| &p.ty)
        .collect();
    let (prev_proxies, tp_decl) = setup_proxy_type_params(&mut g.ctx, &m.type_params, &sig_tys);
    let mut sig_params = vec!["&self".to_owned()];
    let mut arg_forwards = Vec::new();
    for tp in &m.type_params {
        if tp.is_auto_init {
            let td = format!("_td_{}", tp.id);
            let tp_ty = sanitize_ident(&tp.name, RUST_RESERVED);
            g.type_param_defaults.insert(tp.id, format!("{td}.clone()"));
            sig_params.push(format!("{td}: {tp_ty}"));
            arg_forwards.push((td, tp_ty));
        }
    }
    for p in &m.params {
        if !p.is_ghost {
            let pname = sanitize_ident(&p.name, RUST_RESERVED);
            let pty = rust_ty(g.ctx.cp, &g.ctx, &p.ty);
            sig_params.push(format!("{pname}: {pty}"));
            arg_forwards.push((format!("{pname}.clone()"), pty));
        }
    }
    let non_ghost_rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let ret_tys: Vec<String> = non_ghost_rets
        .iter()
        .map(|r| rust_ty(g.ctx.cp, &g.ctx, &r.ty))
        .collect();
    let ret_sig = match ret_tys.len() {
        0 => String::new(),
        1 => format!(" -> {}", ret_tys[0]),
        _ => format!(" -> ({})", ret_tys.join(", ")),
    };
    let m_targs_pass = if m.type_params.is_empty() {
        String::new()
    } else {
        format!("::{}", fmt_type_params_use(&m.type_params))
    };
    g.ctx.line(&format!(
        "fn {mname}{tp_decl}({}){ret_sig} {{",
        sig_params.join(", ")
    ));
    g.ctx.indent();
    for imp_match in imps {
        emit_trait_method_arm(g, m, imp_match, &m_targs_pass, &arg_forwards, &ret_tys);
    }
    let fallback_res = emit_trait_method_fallback(g, m, &non_ghost_rets);
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.blank();
    g.in_scope_type_params = prev_tps;
    g.type_param_defaults = prev_td;
    g.this_override = prev_this;
    g.impl_kind = prev_impl;
    g.ctx.proxy_type_params = prev_proxies;
    fallback_res
}

fn emit_trait_method_fallback(
    g: &mut RustGen<'_>,
    m: &MethodHir,
    non_ghost_rets: &[&VarDeclHir],
) -> Result<(), String> {
    if let Some(stmts) = &m.body {
        g.ctx.locals.clear();
        for p in &m.params {
            if !p.is_ghost {
                g.ctx
                    .locals
                    .insert(p.id, sanitize_ident(&p.name, RUST_RESERVED));
            }
        }
        let mut owned_rets = Vec::with_capacity(non_ghost_rets.len());
        for rv in non_ghost_rets {
            owned_rets.push((*rv).clone());
            let rname = g.ctx.local_name(rv);
            let rty = rust_ty(g.ctx.cp, &g.ctx, &rv.ty);
            let def = rust_default(g, &rv.ty)?;
            g.ctx.line(&format!("let mut {rname}: {rty} = {def};"));
        }
        crate::rust_gen::emit_method_stmt_seq(g, stmts, &owned_rets, false)?;
        match owned_rets.len() {
            0 => {}
            1 => {
                let rname = g.ctx.local_name(&owned_rets[0]);
                g.ctx.line(&rname);
            }
            _ => {
                let rs: Vec<String> = owned_rets.iter().map(|r| g.ctx.local_name(r)).collect();
                g.ctx.line(&format!("({})", rs.join(", ")));
            }
        }
    } else {
        g.ctx.line("unreachable!(\"unimplemented trait method\")");
    }
    Ok(())
}

fn format_ret_coerce(ret_tys: &[String], call_expr: &str) -> String {
    match ret_tys.len() {
        0 => format!("{call_expr}; return;"),
        1 => format!("return dafny_coerce_any::<_, {}>({call_expr});", ret_tys[0]),
        _ => {
            let parts: Vec<String> = ret_tys
                .iter()
                .enumerate()
                .map(|(i, ty)| format!("dafny_coerce_any::<_, {ty}>(_res.{i})"))
                .collect();
            format!("let _res = {call_expr}; return ({});", parts.join(", "))
        }
    }
}

fn emit_trait_method_arm(
    g: &mut RustGen<'_>,
    tr_m: &MethodHir,
    m: &TraitImplMatch<'_>,
    m_targs_pass: &str,
    arg_forwards: &[(String, String)],
    ret_tys: &[String],
) {
    let args_coerced: Vec<String> = arg_forwards
        .iter()
        .map(|(a, src_ty)| format!("dafny_coerce_any::<{src_ty}, _>({a})"))
        .collect();
    match m.kind {
        TraitImplKind::Class(cls) => {
            let target = find_imp_method(g.ctx.cp, &cls.methods, &tr_m.name).unwrap_or(tr_m);
            let cname_turbo = format_imp_concrete_ty(g, cls.id, &m.imp_tp_args, false);
            let imp_ty = format_imp_concrete_ty(g, cls.id, &m.imp_tp_args, true);
            let mname = g.ctx.method_name(target.id);
            let mut full = vec!["_imp.clone()".to_owned()];
            full.extend(args_coerced);
            let call = format!("{cname_turbo}::{mname}{m_targs_pass}({})", full.join(", "));
            let ret_stmt = format_ret_coerce(ret_tys, &call);
            g.ctx.line(&format!(
                "if let std::option::Option::Some(_imp) = self.0.downcast_ref_opt::<{imp_ty}>() {{ {ret_stmt} }}"
            ));
        }
        TraitImplKind::Datatype(dt) => {
            let target = find_imp_method(g.ctx.cp, &dt.methods, &tr_m.name).unwrap_or(tr_m);
            let imp_ty = format_imp_concrete_ty(g, dt.id, &m.imp_tp_args, true);
            let mname = g.ctx.method_name(target.id);
            let call = format!("_imp.{mname}{m_targs_pass}({})", args_coerced.join(", "));
            let ret_stmt = format_ret_coerce(ret_tys, &call);
            g.ctx.line(&format!(
                "if let std::option::Option::Some(_imp) = self.0.downcast_val_opt::<{imp_ty}>() {{ {ret_stmt} }}"
            ));
        }
        TraitImplKind::Newtype(nt) => {
            let target = find_imp_method(g.ctx.cp, &nt.methods, &tr_m.name).unwrap_or(tr_m);
            let base_ty = rust_ty(g.ctx.cp, &g.ctx, &nt.base);
            let nt_name = g.ctx.ty_name(nt.id);
            let mname = g.ctx.method_name(target.id);
            let mut full = vec!["_imp".to_owned()];
            full.extend(args_coerced);
            let call = format!("{nt_name}::{mname}{m_targs_pass}({})", full.join(", "));
            let ret_stmt = format_ret_coerce(ret_tys, &call);
            g.ctx.line(&format!(
                "if let std::option::Option::Some(_imp) = self.0.downcast_val_opt::<{base_ty}>() {{ {ret_stmt} }}"
            ));
        }
    }
}

pub fn rust_is_type_expr(
    g: &mut RustGen<'_>,
    val_s: &str,
    src_ty: &Ty,
    target: &Ty,
) -> Result<String, String> {
    let cp = g.ctx.cp;
    let src_sub;
    let tgt_sub;
    let (src_ty, target) = if g.ctx.tp_subst.is_empty() {
        (src_ty, target)
    } else {
        src_sub = subst_ty_params(src_ty, &g.ctx.tp_subst);
        tgt_sub = subst_ty_params(target, &g.ctx.tp_subst);
        (&src_sub, &tgt_sub)
    };
    let base_check = rust_is_type_base_check(g, src_ty, target)?;
    let tmp_id = LocalId(0x3FFF_FFFE);
    let constraints = binder_type_constraints(cp, tmp_id, "_v", target);
    if constraints.is_empty() {
        return Ok(format!("{{ let _v = {val_s}; {base_check} }}"));
    }
    let converted = rust_cast_str(g, "_v.clone()", src_ty, target)?;
    let prev_local = g.ctx.locals.insert(tmp_id, "_cv".to_owned());
    let mut cond_parts = vec![base_check];
    let mut c_exprs = Vec::with_capacity(constraints.len());
    for c in &constraints {
        c_exprs.push(rust_expr(g, c)?);
    }
    if let Some(prev) = prev_local {
        g.ctx.locals.insert(tmp_id, prev);
    } else {
        g.ctx.locals.remove(&tmp_id);
    }
    cond_parts.push(format!(
        "{{ let _cv = {converted}; {} }}",
        c_exprs.join(" && ")
    ));
    Ok(format!(
        "{{ let _v = {val_s}; {} }}",
        cond_parts.join(" && ")
    ))
}

fn rust_is_type_numeric_check(unicode_char: bool, src_u: &Ty, tgt_u: &Ty) -> Option<String> {
    let char_cond = |var: &str| {
        if unicode_char {
            format!("((0 <= {var} && {var} <= 0xD7FF) || (0xE000 <= {var} && {var} <= 0x10FFFF))")
        } else {
            format!("(0 <= {var} && {var} <= 0xFFFF)")
        }
    };
    let bv_cond = |var: &str, w: u32| {
        if w == 0 {
            format!("({var} == 0)")
        } else if w < 127 {
            format!("(0 <= {var} && {var} < (1_i128 << {w}))")
        } else {
            format!("(0 <= {var})")
        }
    };
    match (src_u, tgt_u) {
        (Ty::Real, Ty::Int) => Some("(_v).is_integer()".to_owned()),
        (Ty::Real, Ty::Nat | Ty::Ordinal) => {
            Some("((_v).is_integer() && (_v) >= DafnyReal::default())".to_owned())
        }
        (Ty::Real, Ty::Char) => {
            let cc = char_cond("_c");
            Some(format!(
                "((_v).is_integer() && {{ let _c = (_v).floor_i128(); {cc} }})"
            ))
        }
        (Ty::Real, Ty::BitVec(w)) => {
            let bc = bv_cond("_i", *w);
            Some(format!(
                "((_v).is_integer() && {{ let _i = (_v).floor_i128(); {bc} }})"
            ))
        }
        (Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal, Ty::Char) => Some(char_cond("_v")),
        (Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal, Ty::BitVec(w)) => Some(bv_cond("_v", *w)),
        (Ty::Char, Ty::BitVec(w)) => {
            let bc = bv_cond("_i", *w);
            Some(format!("{{ let _i = _v as u32 as i128; {bc} }}"))
        }
        (_, Ty::Nat | Ty::Ordinal) => Some("(_v >= 0)".to_owned()),
        _ => None,
    }
}

fn rust_is_type_base_check(
    g: &mut RustGen<'_>,
    src_ty: &Ty,
    tgt_raw: &Ty,
) -> Result<String, String> {
    let cp = g.ctx.cp;
    let src_u = cp.unwrap_ty(src_ty);
    let tgt_u = cp.unwrap_ty(tgt_raw);
    if let Some(num) = rust_is_type_numeric_check(g.unicode_char, src_u, tgt_u) {
        return Ok(num);
    }
    let base_check = match (src_u, tgt_u) {
        (_, Ty::Object { nullable }) => {
            let obj_s = rust_coerce(g, "_v.clone()", src_ty, &Ty::Object { nullable: true })?;
            if *nullable {
                "true".to_owned()
            } else {
                format!("!({obj_s}).is_null()")
            }
        }
        (_, Ty::Class { nullable, .. }) => {
            let obj_s = rust_coerce(g, "_v.clone()", src_ty, &Ty::Object { nullable: true })?;
            let inner = rust_inner_ref_ty(cp, &g.ctx, tgt_u);
            if *nullable {
                format!(
                    "{{ let _o = {obj_s}; _o.is_null() || _o.downcast_ref_opt::<{inner}>().is_some() }}"
                )
            } else {
                format!("({obj_s}).downcast_ref_opt::<{inner}>().is_some()")
            }
        }
        (
            _,
            Ty::Array {
                dims,
                elem,
                nullable,
            },
        ) => {
            let obj_s = rust_coerce(g, "_v.clone()", src_ty, &Ty::Object { nullable: true })?;
            let ety = rust_ty(cp, &g.ctx, elem);
            let inner = if *dims <= 1 {
                format!("Vec<{ety}>")
            } else {
                format!("DafnyMdArray<{ety}>")
            };
            let check = if *dims <= 1 {
                format!("_o.downcast_ref_opt::<{inner}>().is_some()")
            } else {
                format!(
                    "_o.downcast_ref_opt::<{inner}>().is_some_and(|_a| _a.borrow().dims.len() == {dims})"
                )
            };
            if *nullable {
                format!("{{ let _o = {obj_s}; _o.is_null() || {check} }}")
            } else {
                format!("{{ let _o = {obj_s}; {check} }}")
            }
        }
        (_, Ty::Trait { id, nullable, .. }) => {
            let obj_s = rust_coerce(g, "_v.clone()", src_ty, &Ty::Object { nullable: true })?;
            let tag = format!("tr:{}", id.0);
            if *nullable {
                format!("{{ let _o = {obj_s}; _o.is_null() || _o.has_type(\"{tag}\") }}")
            } else {
                format!("({obj_s}).has_type(\"{tag}\")")
            }
        }
        (_, Ty::Datatype { .. }) => {
            let obj_s = rust_coerce(g, "_v.clone()", src_ty, &Ty::Object { nullable: true })?;
            let dt_ty = rust_ty(cp, &g.ctx, tgt_u);
            format!("({obj_s}).downcast_val_opt::<{dt_ty}>().is_some()")
        }
        _ => "true".to_owned(),
    };
    Ok(base_check)
}

pub fn format_enclosing_turbofish(
    g: &RustGen<'_>,
    oid: DefId,
    receiver: Option<&TypedExpr>,
    pat_pairs: &[(&Ty, &Ty)],
) -> String {
    let otps = owner_type_params(g.ctx.cp, oid);
    if otps.is_empty() {
        return String::new();
    }
    let enc_args = infer_enclosing_type_args(g.ctx.cp, oid, receiver, pat_pairs);
    let ps: Vec<String> = enc_args
        .iter()
        .map(|a| rust_ty(g.ctx.cp, &g.ctx, a))
        .collect();
    if ps.is_empty() || ps.len() != otps.len() {
        String::new()
    } else {
        format!("::<{}>", ps.join(", "))
    }
}

pub fn emit_rust_iterator_class(
    g: &mut RustGen<'_>,
    cls: &ClassHir,
    name: &str,
    tp_unbounded: &str,
    tp_use: &str,
) -> Result<(), String> {
    let prev_tps = g.in_scope_type_params.clone();
    for tp in &cls.type_params {
        g.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }
    let mut fields: Vec<(String, Ty)> = cls
        .fields
        .iter()
        .filter(|f| !f.is_ghost)
        .map(|f| (sanitize_ident(&f.name, RUST_RESERVED), f.ty.clone()))
        .collect();
    let mut seen_fields: HashSet<String> = fields.iter().map(|(n, _)| n.clone()).collect();
    let mut hoisted: Vec<(LocalId, String, Ty)> = Vec::new();
    if let Some(body) = &cls.iterator_body {
        collect_iter_locals(g.ctx.cp, body, &mut hoisted);
    }
    let mut hoist_map: HashMap<LocalId, String> = HashMap::new();
    for (id, raw_name, ty) in &hoisted {
        let mut fname = format!(
            "_iter_l_{}_{}",
            sanitize_ident(raw_name, RUST_RESERVED),
            id.0
        );
        while !seen_fields.insert(fname.clone()) {
            fname.push('_');
        }
        hoist_map.insert(*id, fname.clone());
        fields.push((fname, ty.clone()));
    }
    g.ctx.line("#[derive(Clone, Debug)]");
    g.ctx.line(&format!("struct {name}{tp_unbounded} {{"));
    g.ctx.indent();
    for (fname, fty) in &fields {
        let rty = rust_ty(g.ctx.cp, &g.ctx, fty);
        g.ctx.line(&format!("{fname}: {rty},"));
    }
    g.ctx.line("_pc: usize,");
    if !cls.type_params.is_empty() {
        let tup = phantom_tuple(&cls.type_params);
        g.ctx
            .line(&format!("_phantom: std::marker::PhantomData<{tup}>,"));
    }
    g.ctx.dedent();
    g.ctx.line("}");

    let def_bounds =
        fmt_type_params_decl(&cls.type_params, ": Clone + Default + DafnyPrint + 'static");
    g.ctx
        .line(&format!("impl{def_bounds} Default for {name}{tp_use} {{"));
    g.ctx.indent();
    g.ctx.line("fn default() -> Self {");
    g.ctx.indent();
    g.ctx.line("Self {");
    g.ctx.indent();
    for (fname, fty) in &fields {
        let fdef = rust_default(g, fty)?;
        g.ctx.line(&format!("{fname}: {fdef},"));
    }
    g.ctx.line("_pc: 0,");
    if !cls.type_params.is_empty() {
        g.ctx.line("_phantom: std::marker::PhantomData,");
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");

    let tags_lit = format_tags_slice_lit(&type_tags_for_def(g.ctx.cp, cls.id));
    let display_esc = crate::dast::escape_string_lit(&cls.name, true);
    g.ctx.line(&format!(
        "impl{tp_unbounded} DafnyClassName for {name}{tp_use} {{ fn dafny_class_name() -> &'static str {{ \"{display_esc}\" }} fn dafny_type_tags() -> &'static [&'static str] {{ {tags_lit} }} }}"
    ));

    let impl_bounds = fmt_type_params_decl(
        &cls.type_params,
        ": Clone + Ord + Default + DafnyPrint + 'static",
    );
    g.ctx.line(&format!("impl{impl_bounds} {name}{tp_use} {{"));
    g.ctx.indent();
    emit_iterator_ctor_and_move_next(g, cls, &hoist_map)?;
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.blank();
    g.in_scope_type_params = prev_tps;
    Ok(())
}

fn collect_iter_locals(
    cp: &CompiledProgram<'_>,
    stmts: &[TypedStmt],
    out: &mut Vec<(LocalId, String, Ty)>,
) {
    for s in stmts {
        if is_ghost_stmt_in(cp, s) {
            continue;
        }
        match &s.kind {
            TypedStmtKind::VarDecl { vars, .. } => {
                for v in vars {
                    if !v.is_ghost && !out.iter().any(|(id, _, _)| *id == v.id) {
                        out.push((v.id, v.name.clone(), v.ty.clone()));
                    }
                }
            }
            TypedStmtKind::Block(inner) => collect_iter_locals(cp, inner, out),
            TypedStmtKind::Label { stmt: inner, .. } => {
                collect_iter_locals(cp, std::slice::from_ref(inner), out);
            }
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_iter_locals(cp, then_branch, out);
                if let Some(eb) = else_branch {
                    collect_iter_locals(cp, std::slice::from_ref(eb.as_ref()), out);
                }
            }
            TypedStmtKind::While { body: Some(b), .. } => collect_iter_locals(cp, b, out),
            TypedStmtKind::For { var, body, .. } => {
                if !var.is_ghost && !out.iter().any(|(id, _, _)| *id == var.id) {
                    out.push((var.id, var.name.clone(), var.ty.clone()));
                }
                if let Some(b) = body {
                    collect_iter_locals(cp, b, out);
                }
            }
            TypedStmtKind::Match { cases, .. } => {
                for c in cases {
                    collect_iter_locals(cp, &c.body, out);
                }
            }
            _ => {}
        }
    }
}

fn emit_iterator_ctor_and_move_next(
    g: &mut RustGen<'_>,
    cls: &ClassHir,
    hoist_map: &HashMap<LocalId, String>,
) -> Result<(), String> {
    let mut ctor_m: Option<&MethodHir> = None;
    let mut move_m: Option<&MethodHir> = None;
    for mid in &cls.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied() {
            if m.name == "MoveNext" {
                move_m = Some(m);
            } else if m.name == "_ctor" || ctor_m.is_none() {
                ctor_m = Some(m);
            }
        }
    }
    if let Some(ctor) = ctor_m {
        let mname = g.ctx.method_name(ctor.id);
        let mut params = vec!["_dafny_this: DafnyRef<Self>".to_owned()];
        for tp in &ctor.type_params {
            if tp.is_auto_init {
                params.push(format!(
                    "_td_{}: {}",
                    tp.id,
                    sanitize_ident(&tp.name, RUST_RESERVED)
                ));
            }
        }
        let mut assigns = Vec::new();
        for p in &ctor.params {
            if !p.is_ghost {
                let pname = sanitize_ident(&p.name, RUST_RESERVED);
                let pty = rust_ty(g.ctx.cp, &g.ctx, &p.ty);
                params.push(format!("{pname}: {pty}"));
                assigns.push(format!("_dafny_this.borrow_mut().{pname} = {pname};"));
            }
        }
        g.ctx.line(&format!("fn {mname}({}) {{", params.join(", ")));
        g.ctx.indent();
        for line in assigns {
            g.ctx.line(&line);
        }
        g.ctx.line("_dafny_this.borrow_mut()._pc = 0;");
        g.ctx.dedent();
        g.ctx.line("}");
    }

    let mn_name = move_m.map_or_else(|| "MoveNext".to_owned(), |m| g.ctx.method_name(m.id));
    let mut cfg = IterCfg::new();
    let start_bb = cfg.new_block();
    if let Some(body) = &cls.iterator_body {
        let end_bb = cfg.lower_stmts(g.ctx.cp, body, start_bb, None, None);
        cfg.finish_block(end_bb, IterTerm::DoneReturn);
    } else {
        cfg.finish_block(start_bb, IterTerm::DoneReturn);
    }

    let prev_impl = g.impl_kind;
    let prev_this = g.this_override.take();
    let prev_hoisted = std::mem::replace(&mut g.hoisted_locals, hoist_map.clone());
    g.impl_kind = ImplKind::Class;
    g.this_override = Some("_dafny_this.clone()".to_owned());

    g.ctx.line(&format!(
        "fn {mn_name}(_dafny_this: DafnyRef<Self>) -> bool {{"
    ));
    g.ctx.indent();
    g.ctx.line("loop {");
    g.ctx.indent();
    g.ctx.line("let _pc_cur = _dafny_this.borrow()._pc;");
    g.ctx.line("match _pc_cur {");
    g.ctx.indent();
    let res = emit_iter_cfg_blocks(g, cls, &cfg);
    g.ctx.line("_ => return false,");
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");

    g.impl_kind = prev_impl;
    g.this_override = prev_this;
    g.hoisted_locals = prev_hoisted;
    res
}

enum IterOp<'a> {
    Stmt(&'a TypedStmt),
    InitFor(&'a VarDeclHir, &'a TypedExpr),
    StepFor(&'a VarDeclHir, bool),
    YieldAssign(&'a [TypedExpr]),
}

enum IterTerm<'a> {
    Goto(usize),
    Branch {
        cond: Option<&'a TypedExpr>,
        t_bb: usize,
        f_bb: usize,
    },
    ForCond {
        var: &'a VarDeclHir,
        hi: &'a TypedExpr,
        up: bool,
        body_bb: usize,
        exit_bb: usize,
    },
    YieldReturn(usize),
    DoneReturn,
}

struct IterBlock<'a> {
    ops: Vec<IterOp<'a>>,
    term: IterTerm<'a>,
}

struct IterCfg<'a> {
    blocks: Vec<IterBlock<'a>>,
}

impl<'a> IterCfg<'a> {
    fn new() -> Self {
        Self { blocks: Vec::new() }
    }

    fn new_block(&mut self) -> usize {
        let id = self.blocks.len();
        self.blocks.push(IterBlock {
            ops: Vec::new(),
            term: IterTerm::DoneReturn,
        });
        id
    }

    fn finish_block(&mut self, bb: usize, term: IterTerm<'a>) {
        self.blocks[bb].term = term;
    }

    fn lower_stmts(
        &mut self,
        cp: &CompiledProgram<'_>,
        stmts: &'a [TypedStmt],
        mut cur: usize,
        break_bb: Option<usize>,
        cont_bb: Option<usize>,
    ) -> usize {
        for s in stmts {
            if is_ghost_stmt_in(cp, s) {
                continue;
            }
            cur = self.lower_stmt(cp, s, cur, break_bb, cont_bb);
        }
        cur
    }

    fn lower_stmt(
        &mut self,
        cp: &CompiledProgram<'_>,
        stmt: &'a TypedStmt,
        cur: usize,
        break_bb: Option<usize>,
        cont_bb: Option<usize>,
    ) -> usize {
        let in_cfg_loop = break_bb.is_some() || cont_bb.is_some();
        if !stmt_needs_cfg(stmt, in_cfg_loop) {
            self.blocks[cur].ops.push(IterOp::Stmt(stmt));
            return cur;
        }
        if let TypedStmtKind::Break { .. } = &stmt.kind
            && let Some(bbb) = break_bb
        {
            self.finish_block(cur, IterTerm::Goto(bbb));
            return self.new_block();
        }
        if let TypedStmtKind::Continue { .. } = &stmt.kind
            && let Some(cbb) = cont_bb
        {
            self.finish_block(cur, IterTerm::Goto(cbb));
            return self.new_block();
        }
        match &stmt.kind {
            TypedStmtKind::Block(inner) => self.lower_stmts(cp, inner, cur, break_bb, cont_bb),
            TypedStmtKind::Label { stmt: inner, .. } => {
                self.lower_stmt(cp, inner, cur, break_bb, cont_bb)
            }
            TypedStmtKind::Yield(vals) => {
                self.blocks[cur].ops.push(IterOp::YieldAssign(vals));
                let next_bb = self.new_block();
                self.finish_block(cur, IterTerm::YieldReturn(next_bb));
                next_bb
            }
            TypedStmtKind::Return { .. } => {
                self.finish_block(cur, IterTerm::DoneReturn);
                self.new_block()
            }
            TypedStmtKind::If { .. } | TypedStmtKind::While { .. } | TypedStmtKind::For { .. } => {
                self.lower_yielding_control(cp, stmt, cur, break_bb, cont_bb)
            }
            _ => {
                self.blocks[cur].ops.push(IterOp::Stmt(stmt));
                cur
            }
        }
    }

    fn lower_yielding_control(
        &mut self,
        cp: &CompiledProgram<'_>,
        stmt: &'a TypedStmt,
        cur: usize,
        break_bb: Option<usize>,
        cont_bb: Option<usize>,
    ) -> usize {
        match &stmt.kind {
            TypedStmtKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let t_start = self.new_block();
                let f_start = self.new_block();
                let join = self.new_block();
                self.finish_block(
                    cur,
                    IterTerm::Branch {
                        cond: cond.as_ref(),
                        t_bb: t_start,
                        f_bb: f_start,
                    },
                );
                let t_end = self.lower_stmts(cp, then_branch, t_start, break_bb, cont_bb);
                self.finish_block(t_end, IterTerm::Goto(join));
                let f_end = else_branch.as_deref().map_or(f_start, |eb| {
                    self.lower_stmts(cp, std::slice::from_ref(eb), f_start, break_bb, cont_bb)
                });
                self.finish_block(f_end, IterTerm::Goto(join));
                join
            }
            TypedStmtKind::While { cond, body, .. } => {
                let head = self.new_block();
                let body_start = self.new_block();
                let exit = self.new_block();
                self.finish_block(cur, IterTerm::Goto(head));
                self.finish_block(
                    head,
                    IterTerm::Branch {
                        cond: cond.as_ref(),
                        t_bb: body_start,
                        f_bb: exit,
                    },
                );
                let body_end = body.as_deref().map_or(body_start, |b| {
                    self.lower_stmts(cp, b, body_start, Some(exit), Some(head))
                });
                self.finish_block(body_end, IterTerm::Goto(head));
                exit
            }
            TypedStmtKind::For {
                var,
                dir,
                start,
                end: Some(hi),
                body,
                ..
            } => {
                let up = matches!(dir, bayleaf_syntax::ForDir::To);
                self.blocks[cur].ops.push(IterOp::InitFor(var, start));
                let loop_cond_bb = self.new_block();
                let body_bb = self.new_block();
                let step_bb = self.new_block();
                let exit_bb = self.new_block();
                self.finish_block(cur, IterTerm::Goto(loop_cond_bb));
                self.finish_block(
                    loop_cond_bb,
                    IterTerm::ForCond {
                        var,
                        hi,
                        up,
                        body_bb,
                        exit_bb,
                    },
                );
                let body_end = body.as_deref().map_or(body_bb, |b| {
                    self.lower_stmts(cp, b, body_bb, Some(exit_bb), Some(step_bb))
                });
                self.finish_block(body_end, IterTerm::Goto(step_bb));
                self.blocks[step_bb].ops.push(IterOp::StepFor(var, up));
                self.finish_block(step_bb, IterTerm::Goto(loop_cond_bb));
                exit_bb
            }
            _ => {
                self.blocks[cur].ops.push(IterOp::Stmt(stmt));
                cur
            }
        }
    }
}

fn stmt_needs_cfg(stmt: &TypedStmt, in_cfg_loop: bool) -> bool {
    match &stmt.kind {
        TypedStmtKind::Yield(_) | TypedStmtKind::Return { .. } => true,
        TypedStmtKind::Break { .. } | TypedStmtKind::Continue { .. } => in_cfg_loop,
        TypedStmtKind::Block(ss) => ss.iter().any(|s| stmt_needs_cfg(s, in_cfg_loop)),
        TypedStmtKind::Label { stmt: inner, .. } => stmt_needs_cfg(inner, in_cfg_loop),
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            then_branch.iter().any(|s| stmt_needs_cfg(s, in_cfg_loop))
                || else_branch
                    .as_deref()
                    .is_some_and(|e| stmt_needs_cfg(e, in_cfg_loop))
        }
        TypedStmtKind::While { body, .. } | TypedStmtKind::For { body, .. } => body
            .as_deref()
            .is_some_and(|b| b.iter().any(|s| stmt_needs_cfg(s, false))),
        TypedStmtKind::Match { cases, .. } => cases
            .iter()
            .any(|c| c.body.iter().any(|s| stmt_needs_cfg(s, in_cfg_loop))),
        _ => false,
    }
}

fn emit_iter_cfg_blocks(
    g: &mut RustGen<'_>,
    cls: &ClassHir,
    cfg: &IterCfg<'_>,
) -> Result<(), String> {
    let done_pc = cfg.blocks.len();
    for (idx, bb) in cfg.blocks.iter().enumerate() {
        g.ctx.line(&format!("{idx} => {{"));
        g.ctx.indent();
        for op in &bb.ops {
            match op {
                IterOp::Stmt(s) => emit_method_stmt(g, s, &[])?,
                IterOp::InitFor(var, start) => {
                    if let Some(fname) = g.hoisted_locals.get(&var.id).cloned() {
                        let s_expr = rust_expr(g, start)?;
                        g.ctx.line(&format!(
                            "let _iter_init = {s_expr}; _dafny_this.borrow_mut().{fname} = _iter_init;"
                        ));
                    }
                }
                IterOp::StepFor(var, up) => {
                    if let Some(fname) = g.hoisted_locals.get(&var.id).cloned() {
                        let delta = if *up { "+ 1" } else { "- 1" };
                        g.ctx.line(&format!(
                            "let _iter_step = (_dafny_this.borrow().{fname}) {delta}; _dafny_this.borrow_mut().{fname} = _iter_step;"
                        ));
                    }
                }
                IterOp::YieldAssign(vals) => {
                    if !vals.is_empty() {
                        let mut compiled = Vec::with_capacity(vals.len());
                        for v in *vals {
                            compiled.push(rust_expr(g, v)?);
                        }
                        let mut temps = Vec::with_capacity(compiled.len());
                        for (yi, vs) in compiled.iter().enumerate() {
                            let yt = format!("_yv_{yi}");
                            g.ctx.line(&format!("let {yt} = {vs};"));
                            temps.push(yt);
                        }
                        for (yname, yt) in cls.iterator_yields.iter().zip(temps.iter()) {
                            let yfield = sanitize_ident(yname, RUST_RESERVED);
                            g.ctx
                                .line(&format!("_dafny_this.borrow_mut().{yfield} = {yt};"));
                        }
                    }
                }
            }
        }
        match &bb.term {
            IterTerm::Goto(next_bb) => {
                g.ctx
                    .line(&format!("_dafny_this.borrow_mut()._pc = {next_bb};"));
            }
            IterTerm::Branch { cond, t_bb, f_bb } => {
                let cs = match cond {
                    Some(c) => rust_expr(g, c)?,
                    None => "true".to_owned(),
                };
                g.ctx.line(&format!(
                    "let _iter_cond = {cs}; _dafny_this.borrow_mut()._pc = if _iter_cond {{ {t_bb} }} else {{ {f_bb} }};"
                ));
            }
            IterTerm::ForCond {
                var,
                hi,
                up,
                body_bb,
                exit_bb,
            } => {
                let fname = g
                    .hoisted_locals
                    .get(&var.id)
                    .cloned()
                    .unwrap_or_else(|| sanitize_ident(&var.name, RUST_RESERVED));
                let hs = rust_expr(g, hi)?;
                let op = if *up { "<" } else { ">" };
                g.ctx.line(&format!(
                    "let _iter_hi = {hs}; let _iter_cur = _dafny_this.borrow().{fname}; _dafny_this.borrow_mut()._pc = if _iter_cur {op} _iter_hi {{ {body_bb} }} else {{ {exit_bb} }};"
                ));
            }
            IterTerm::YieldReturn(next_bb) => {
                g.ctx
                    .line(&format!("_dafny_this.borrow_mut()._pc = {next_bb};"));
                g.ctx.line("return true;");
            }
            IterTerm::DoneReturn => {
                g.ctx
                    .line(&format!("_dafny_this.borrow_mut()._pc = {done_pc};"));
                g.ctx.line("return false;");
            }
        }
        g.ctx.dedent();
        g.ctx.line("}");
    }
    Ok(())
}

pub fn rust_var_init_coerced(
    g: &mut RustGen<'_>,
    r: &TypedAssignRhs,
    target_ty: &Ty,
) -> Result<String, String> {
    match r {
        TypedAssignRhs::Expr(e) => {
            let rs = rust_expr(g, e)?;
            rust_coerce(g, &rs, &e.ty, target_ty)
        }
        TypedAssignRhs::Havoc(_) => rust_default(g, target_ty),
    }
}

pub fn rust_assign_rhs_coerced(
    g: &mut RustGen<'_>,
    l: &TypedAssignLhs,
    r: &TypedAssignRhs,
) -> Result<String, String> {
    match r {
        TypedAssignRhs::Expr(e) => {
            let rs = rust_expr(g, e)?;
            rust_coerce(g, &rs, &e.ty, l.ty())
        }
        TypedAssignRhs::Havoc(_) => rust_default(g, l.ty()),
    }
}

pub fn build_tp_subst_map(
    cp: &CompiledProgram<'_>,
    owner_id: Option<DefId>,
    receiver: Option<&TypedExpr>,
    own_tps: &[TypeParamHir],
    own_targs: &[Ty],
    pat_pairs: &[(&Ty, &Ty)],
) -> HashMap<u32, Ty> {
    let mut map = HashMap::new();
    if let Some(oid) = owner_id {
        let otps = owner_type_params(cp, oid);
        if !otps.is_empty() {
            let enc_args = infer_enclosing_type_args(cp, oid, receiver, pat_pairs);
            for (tp, arg) in otps.iter().zip(enc_args.iter()) {
                if !matches!(arg, Ty::Proxy(_) | Ty::Error) {
                    map.insert(tp.id, arg.clone());
                }
            }
        }
    }
    for (tp, arg) in own_tps.iter().zip(own_targs.iter()) {
        if !matches!(arg, Ty::Proxy(_) | Ty::Error) {
            map.insert(tp.id, arg.clone());
        }
    }
    map
}

pub fn coerce_subst(
    g: &mut RustGen<'_>,
    expr_s: &str,
    from_ty: &Ty,
    param_ty: &Ty,
    map: &HashMap<u32, Ty>,
) -> Result<String, String> {
    let target = subst_ty_params(param_ty, map);
    rust_coerce(g, expr_s, from_ty, &target)
}

pub fn coerce_collection_elem(
    g: &mut RustGen<'_>,
    expr_s: &str,
    from_ty: &Ty,
    coll_ty: &Ty,
) -> Result<String, String> {
    let (Ty::Seq(elem_ty) | Ty::Set(elem_ty) | Ty::ISet(elem_ty) | Ty::MultiSet(elem_ty)) =
        g.ctx.cp.unwrap_ty(coll_ty)
    else {
        return Ok(expr_s.to_owned());
    };
    rust_coerce(g, expr_s, from_ty, elem_ty)
}

pub fn coerce_binary_operands(
    g: &mut RustGen<'_>,
    op: bayleaf_syntax::BinOp,
    ls: &str,
    lty: &Ty,
    rs: &str,
    rty: &Ty,
) -> Result<(String, Ty, String, Ty), String> {
    use bayleaf_syntax::BinOp;
    let cp = g.ctx.cp;
    match op {
        BinOp::In | BinOp::NotIn => {
            let elem = match cp.unwrap_ty(rty) {
                Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) => (**t).clone(),
                Ty::Map(k, _) | Ty::IMap(k, _) => (**k).clone(),
                _ => return Ok((ls.to_owned(), lty.clone(), rs.to_owned(), rty.clone())),
            };
            if rust_ty(cp, &g.ctx, lty) == rust_ty(cp, &g.ctx, &elem) {
                return Ok((ls.to_owned(), lty.clone(), rs.to_owned(), rty.clone()));
            }
            if is_assignable_ty(cp, lty, &elem) {
                let ls2 = rust_coerce(g, ls, lty, &elem)?;
                return Ok((ls2, elem, rs.to_owned(), rty.clone()));
            }
            let joined = common_supertype(cp, lty, &elem);
            let target_col = match cp.unwrap_ty(rty) {
                Ty::Seq(_) => Ty::Seq(Box::new(joined.clone())),
                Ty::Set(_) => Ty::Set(Box::new(joined.clone())),
                Ty::ISet(_) => Ty::ISet(Box::new(joined.clone())),
                Ty::MultiSet(_) => Ty::MultiSet(Box::new(joined.clone())),
                Ty::Map(_, v) => Ty::Map(Box::new(joined.clone()), v.clone()),
                Ty::IMap(_, v) => Ty::IMap(Box::new(joined.clone()), v.clone()),
                _ => rty.clone(),
            };
            let ls2 = rust_coerce(g, ls, lty, &joined)?;
            let rs2 = rust_coerce(g, rs, rty, &target_col)?;
            Ok((ls2, joined, rs2, target_col))
        }
        BinOp::Sub
            if matches!(cp.unwrap_ty(lty), Ty::Map(_, _) | Ty::IMap(_, _))
                && matches!(cp.unwrap_ty(rty), Ty::Set(_) | Ty::ISet(_)) =>
        {
            let target_keys = match cp.unwrap_ty(lty) {
                Ty::Map(k, _) | Ty::IMap(k, _) => Ty::Set(k.clone()),
                _ => rty.clone(),
            };
            let rs2 = rust_coerce(g, rs, rty, &target_keys)?;
            Ok((ls.to_owned(), lty.clone(), rs2, target_keys))
        }
        BinOp::Eq
        | BinOp::Neq
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge
        | BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Disjoint => {
            if rust_ty(cp, &g.ctx, lty) == rust_ty(cp, &g.ctx, rty) {
                return Ok((ls.to_owned(), lty.clone(), rs.to_owned(), rty.clone()));
            }
            let joined = common_supertype(cp, lty, rty);
            let ls2 = rust_coerce(g, ls, lty, &joined)?;
            let rs2 = rust_coerce(g, rs, rty, &joined)?;
            Ok((ls2, joined.clone(), rs2, joined))
        }
        _ => Ok((ls.to_owned(), lty.clone(), rs.to_owned(), rty.clone())),
    }
}

pub fn domain_collection_elem_ty(cp: &CompiledProgram<'_>, coll_ty: &Ty) -> Option<Ty> {
    match cp.unwrap_ty(coll_ty) {
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) => Some((**t).clone()),
        Ty::Map(k, _) | Ty::IMap(k, _) => Some((**k).clone()),
        _ => None,
    }
}

pub fn domain_needs_guard_or_coerce(
    cp: &CompiledProgram<'_>,
    ctx: &CodegenCtx<'_>,
    elem_ty: &Ty,
    bty: &Ty,
) -> bool {
    rust_ty(cp, ctx, elem_ty) != rust_ty(cp, ctx, bty)
        || matches!(
            cp.unwrap_ty(bty),
            Ty::Class { .. }
                | Ty::Trait { .. }
                | Ty::Object { nullable: false }
                | Ty::Array {
                    nullable: false,
                    ..
                }
        )
}
