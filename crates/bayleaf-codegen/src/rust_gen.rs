use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MapMemberKind, MethodHir, TypedAssignLhs,
    TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
    VarDeclHir,
};
use bayleaf_resolve::types::{DefId, Ty};
use bayleaf_syntax::{BinOp, ForDir, UnOp};

use crate::CodegenOptions;
use crate::common::{
    CodegenCtx, LoopFrame, NamingConfig, RUST_RESERVED, exec_call_args, exec_ctor_args,
    exec_let_bindings, exec_method_outs, exec_pattern_ctor_args, exec_return_values,
    exec_var_decl_inits, is_ghost_stmt_in,
};
use crate::dast::CompiledProgram;
use crate::dast::{escape_char_lit, escape_string_lit, sanitize_ident};

const RUST_CFG: NamingConfig = NamingConfig {
    reserved: RUST_RESERVED,
    main_name: "dafny_Main",
    indent_unit: "    ",
    fn_prefix: "dafny_fn_",
    method_prefix: "dafny_method_",
    const_prefix: "dafny_const_",
    top_level_static_members: false,
    top_level_datatype_members: false,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ImplKind {
    None,
    Class,
    Datatype,
}

struct RustGen<'a> {
    ctx: CodegenCtx<'a>,
    impl_kind: ImplKind,
}

const RUST_PRELUDE: &str = r#"#![allow(unused, non_snake_case, non_camel_case_types, dead_code, unreachable_code, clippy::all)]
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::ops::{Add, Div, Mul, Rem, Sub};
use std::rc::Rc;

trait DafnyPrint {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result;
    fn dafny_is_char() -> bool where Self: Sized { false }
}

impl DafnyPrint for bool {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{self}") }
}
impl DafnyPrint for i128 {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{self}") }
}
impl DafnyPrint for u128 {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{self}") }
}
impl DafnyPrint for usize {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{self}") }
}
impl DafnyPrint for char {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{self}") }
    fn dafny_is_char() -> bool { true }
}
impl<T: DafnyPrint> DafnyPrint for Box<T> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { (**self).fmt_dafny(f) }
}
impl<T: DafnyPrint> DafnyPrint for Vec<T> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if T::dafny_is_char() {
            for item in self { item.fmt_dafny(f)?; }
            Ok(())
        } else {
            write!(f, "[")?;
            for (i, item) in self.iter().enumerate() {
                if i > 0 { write!(f, ", ")?; }
                item.fmt_dafny(f)?;
            }
            write!(f, "]")
        }
    }
}
impl<T: DafnyPrint> DafnyPrint for BTreeSet<T> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{")?;
        for (i, item) in self.iter().enumerate() {
            if i > 0 { write!(f, ", ")?; }
            item.fmt_dafny(f)?;
        }
        write!(f, "}}")
    }
}
impl<K: DafnyPrint, V: DafnyPrint> DafnyPrint for BTreeMap<K, V> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "map[")?;
        for (i, (k, v)) in self.iter().enumerate() {
            if i > 0 { write!(f, ", ")?; }
            k.fmt_dafny(f)?;
            write!(f, " := ")?;
            v.fmt_dafny(f)?;
        }
        write!(f, "]")
    }
}
impl DafnyPrint for () {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "()") }
}
impl<A: DafnyPrint> DafnyPrint for (A,) {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(")?; self.0.fmt_dafny(f)?; write!(f, ")")
    }
}
macro_rules! impl_dafny_print_tuple {
    ($($name:ident : $idx:tt),+) => {
        impl<$($name: DafnyPrint),+> DafnyPrint for ($($name,)+) {
            fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "(")?;
                let mut first = true;
                $(
                    if !first { write!(f, ", ")?; }
                    first = false;
                    self.$idx.fmt_dafny(f)?;
                )+
                let _ = first;
                write!(f, ")")
            }
        }
    };
}
impl_dafny_print_tuple!(A: 0, B: 1);
impl_dafny_print_tuple!(A: 0, B: 1, C: 2);
impl_dafny_print_tuple!(A: 0, B: 1, C: 2, D: 3);
impl_dafny_print_tuple!(A: 0, B: 1, C: 2, D: 3, E: 4);
impl_dafny_print_tuple!(A: 0, B: 1, C: 2, D: 3, E: 4, F: 5);
impl_dafny_print_tuple!(A: 0, B: 1, C: 2, D: 3, E: 4, F: 5, G: 6);
impl_dafny_print_tuple!(A: 0, B: 1, C: 2, D: 3, E: 4, F: 5, G: 6, H: 7);

struct DafnyFmt<'a, T: DafnyPrint>(&'a T);
impl<'a, T: DafnyPrint> fmt::Display for DafnyFmt<'a, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { self.0.fmt_dafny(f) }
}

#[derive(Clone, Copy, Debug, Default)]
struct DafnyReal(f64);
impl DafnyReal {
    fn norm(self) -> f64 { if self.0 == 0.0 { 0.0 } else { self.0 } }
}
impl PartialEq for DafnyReal {
    fn eq(&self, other: &Self) -> bool { self.norm().total_cmp(&other.norm()) == Ordering::Equal }
}
impl Eq for DafnyReal {}
impl PartialOrd for DafnyReal {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) }
}
impl Ord for DafnyReal {
    fn cmp(&self, other: &Self) -> Ordering { self.norm().total_cmp(&other.norm()) }
}
impl Add for DafnyReal { type Output = Self; fn add(self, r: Self) -> Self { Self(self.0 + r.0) } }
impl Sub for DafnyReal { type Output = Self; fn sub(self, r: Self) -> Self { Self(self.0 - r.0) } }
impl Mul for DafnyReal { type Output = Self; fn mul(self, r: Self) -> Self { Self(self.0 * r.0) } }
impl Div for DafnyReal { type Output = Self; fn div(self, r: Self) -> Self { Self(self.0 / r.0) } }
impl Rem for DafnyReal { type Output = Self; fn rem(self, r: Self) -> Self { Self(self.0 % r.0) } }
impl DafnyPrint for DafnyReal {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}", self.0) }
}

#[derive(Clone, Debug)]
struct DafnyRef<T>(Option<Rc<RefCell<T>>>);
impl<T> Default for DafnyRef<T> {
    fn default() -> Self { Self(None) }
}
impl<T> DafnyRef<T> {
    fn null() -> Self { Self(None) }
    fn new(v: T) -> Self { Self(Some(Rc::new(RefCell::new(v)))) }
    fn is_null(&self) -> bool { self.0.is_none() }
    fn ptr_addr(&self) -> usize {
        self.0.as_ref().map_or(0, |r| Rc::as_ptr(r) as usize)
    }
    fn borrow(&self) -> std::cell::Ref<'_, T> {
        self.0.as_ref().expect("null reference dereference").borrow()
    }
    fn borrow_mut(&self) -> std::cell::RefMut<'_, T> {
        self.0.as_ref().expect("null reference dereference").borrow_mut()
    }
}
impl<T> PartialEq for DafnyRef<T> {
    fn eq(&self, other: &Self) -> bool { self.ptr_addr() == other.ptr_addr() }
}
impl<T> Eq for DafnyRef<T> {}
impl<T> PartialOrd for DafnyRef<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) }
}
impl<T> Ord for DafnyRef<T> {
    fn cmp(&self, other: &Self) -> Ordering { self.ptr_addr().cmp(&other.ptr_addr()) }
}
impl<T> DafnyPrint for DafnyRef<T> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_null() { write!(f, "null") } else { write!(f, "<object>") }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct DafnyMultiSet<T: Ord + Clone>(BTreeMap<T, i128>);
impl<T: Ord + Clone> DafnyMultiSet<T> {
    fn new() -> Self { Self(BTreeMap::new()) }
    fn from_vec(v: Vec<T>) -> Self {
        let mut m = BTreeMap::new();
        for x in v { *m.entry(x).or_insert(0) += 1; }
        Self(m)
    }
    fn from_set(s: BTreeSet<T>) -> Self {
        let mut m = BTreeMap::new();
        for x in s { m.insert(x, 1); }
        Self(m)
    }
    fn len(&self) -> i128 { self.0.values().sum() }
    fn contains(&self, k: &T) -> bool { self.0.get(k).copied().unwrap_or(0) > 0 }
    fn count(&self, k: &T) -> i128 { self.0.get(k).copied().unwrap_or(0) }
    fn update(mut self, k: T, cnt: i128) -> Self {
        if cnt <= 0 { self.0.remove(&k); } else { self.0.insert(k, cnt); }
        self
    }
    fn union(&self, other: &Self) -> Self {
        let mut m = self.0.clone();
        for (k, v) in &other.0 { *m.entry(k.clone()).or_insert(0) += v; }
        Self(m)
    }
    fn inter(&self, other: &Self) -> Self {
        let mut m = BTreeMap::new();
        for (k, &v) in &self.0 {
            let mn = v.min(other.count(k));
            if mn > 0 { m.insert(k.clone(), mn); }
        }
        Self(m)
    }
    fn diff(&self, other: &Self) -> Self {
        let mut m = BTreeMap::new();
        for (k, &v) in &self.0 {
            let rem = v - other.count(k);
            if rem > 0 { m.insert(k.clone(), rem); }
        }
        Self(m)
    }
    fn is_disjoint(&self, other: &Self) -> bool {
        self.0.keys().all(|k| other.count(k) == 0)
    }
    fn is_submultiset(&self, other: &Self) -> bool {
        self.0.iter().all(|(k, &v)| v <= other.count(k))
    }
    fn is_proper_submultiset(&self, other: &Self) -> bool {
        self.len() < other.len() && self.is_submultiset(other)
    }
}
impl<T: Ord + Clone + DafnyPrint> DafnyPrint for DafnyMultiSet<T> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "multiset{{")?;
        let mut first = true;
        for (k, &cnt) in &self.0 {
            for _ in 0..cnt {
                if !first { write!(f, ", ")?; }
                first = false;
                k.fmt_dafny(f)?;
            }
        }
        write!(f, "}}")
    }
}

fn dafny_div(a: i128, b: i128) -> i128 { a.div_euclid(b) }
fn dafny_mod(a: i128, b: i128) -> i128 { a.rem_euclid(b) }

fn dafny_seq_concat<T: Clone>(mut a: Vec<T>, b: Vec<T>) -> Vec<T> {
    a.extend(b);
    a
}
fn dafny_seq_slice<T: Clone>(v: &[T], start: i128, end: i128) -> Vec<T> {
    let s = usize::try_from(start.max(0)).unwrap_or(0).min(v.len());
    let e = usize::try_from(end.max(0)).unwrap_or(v.len()).min(v.len());
    if e < s { Vec::new() } else { v[s..e].to_vec() }
}
fn dafny_seq_update<T: Clone>(mut v: Vec<T>, idx: i128, val: T) -> Vec<T> {
    let i = usize::try_from(idx).expect("seq index out of bounds");
    v[i] = val;
    v
}
fn dafny_set_union<T: Ord + Clone>(mut a: BTreeSet<T>, b: BTreeSet<T>) -> BTreeSet<T> {
    for x in b { a.insert(x); }
    a
}
fn dafny_set_inter<T: Ord + Clone>(a: &BTreeSet<T>, b: &BTreeSet<T>) -> BTreeSet<T> {
    a.intersection(b).cloned().collect()
}
fn dafny_set_diff<T: Ord + Clone>(a: &BTreeSet<T>, b: &BTreeSet<T>) -> BTreeSet<T> {
    a.difference(b).cloned().collect()
}
fn dafny_map_union<K: Ord + Clone, V: Clone>(mut a: BTreeMap<K, V>, b: BTreeMap<K, V>) -> BTreeMap<K, V> {
    for (k, v) in b { a.insert(k, v); }
    a
}
fn dafny_map_diff<K: Ord + Clone, V: Clone>(a: BTreeMap<K, V>, keys: BTreeSet<K>) -> BTreeMap<K, V> {
    a.into_iter().filter(|(k, _)| !keys.contains(k)).collect()
}
fn dafny_map_update<K: Ord + Clone, V: Clone>(mut m: BTreeMap<K, V>, k: K, v: V) -> BTreeMap<K, V> {
    m.insert(k, v);
    m
}
"#;

/// Emit a complete self-contained Rust source file for a resolved Dafny program.
///
/// # Errors
/// Returns an error if an unsupported target construct or missing entry point is encountered.
pub fn emit_rust(cp: &CompiledProgram<'_>, opts: &CodegenOptions) -> Result<String, String> {
    let mut g = RustGen {
        ctx: CodegenCtx::new(cp, RUST_CFG),
        impl_kind: ImplKind::None,
    };
    g.ctx.writer.push_str(RUST_PRELUDE);
    g.ctx.blank();

    for dt in &cp.program.datatypes {
        if !dt.is_codatatype {
            emit_datatype(&mut g, dt)?;
        }
    }
    for cls in &cp.program.classes {
        emit_class(&mut g, cls)?;
    }
    for c in &cp.program.consts {
        if g.ctx.is_const_emitted(c) {
            emit_const(&mut g, c)?;
        }
    }
    for f in &cp.program.functions {
        if f.enclosing_datatype.is_none() && g.ctx.is_fn_emitted(f) {
            emit_function(&mut g, f, ImplKind::None)?;
        }
    }
    for m in &cp.program.methods {
        if m.enclosing_datatype.is_none() && g.ctx.is_method_emitted(m) {
            emit_method(&mut g, m, ImplKind::None)?;
        }
    }

    emit_rust_entry(&mut g, opts);
    Ok(g.ctx.writer.finish())
}

fn emit_rust_entry(g: &mut RustGen<'_>, opts: &CodegenOptions) {
    if opts.test_mode {
        g.ctx.line("fn main() {");
        g.ctx.indent();
        g.ctx.line("let mut passed = 0_usize;");
        g.ctx.line("let mut failed = 0_usize;");
        for tm in g.ctx.cp.test_methods.clone() {
            let fn_ident = g.ctx.method_name(tm.id);
            let label = escape_string_lit(&tm.full_name, true);
            g.ctx.line(&format!(
                "match std::panic::catch_unwind(|| {fn_ident}()) {{"
            ));
            g.ctx.indent();
            g.ctx.line(&format!(
                "std::result::Result::Ok(_) => {{ println!(\"PASS {{}}\", \"{label}\"); passed += 1; }}"
            ));
            g.ctx.line(&format!(
                "std::result::Result::Err(_) => {{ println!(\"FAIL {{}}\", \"{label}\"); failed += 1; }}"
            ));
            g.ctx.dedent();
            g.ctx.line("}");
        }
        g.ctx
            .line("println!(\"Test summary: {passed} passed, {failed} failed\");");
        g.ctx.line("if failed > 0 { std::process::exit(1); }");
        g.ctx.dedent();
        g.ctx.line("}");
        return;
    }

    g.ctx.line("fn main() {");
    g.ctx.indent();
    if let Some(main_m) = g.ctx.cp.main_method {
        let m_ident = g.ctx.method_name(main_m.id);
        g.ctx.line(&format!("{m_ident}();"));
    }
    g.ctx.dedent();
    g.ctx.line("}");
}

fn ty_reaches_datatype(
    cp: &CompiledProgram<'_>,
    ty: &Ty,
    target: DefId,
    visited: &mut HashSet<DefId>,
) -> bool {
    match cp.unwrap_ty(ty) {
        Ty::Datatype { id, .. } => {
            if *id == target {
                return true;
            }
            if !visited.insert(*id) {
                return false;
            }
            let Some(dt) = cp.datatypes.get(id) else {
                return false;
            };
            dt.ctors.iter().any(|c| {
                c.params
                    .iter()
                    .any(|p| !p.is_ghost && ty_reaches_datatype(cp, &p.ty, target, visited))
            })
        }
        Ty::Tuple(elems) => elems
            .iter()
            .any(|e| ty_reaches_datatype(cp, e, target, visited)),
        _ => false,
    }
}

fn is_boxed_field(cp: &CompiledProgram<'_>, dt_id: DefId, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    ty_reaches_datatype(cp, ty, dt_id, &mut visited)
}

fn emit_datatype(g: &mut RustGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let name = g.ctx.ty_name(dt.id);
    let tp_decl = fmt_type_params_decl(&dt.type_params, "");
    let tp_use = fmt_type_params_use(&dt.type_params);
    g.ctx
        .line("#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]");
    g.ctx.line(&format!("enum {name}{tp_decl} {{"));
    g.ctx.indent();
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
        let non_ghost: Vec<_> = ctor.params.iter().filter(|p| !p.is_ghost).collect();
        if non_ghost.is_empty() {
            g.ctx.line(&format!("{cname},"));
        } else {
            let fields: Vec<String> = non_ghost
                .iter()
                .map(|p| {
                    let fty = rust_ty(g.ctx.cp, &g.ctx, &p.ty);
                    let wrapped = if is_boxed_field(g.ctx.cp, dt.id, &p.ty) {
                        format!("Box<{fty}>")
                    } else {
                        fty
                    };
                    format!("{}: {wrapped}", sanitize_ident(&p.name, RUST_RESERVED))
                })
                .collect();
            g.ctx.line(&format!("{cname} {{ {} }},", fields.join(", ")));
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");

    emit_datatype_default(g, dt, &name, &tp_use);
    emit_datatype_print(g, dt, &name, &tp_use);
    emit_datatype_members(g, dt, &name, &tp_use)?;
    g.ctx.blank();
    Ok(())
}

fn emit_datatype_default(g: &mut RustGen<'_>, dt: &DatatypeHir, name: &str, tp_use: &str) {
    let default_ctor = dt
        .ctors
        .iter()
        .find(|c| {
            c.params
                .iter()
                .all(|p| p.is_ghost || !is_boxed_field(g.ctx.cp, dt.id, &p.ty))
        })
        .or_else(|| dt.ctors.first());
    let Some(ctor) = default_ctor else {
        return;
    };
    let bounds = fmt_type_params_decl(&dt.type_params, ": Default");
    let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
    let non_ghost: Vec<String> = ctor
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| {
            format!(
                "{}: Default::default()",
                sanitize_ident(&p.name, RUST_RESERVED)
            )
        })
        .collect();
    g.ctx
        .line(&format!("impl{bounds} Default for {name}{tp_use} {{"));
    g.ctx.indent();
    g.ctx.line("fn default() -> Self {");
    g.ctx.indent();
    if non_ghost.is_empty() {
        g.ctx.line(&format!("Self::{cname}"));
    } else {
        g.ctx
            .line(&format!("Self::{cname} {{ {} }}", non_ghost.join(", ")));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_datatype_print(g: &mut RustGen<'_>, dt: &DatatypeHir, name: &str, tp_use: &str) {
    let impl_bounds = fmt_type_params_decl(&dt.type_params, ": DafnyPrint");
    g.ctx.line(&format!(
        "impl{impl_bounds} DafnyPrint for {name}{tp_use} {{"
    ));
    g.ctx.indent();
    g.ctx
        .line("fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {");
    g.ctx.indent();
    g.ctx.line("match self {");
    g.ctx.indent();
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
        let non_ghost: Vec<String> = ctor
            .params
            .iter()
            .filter(|p| !p.is_ghost)
            .map(|p| sanitize_ident(&p.name, RUST_RESERVED))
            .collect();
        let raw_cname = escape_string_lit(&ctor.name, true);
        if non_ghost.is_empty() {
            g.ctx
                .line(&format!("Self::{cname} => f.write_str(\"{raw_cname}\"),"));
        } else {
            let pat = non_ghost.join(", ");
            g.ctx.line(&format!("Self::{cname} {{ {pat} }} => {{"));
            g.ctx.indent();
            g.ctx.line(&format!("f.write_str(\"{raw_cname}(\")?;"));
            for (idx, field) in non_ghost.iter().enumerate() {
                if idx > 0 {
                    g.ctx.line("f.write_str(\", \")?;");
                }
                g.ctx.line(&format!("{field}.fmt_dafny(f)?;"));
            }
            g.ctx.line("f.write_str(\")\")");
            g.ctx.dedent();
            g.ctx.line("}");
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
}

fn emit_datatype_members(
    g: &mut RustGen<'_>,
    dt: &DatatypeHir,
    name: &str,
    tp_use: &str,
) -> Result<(), String> {
    let funcs: Vec<&FunctionHir> = dt
        .functions
        .iter()
        .filter_map(|id| g.ctx.cp.functions.get(id).copied())
        .filter(|f| g.ctx.is_fn_emitted(f))
        .collect();
    let methods: Vec<&MethodHir> = dt
        .methods
        .iter()
        .filter_map(|id| g.ctx.cp.methods.get(id).copied())
        .filter(|m| g.ctx.is_method_emitted(m))
        .collect();
    if funcs.is_empty() && methods.is_empty() {
        return Ok(());
    }
    let impl_bounds = fmt_type_params_decl(&dt.type_params, ": Clone + Ord + Default + 'static");
    g.ctx.line(&format!("impl{impl_bounds} {name}{tp_use} {{"));
    g.ctx.indent();
    for f in funcs {
        emit_function(g, f, ImplKind::Datatype)?;
    }
    for m in methods {
        emit_method(g, m, ImplKind::Datatype)?;
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_class(g: &mut RustGen<'_>, cls: &ClassHir) -> Result<(), String> {
    let name = g.ctx.ty_name(cls.id);
    let tp_decl = fmt_type_params_decl(&cls.type_params, ": Default");
    let tp_use = fmt_type_params_use(&cls.type_params);
    g.ctx.line("#[derive(Clone, Debug, Default)]");
    g.ctx.line(&format!("struct {name}{tp_decl} {{"));
    g.ctx.indent();
    for fld in &cls.fields {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, RUST_RESERVED);
            let fty = rust_ty(g.ctx.cp, &g.ctx, &fld.ty);
            g.ctx.line(&format!("pub {fname}: {fty},"));
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");

    let funcs: Vec<&FunctionHir> = cls
        .functions
        .iter()
        .filter_map(|id| g.ctx.cp.functions.get(id).copied())
        .filter(|f| g.ctx.is_fn_emitted(f))
        .collect();
    let methods: Vec<&MethodHir> = cls
        .methods
        .iter()
        .filter_map(|id| g.ctx.cp.methods.get(id).copied())
        .filter(|m| g.ctx.is_method_emitted(m))
        .collect();

    if !funcs.is_empty() || !methods.is_empty() {
        let impl_bounds =
            fmt_type_params_decl(&cls.type_params, ": Clone + Ord + Default + 'static");
        g.ctx.line(&format!("impl{impl_bounds} {name}{tp_use} {{"));
        g.ctx.indent();
        for f in funcs {
            emit_function(g, f, ImplKind::Class)?;
        }
        for m in methods {
            emit_method(g, m, ImplKind::Class)?;
        }
        g.ctx.dedent();
        g.ctx.line("}");
    }
    g.ctx.blank();
    Ok(())
}

fn emit_const(g: &mut RustGen<'_>, c: &ConstHir) -> Result<(), String> {
    let Some(init) = &c.init else {
        return Ok(());
    };
    let name = g.ctx.const_name(c.id);
    let ty = rust_ty(g.ctx.cp, &g.ctx, &c.ty);
    let expr_s = rust_expr(g, init)?;
    g.ctx.line(&format!("fn {name}() -> {ty} {{ {expr_s} }}"));
    Ok(())
}

fn emit_function(g: &mut RustGen<'_>, f: &FunctionHir, owner_kind: ImplKind) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    g.impl_kind = if f.is_static {
        ImplKind::None
    } else {
        owner_kind
    };
    let fn_name = g.ctx.fn_name(f.id);
    let tp_decl = fmt_type_params_decl(&f.type_params, ": Clone + Ord + Default + 'static");
    let mut params = Vec::new();
    match g.impl_kind {
        ImplKind::Datatype => params.push("&self".to_owned()),
        ImplKind::Class => params.push("_dafny_this: DafnyRef<Self>".to_owned()),
        ImplKind::None => {}
    }
    for p in &f.params {
        if !p.is_ghost {
            let pname = g.ctx.local_name(p);
            let pty = rust_ty(g.ctx.cp, &g.ctx, &p.ty);
            params.push(format!("{pname}: {pty}"));
        }
    }
    let ret_ty = rust_ty(g.ctx.cp, &g.ctx, &f.return_ty);
    g.ctx.line(&format!(
        "fn {fn_name}{tp_decl}({}) -> {ret_ty} {{",
        params.join(", ")
    ));
    g.ctx.indent();
    if let Some(stmts) = &f.by_method {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        for rv in &rets {
            let rname = g.ctx.local_name(rv);
            let def = rust_default(g.ctx.cp, &g.ctx, &rv.ty);
            g.ctx.line(&format!("let mut {rname}: {ret_ty} = {def};"));
        }
        for stmt in stmts {
            emit_method_stmt(g, stmt, &rets)?;
        }
        if let Some(rv) = &f.return_var {
            let rname = g.ctx.local_name(rv);
            g.ctx.line(&rname);
        }
    } else if let Some(body) = &f.body {
        let b = rust_expr(g, body)?;
        g.ctx.line(&b);
    } else {
        g.ctx.line(&rust_default(g.ctx.cp, &g.ctx, &f.return_ty));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.blank();
    g.impl_kind = ImplKind::None;
    Ok(())
}

fn emit_method(g: &mut RustGen<'_>, m: &MethodHir, owner_kind: ImplKind) -> Result<(), String> {
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    g.impl_kind = if m.is_static {
        ImplKind::None
    } else {
        owner_kind
    };
    let mname = g.ctx.method_name(m.id);
    let tp_decl = fmt_type_params_decl(&m.type_params, ": Clone + Ord + Default + 'static");
    let mut params = Vec::new();
    match g.impl_kind {
        ImplKind::Datatype => params.push("&self".to_owned()),
        ImplKind::Class => params.push("_dafny_this: DafnyRef<Self>".to_owned()),
        ImplKind::None => {}
    }
    for p in &m.params {
        if !p.is_ghost {
            let pname = g.ctx.local_name(p);
            let pty = rust_ty(g.ctx.cp, &g.ctx, &p.ty);
            params.push(format!("{pname}: {pty}"));
        }
    }
    let non_ghost_rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let ret_sig = if non_ghost_rets.is_empty() {
        String::new()
    } else if non_ghost_rets.len() == 1 {
        format!(" -> {}", rust_ty(g.ctx.cp, &g.ctx, &non_ghost_rets[0].ty))
    } else {
        let parts: Vec<String> = non_ghost_rets
            .iter()
            .map(|r| rust_ty(g.ctx.cp, &g.ctx, &r.ty))
            .collect();
        format!(" -> ({})", parts.join(", "))
    };
    g.ctx.line(&format!(
        "fn {mname}{tp_decl}({}){ret_sig} {{",
        params.join(", ")
    ));
    g.ctx.indent();
    for r in &non_ghost_rets {
        let rname = g.ctx.local_name(r);
        let rty = rust_ty(g.ctx.cp, &g.ctx, &r.ty);
        let rdef = rust_default(g.ctx.cp, &g.ctx, &r.ty);
        g.ctx.line(&format!("let mut {rname}: {rty} = {rdef};"));
    }
    if let Some(body) = &m.body {
        for stmt in body {
            emit_method_stmt(g, stmt, &m.returns)?;
        }
    }
    if !non_ghost_rets.is_empty() {
        let names: Vec<String> = non_ghost_rets.iter().map(|r| g.ctx.local_name(r)).collect();
        if names.len() == 1 {
            g.ctx.line(&names[0]);
        } else {
            g.ctx.line(&format!("({})", names.join(", ")));
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.blank();
    g.impl_kind = ImplKind::None;
    Ok(())
}

fn emit_method_stmt(
    g: &mut RustGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    emit_stmt_with_label(g, stmt, all_returns, None)
}

fn emit_stmt_with_label(
    g: &mut RustGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    if is_ghost_stmt_in(g.ctx.cp, stmt) {
        return Ok(());
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => emit_block_stmt(g, stmts, all_returns, dafny_label),
        TypedStmtKind::VarDecl { vars, init } => emit_var_decl(g, vars, init.as_ref()),
        TypedStmtKind::Assign { lhs, rhs } => emit_assign(g, lhs, rhs),
        TypedStmtKind::MethodCall {
            method,
            receiver,
            args,
            outs,
            ..
        } => emit_method_call(g, *method, receiver.as_ref(), args, outs),
        TypedStmtKind::ExprStmt(e) => {
            let es = rust_expr(g, e)?;
            g.ctx.line(&format!("let _ = {es};"));
            Ok(())
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => emit_if_stmt(
            g,
            cond.as_ref(),
            then_branch,
            else_branch.as_deref(),
            all_returns,
        ),
        TypedStmtKind::IfCase { cases } => emit_if_case_stmt(g, cases, all_returns),
        TypedStmtKind::While { cond, body, .. } => {
            emit_while_stmt(g, cond.as_ref(), body.as_deref(), all_returns, dafny_label)
        }
        TypedStmtKind::For {
            var,
            start,
            dir,
            end,
            body,
            ..
        } => {
            let spec = ForLoopSpec {
                var,
                start,
                dir: *dir,
                end: end.as_ref(),
                body: body.as_deref(),
                dafny_label,
            };
            emit_for_stmt(g, &spec, all_returns)
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            emit_match_stmt(g, scrutinee, cases, all_returns)
        }
        TypedStmtKind::Expect { expr, msg } => {
            let es = rust_expr(g, expr)?;
            let ms = match msg.as_ref() {
                None => "\"expectation violation\"".to_owned(),
                Some(m) => format!("format!(\"{{}}\", DafnyFmt(&({})))", rust_expr(g, m)?),
            };
            g.ctx
                .line(&format!("if !({es}) {{ panic!(\"{{}}\", {ms}); }}"));
            Ok(())
        }
        TypedStmtKind::Return { values } => emit_return_stmt(g, values, all_returns),
        TypedStmtKind::Break { label, count } => emit_break_stmt(g, label.as_deref(), *count),
        TypedStmtKind::Continue { label } => emit_continue_stmt(g, label.as_deref()),
        TypedStmtKind::Label { label, stmt } => {
            emit_stmt_with_label(g, stmt, all_returns, Some(label.clone()))
        }
        TypedStmtKind::Print(args) => {
            for arg in args {
                let as_s = rust_expr(g, arg)?;
                g.ctx
                    .line(&format!("print!(\"{{}}\", DafnyFmt(&({as_s})));"));
            }
            Ok(())
        }
        TypedStmtKind::AssignSuchThat { .. } => Err(
            "executable assign-such-that (`:|`) statement is not supported in Rust codegen"
                .to_owned(),
        ),
        TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Forall { .. }
        | TypedStmtKind::Opaque { .. } => Ok(()),
    }
}

fn emit_block_stmt(
    g: &mut RustGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    if let Some(lbl) = dafny_label {
        let rust_lbl = g.ctx.fresh_tmp("'_blk");
        g.ctx.loop_stack.push(LoopFrame {
            dafny_label: Some(lbl),
            break_label: rust_lbl.clone(),
            continue_label: String::new(),
            is_loop: false,
            is_rust_for_step: false,
        });
        g.ctx.line(&format!("{rust_lbl}: {{"));
        g.ctx.indent();
        for s in stmts {
            emit_method_stmt(g, s, all_returns)?;
        }
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.loop_stack.pop();
    } else {
        g.ctx.line("{");
        g.ctx.indent();
        for s in stmts {
            emit_method_stmt(g, s, all_returns)?;
        }
        g.ctx.dedent();
        g.ctx.line("}");
    }
    Ok(())
}

fn emit_if_stmt(
    g: &mut RustGen<'_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let cs = match cond {
        None => "true".to_owned(),
        Some(c) => rust_expr(g, c)?,
    };
    g.ctx.line(&format!("if {cs} {{"));
    g.ctx.indent();
    for s in then_branch {
        emit_method_stmt(g, s, all_returns)?;
    }
    g.ctx.dedent();
    if let Some(el) = else_branch {
        g.ctx.line("} else {");
        g.ctx.indent();
        emit_method_stmt(g, el, all_returns)?;
        g.ctx.dedent();
    }
    g.ctx.line("}");
    Ok(())
}

fn emit_if_case_stmt<S>(
    g: &mut RustGen<'_>,
    cases: &[(TypedExpr, Vec<TypedStmt>, S)],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    for (idx, (guard, body, _)) in cases.iter().enumerate() {
        let gs = rust_expr(g, guard)?;
        let kw = if idx == 0 { "if" } else { "} else if" };
        g.ctx.line(&format!("{kw} {gs} {{"));
        g.ctx.indent();
        for s in body {
            emit_method_stmt(g, s, all_returns)?;
        }
        g.ctx.dedent();
    }
    if !cases.is_empty() {
        g.ctx.line("}");
    }
    Ok(())
}

fn emit_while_stmt(
    g: &mut RustGen<'_>,
    cond: Option<&TypedExpr>,
    body: Option<&[TypedStmt]>,
    all_returns: &[VarDeclHir],
    dafny_label: Option<String>,
) -> Result<(), String> {
    let cs = match cond {
        None => "true".to_owned(),
        Some(c) => rust_expr(g, c)?,
    };
    let loop_lbl = g.ctx.fresh_tmp("'_loop");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label,
        break_label: loop_lbl.clone(),
        continue_label: loop_lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
    });
    g.ctx.line(&format!("{loop_lbl}: while {cs} {{"));
    g.ctx.indent();
    if let Some(b) = body {
        for s in b {
            emit_method_stmt(g, s, all_returns)?;
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.loop_stack.pop();
    Ok(())
}

struct ForLoopSpec<'a> {
    var: &'a VarDeclHir,
    start: &'a TypedExpr,
    dir: ForDir,
    end: Option<&'a TypedExpr>,
    body: Option<&'a [TypedStmt]>,
    dafny_label: Option<String>,
}

fn emit_for_stmt(
    g: &mut RustGen<'_>,
    spec: &ForLoopSpec<'_>,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let Some(end_e) = spec.end else {
        return Err(
            "unbounded `for` loop without a bound is not supported in Rust codegen".to_owned(),
        );
    };
    let vname = g.ctx.local_name(spec.var);
    let ss = rust_expr(g, spec.start)?;
    let es = rust_expr(g, end_e)?;
    let limit_var = g.ctx.fresh_tmp("_for_end");
    let loop_lbl = g.ctx.fresh_tmp("'_for");
    let step_lbl = g.ctx.fresh_tmp("'_step");
    g.ctx.line(&format!("let mut {vname}: i128 = {ss};"));
    g.ctx.line(&format!("let {limit_var}: i128 = {es};"));
    if spec.dir == ForDir::To {
        g.ctx.loop_stack.push(LoopFrame {
            dafny_label: spec.dafny_label.clone(),
            break_label: loop_lbl.clone(),
            continue_label: step_lbl.clone(),
            is_loop: true,
            is_rust_for_step: true,
        });
        g.ctx
            .line(&format!("{loop_lbl}: while {vname} < {limit_var} {{"));
        g.ctx.indent();
        g.ctx.line(&format!("{step_lbl}: {{"));
        g.ctx.indent();
        if let Some(b) = spec.body {
            for s in b {
                emit_method_stmt(g, s, all_returns)?;
            }
        }
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.line(&format!("{vname} += 1;"));
    } else {
        g.ctx.loop_stack.push(LoopFrame {
            dafny_label: spec.dafny_label.clone(),
            break_label: loop_lbl.clone(),
            continue_label: loop_lbl.clone(),
            is_loop: true,
            is_rust_for_step: false,
        });
        g.ctx
            .line(&format!("{loop_lbl}: while {vname} > {limit_var} {{"));
        g.ctx.indent();
        g.ctx.line(&format!("{vname} -= 1;"));
        if let Some(b) = spec.body {
            for s in b {
                emit_method_stmt(g, s, all_returns)?;
            }
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.loop_stack.pop();
    Ok(())
}

fn emit_return_stmt(
    g: &mut RustGen<'_>,
    values: &[TypedExpr],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    if values.is_empty() {
        let exec_rets: Vec<String> = all_returns
            .iter()
            .filter(|r| !r.is_ghost)
            .map(|r| g.ctx.local_name(r))
            .collect();
        if exec_rets.is_empty() {
            g.ctx.line("return;");
        } else if exec_rets.len() == 1 {
            g.ctx.line(&format!("return {};", exec_rets[0]));
        } else {
            g.ctx.line(&format!("return ({});", exec_rets.join(", ")));
        }
        return Ok(());
    }
    let exec_vals = exec_return_values(all_returns, values);
    if exec_vals.is_empty() {
        g.ctx.line("return;");
    } else if exec_vals.len() == 1 {
        let v = rust_expr(g, exec_vals[0])?;
        g.ctx.line(&format!("return {v};"));
    } else {
        let vs: Vec<String> = exec_vals
            .iter()
            .map(|v| rust_expr(g, v))
            .collect::<Result<_, _>>()?;
        g.ctx.line(&format!("return ({});", vs.join(", ")));
    }
    Ok(())
}

fn emit_break_stmt(g: &mut RustGen<'_>, label: Option<&str>, count: usize) -> Result<(), String> {
    if let Some(frame) = g.ctx.resolve_break_target(label, count) {
        let lbl = frame.break_label.clone();
        g.ctx.line(&format!("break {lbl};"));
    } else if label.is_none() && count <= 1 {
        g.ctx.line("break;");
    } else {
        return Err("unresolved `break` target in Rust codegen".to_owned());
    }
    Ok(())
}

fn emit_continue_stmt(g: &mut RustGen<'_>, label: Option<&str>) -> Result<(), String> {
    if let Some(frame) = g.ctx.resolve_continue_target(label) {
        let lbl = frame.continue_label.clone();
        if frame.is_rust_for_step {
            g.ctx.line(&format!("break {lbl};"));
        } else {
            g.ctx.line(&format!("continue {lbl};"));
        }
    } else if label.is_none() {
        g.ctx.line("continue;");
    } else {
        return Err("unresolved `continue` label in Rust codegen".to_owned());
    }
    Ok(())
}

fn pattern_has_boxed_subpat(cp: &CompiledProgram<'_>, pat: &TypedPattern) -> bool {
    match pat {
        TypedPattern::Wildcard(_, _) | TypedPattern::Var(_) | TypedPattern::Lit(_) => false,
        TypedPattern::Tuple { elems, .. } => elems.iter().any(|e| pattern_has_boxed_subpat(cp, e)),
        TypedPattern::Or { left, right, .. } => {
            pattern_has_boxed_subpat(cp, left) || pattern_has_boxed_subpat(cp, right)
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let Some(dt) = cp.datatypes.get(datatype) else {
                return false;
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return false;
            };
            exec_pattern_ctor_args(ctor, args)
                .into_iter()
                .any(|(f, p)| {
                    (!matches!(p, TypedPattern::Wildcard(_, _))
                        && is_boxed_field(cp, *datatype, &f.ty))
                        || pattern_has_boxed_subpat(cp, p)
                })
        }
    }
}

fn emit_match_stmt(
    g: &mut RustGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let sc = rust_expr(g, scrutinee)?;
    let needs_unbox = cases
        .iter()
        .any(|c| pattern_has_boxed_subpat(g.ctx.cp, &c.pattern));
    if !needs_unbox {
        g.ctx.line(&format!("match {sc} {{"));
        g.ctx.indent();
        for c in cases {
            g.ctx.register_pattern_aliases(&c.pattern);
            let pat = rust_pattern(g, &c.pattern)?;
            g.ctx.line(&format!("{pat} => {{"));
            g.ctx.indent();
            for s in &c.body {
                emit_method_stmt(g, s, all_returns)?;
            }
            g.ctx.dedent();
            g.ctx.line("}");
        }
        g.ctx.dedent();
        g.ctx.line("}");
        return Ok(());
    }

    let sc_var = g.ctx.fresh_tmp("_ms");
    let done_lbl = g.ctx.fresh_tmp("'_match");
    g.ctx.line(&format!("let {sc_var} = {sc};"));
    g.ctx.line(&format!("{done_lbl}: {{"));
    g.ctx.indent();
    for c in cases {
        g.ctx.register_pattern_aliases(&c.pattern);
        emit_rust_pattern_stmt_arm(g, &sc_var, &c.pattern, &done_lbl, &c.body, all_returns)?;
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_rust_pattern_stmt_arm(
    g: &mut RustGen<'_>,
    scrut: &str,
    pat: &TypedPattern,
    done_lbl: &str,
    body: &[TypedStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    emit_rust_pattern_guard(g, scrut, pat, &mut |g_inner| {
        for s in body {
            emit_method_stmt(g_inner, s, all_returns)?;
        }
        g_inner.ctx.line(&format!("break {done_lbl};"));
        Ok(())
    })
}

fn emit_rust_pattern_guard(
    g: &mut RustGen<'_>,
    scrut: &str,
    pat: &TypedPattern,
    on_match: &mut dyn FnMut(&mut RustGen<'_>) -> Result<(), String>,
) -> Result<(), String> {
    match pat {
        TypedPattern::Wildcard(_, _) => on_match(g),
        TypedPattern::Var(v) => {
            if !v.is_ghost {
                let vn = g.ctx.local_name(v);
                g.ctx.line(&format!("let {vn} = ({scrut}).clone();"));
            }
            on_match(g)
        }
        TypedPattern::Lit(e) => {
            let ls = rust_expr(g, e)?;
            g.ctx.line(&format!("if {scrut} == {ls} {{"));
            g.ctx.indent();
            on_match(g)?;
            g.ctx.dedent();
            g.ctx.line("}");
            Ok(())
        }
        TypedPattern::Tuple { elems, .. } => {
            emit_rust_tuple_pattern_guard(g, scrut, elems, on_match)
        }
        TypedPattern::Or { left, right, .. } => {
            emit_rust_pattern_guard(g, scrut, left, on_match)?;
            emit_rust_pattern_guard(g, scrut, right, on_match)
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype definition in match pattern".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing datatype constructor in match pattern".to_owned());
            };
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            let zipped = exec_pattern_ctor_args(ctor, args);
            let mut field_binds = Vec::new();
            let mut sub_checks = Vec::new();
            for (f, subpat) in zipped {
                let fname = sanitize_ident(&f.name, RUST_RESERVED);
                if matches!(subpat, TypedPattern::Wildcard(_, _)) {
                    field_binds.push(format!("{fname}: _"));
                } else {
                    let tmp = g.ctx.fresh_tmp("_pf");
                    field_binds.push(format!("{fname}: {tmp}"));
                    let boxed = is_boxed_field(g.ctx.cp, *datatype, &f.ty);
                    let access = if boxed { format!("(*{tmp})") } else { tmp };
                    sub_checks.push((access, subpat));
                }
            }
            if field_binds.is_empty() {
                g.ctx
                    .line(&format!("if let {dt_name}::{cname} = &{scrut} {{"));
            } else {
                g.ctx.line(&format!(
                    "if let {dt_name}::{cname} {{ {} }} = &{scrut} {{",
                    field_binds.join(", ")
                ));
            }
            g.ctx.indent();
            emit_rust_subchecks(g, &sub_checks, on_match)?;
            g.ctx.dedent();
            g.ctx.line("}");
            Ok(())
        }
    }
}

fn emit_rust_tuple_pattern_guard(
    g: &mut RustGen<'_>,
    scrut: &str,
    elems: &[TypedPattern],
    on_match: &mut dyn FnMut(&mut RustGen<'_>) -> Result<(), String>,
) -> Result<(), String> {
    let checks: Vec<(String, &TypedPattern)> = elems
        .iter()
        .enumerate()
        .filter(|(_, p)| !matches!(p, TypedPattern::Wildcard(_, _)))
        .map(|(i, p)| (format!("{scrut}.{i}"), p))
        .collect();
    emit_rust_subchecks(g, &checks, on_match)
}

fn emit_rust_subchecks(
    g: &mut RustGen<'_>,
    checks: &[(String, &TypedPattern)],
    on_match: &mut dyn FnMut(&mut RustGen<'_>) -> Result<(), String>,
) -> Result<(), String> {
    let Some(((access, pat), rest)) = checks.split_first() else {
        return on_match(g);
    };
    emit_rust_pattern_guard(g, access, pat, &mut |g_inner| {
        emit_rust_subchecks(g_inner, rest, on_match)
    })
}

fn emit_var_decl(
    g: &mut RustGen<'_>,
    vars: &[VarDeclHir],
    init: Option<&TypedVarInit>,
) -> Result<(), String> {
    let exec_vars: Vec<&VarDeclHir> = vars.iter().filter(|v| !v.is_ghost).collect();
    if exec_vars.is_empty() {
        return Ok(());
    }
    match init {
        Some(TypedVarInit::Assign(rhss)) => {
            if let Some(pairs) = exec_var_decl_inits(vars, rhss) {
                for (v, r) in pairs {
                    let vname = g.ctx.local_name(v);
                    let vty = rust_ty(g.ctx.cp, &g.ctx, &v.ty);
                    let r_s = match r {
                        TypedAssignRhs::Expr(e) => rust_expr(g, e)?,
                        TypedAssignRhs::Havoc(_) => rust_default(g.ctx.cp, &g.ctx, &v.ty),
                    };
                    g.ctx.line(&format!("let mut {vname}: {vty} = {r_s};"));
                }
            } else {
                for v in exec_vars {
                    let vname = g.ctx.local_name(v);
                    let vty = rust_ty(g.ctx.cp, &g.ctx, &v.ty);
                    let def = rust_default(g.ctx.cp, &g.ctx, &v.ty);
                    g.ctx.line(&format!("let mut {vname}: {vty} = {def};"));
                }
            }
        }
        Some(TypedVarInit::SuchThat { .. }) => {
            return Err(
                "executable variable assign-such-that (`:|`) is not supported in Rust codegen"
                    .to_owned(),
            );
        }
        None => {
            for v in exec_vars {
                let vname = g.ctx.local_name(v);
                let vty = rust_ty(g.ctx.cp, &g.ctx, &v.ty);
                let def = rust_default(g.ctx.cp, &g.ctx, &v.ty);
                g.ctx.line(&format!("let mut {vname}: {vty} = {def};"));
            }
        }
    }
    Ok(())
}

fn emit_assign(
    g: &mut RustGen<'_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
) -> Result<(), String> {
    let mut vals = Vec::with_capacity(rhs.len());
    for (idx, r) in rhs.iter().enumerate() {
        let tmp = g.ctx.fresh_tmp(&format!("_rhs_{idx}"));
        let rs = match r {
            TypedAssignRhs::Expr(e) => rust_expr(g, e)?,
            TypedAssignRhs::Havoc(_) => lhs.get(idx).map_or_else(
                || "Default::default()".to_owned(),
                |l| rust_default(g.ctx.cp, &g.ctx, l.ty()),
            ),
        };
        g.ctx.line(&format!("let {tmp} = {rs};"));
        vals.push(tmp);
    }
    for (l, val) in lhs.iter().zip(vals.iter()) {
        emit_single_lhs_assign(g, l, val)?;
    }
    Ok(())
}

fn emit_single_lhs_assign(
    g: &mut RustGen<'_>,
    lhs: &TypedAssignLhs,
    val: &str,
) -> Result<(), String> {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            let lname = g.ctx.lookup_local(*id, name);
            g.ctx.line(&format!("{lname} = {val};"));
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let fname = sanitize_ident(field, RUST_RESERVED);
            if matches!(receiver.kind, TypedExprKind::This) && g.impl_kind == ImplKind::Class {
                g.ctx
                    .line(&format!("_dafny_this.borrow_mut().{fname} = {val};"));
            } else {
                let rs = rust_expr(g, receiver)?;
                g.ctx.line(&format!("{rs}.borrow_mut().{fname} = {val};"));
            }
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = rust_expr(g, receiver)?;
            let idx_s = match indices.first() {
                None => "0_usize".to_owned(),
                Some(i) => format!(
                    "usize::try_from({}).expect(\"array index\")",
                    rust_expr(g, i)?
                ),
            };
            let arr_tmp = g.ctx.fresh_tmp("_arr");
            let idx_tmp = g.ctx.fresh_tmp("_idx");
            g.ctx.line(&format!("let {arr_tmp} = {rs};"));
            g.ctx.line(&format!("let {idx_tmp} = {idx_s};"));
            g.ctx
                .line(&format!("{arr_tmp}.borrow_mut()[{idx_tmp}] = {val};"));
        }
    }
    Ok(())
}

fn emit_method_call(
    g: &mut RustGen<'_>,
    method: DefId,
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
) -> Result<(), String> {
    let mname = g.ctx.method_name(method);
    let m_hir = g.ctx.cp.methods.get(&method).copied();
    let compiled_args: Vec<String> = exec_call_args(m_hir.map(|m| m.params.as_slice()), args)
        .into_iter()
        .map(|a| rust_expr(g, a))
        .collect::<Result<_, _>>()?;

    let call_expr = if let Some(recv) = receiver
        && m_hir.is_some_and(|m| !m.is_static)
    {
        let r_s = rust_expr(g, recv)?;
        if let Some(owner_id) = m_hir.and_then(|m| m.enclosing_datatype)
            && g.ctx.cp.classes.contains_key(&owner_id)
        {
            let oname = g.ctx.ty_name(owner_id);
            let mut full_args = vec![r_s];
            full_args.extend(compiled_args);
            format!("{oname}::{mname}({})", full_args.join(", "))
        } else {
            format!("{r_s}.{mname}({})", compiled_args.join(", "))
        }
    } else if let Some(owner_id) = m_hir.and_then(|m| m.enclosing_datatype) {
        let oname = g.ctx.ty_name(owner_id);
        format!("{oname}::{mname}({})", compiled_args.join(", "))
    } else {
        format!("{mname}({})", compiled_args.join(", "))
    };

    let exec_outs = exec_method_outs(m_hir.map(|m| m.returns.as_slice()), outs);
    if exec_outs.is_empty() {
        g.ctx.line(&format!("{call_expr};"));
    } else if exec_outs.len() == 1 {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("let {tmp} = {call_expr};"));
        emit_single_lhs_assign(g, exec_outs[0], &tmp)?;
    } else {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("let {tmp} = {call_expr};"));
        for (idx, l) in exec_outs.iter().enumerate() {
            let elem = format!("{tmp}.{idx}");
            emit_single_lhs_assign(g, l, &elem)?;
        }
    }
    Ok(())
}

fn rust_ty(cp: &CompiledProgram<'_>, ctx: &CodegenCtx<'_>, ty: &Ty) -> String {
    match cp.unwrap_ty(ty) {
        Ty::Bool => "bool".to_owned(),
        Ty::Real => "DafnyReal".to_owned(),
        Ty::Char => "char".to_owned(),
        Ty::Seq(inner) => format!("Vec<{}>", rust_ty(cp, ctx, inner)),
        Ty::Set(inner) | Ty::ISet(inner) => format!("BTreeSet<{}>", rust_ty(cp, ctx, inner)),
        Ty::MultiSet(inner) => format!("DafnyMultiSet<{}>", rust_ty(cp, ctx, inner)),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            format!("BTreeMap<{}, {}>", rust_ty(cp, ctx, k), rust_ty(cp, ctx, v))
        }
        Ty::Tuple(elems) => {
            if elems.is_empty() {
                "()".to_owned()
            } else if elems.len() == 1 {
                format!("({},)", rust_ty(cp, ctx, &elems[0]))
            } else {
                let ps: Vec<String> = elems.iter().map(|e| rust_ty(cp, ctx, e)).collect();
                format!("({})", ps.join(", "))
            }
        }
        Ty::Datatype { id, args, .. } => {
            let base = ctx.ty_name(*id);
            if args.is_empty() {
                base
            } else {
                let ps: Vec<String> = args.iter().map(|a| rust_ty(cp, ctx, a)).collect();
                format!("{base}<{}>", ps.join(", "))
            }
        }
        Ty::Class { id, args, .. } => {
            let base = ctx.ty_name(*id);
            if args.is_empty() {
                format!("DafnyRef<{base}>")
            } else {
                let ps: Vec<String> = args.iter().map(|a| rust_ty(cp, ctx, a)).collect();
                format!("DafnyRef<{base}<{}>>", ps.join(", "))
            }
        }
        Ty::Array { elem, .. } => format!("DafnyRef<Vec<{}>>", rust_ty(cp, ctx, elem)),
        Ty::TypeParam { name, .. } => sanitize_ident(name, RUST_RESERVED),
        _ => "i128".to_owned(),
    }
}

fn rust_default(cp: &CompiledProgram<'_>, ctx: &CodegenCtx<'_>, ty: &Ty) -> String {
    match cp.unwrap_ty(ty) {
        Ty::Bool => "false".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "0_i128".to_owned(),
        Ty::Real => "DafnyReal(0.0)".to_owned(),
        Ty::Char => "'\\0'".to_owned(),
        Ty::Seq(inner) => format!("Vec::<{}>::new()", rust_ty(cp, ctx, inner)),
        Ty::Set(inner) | Ty::ISet(inner) => {
            format!("BTreeSet::<{}>::new()", rust_ty(cp, ctx, inner))
        }
        Ty::MultiSet(inner) => format!("DafnyMultiSet::<{}>::new()", rust_ty(cp, ctx, inner)),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            format!(
                "BTreeMap::<{}, {}>::new()",
                rust_ty(cp, ctx, k),
                rust_ty(cp, ctx, v)
            )
        }
        Ty::Class { .. } | Ty::Array { .. } => "DafnyRef::null()".to_owned(),
        _ => "Default::default()".to_owned(),
    }
}

fn rust_pattern(g: &mut RustGen<'_>, pat: &TypedPattern) -> Result<String, String> {
    match pat {
        TypedPattern::Wildcard(_, _) => Ok("_".to_owned()),
        TypedPattern::Var(v) => Ok(g.ctx.local_name(v)),
        TypedPattern::Lit(e) => rust_expr(g, e),
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in Rust pattern".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in Rust pattern".to_owned());
            };
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            let zipped = exec_pattern_ctor_args(ctor, args);
            if zipped.is_empty() {
                Ok(format!("{dt_name}::{cname}"))
            } else {
                let binds: Vec<String> = zipped
                    .into_iter()
                    .map(|(f, p)| {
                        Ok(format!(
                            "{}: {}",
                            sanitize_ident(&f.name, RUST_RESERVED),
                            rust_pattern(g, p)?
                        ))
                    })
                    .collect::<Result<_, String>>()?;
                Ok(format!("{dt_name}::{cname} {{ {} }}", binds.join(", ")))
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            let ps: Vec<String> = elems
                .iter()
                .map(|e| rust_pattern(g, e))
                .collect::<Result<_, _>>()?;
            if ps.len() == 1 {
                Ok(format!("({},)", ps[0]))
            } else {
                Ok(format!("({})", ps.join(", ")))
            }
        }
        TypedPattern::Or { left, right, .. } => Ok(format!(
            "{} | {}",
            rust_pattern(g, left)?,
            rust_pattern(g, right)?
        )),
    }
}

fn rust_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => Ok(b.to_string()),
        TypedExprKind::IntLit(s) => Ok(format!("{s}_i128")),
        TypedExprKind::RealLit(s) => {
            let lit = if s.contains('.') || s.contains('e') || s.contains('E') {
                format!("{s}_f64")
            } else {
                format!("{s}.0_f64")
            };
            Ok(format!("DafnyReal({lit})"))
        }
        TypedExprKind::CharLit(s, _) => Ok(format!("'{}'", escape_char_lit(s, true))),
        TypedExprKind::StringLit(s, _) => Ok(format!(
            "\"{}\".chars().collect::<Vec<char>>()",
            escape_string_lit(s, true)
        )),
        TypedExprKind::Local(id, name) => Ok(format!("{}.clone()", g.ctx.lookup_local(*id, name))),
        TypedExprKind::ConstRef(id, _) => Ok(format!("{}()", g.ctx.const_name(*id))),
        TypedExprKind::This => match g.impl_kind {
            ImplKind::Class => Ok("_dafny_this.clone()".to_owned()),
            ImplKind::Datatype => Ok("self.clone()".to_owned()),
            ImplKind::None => Err("`this` outside class or datatype method".to_owned()),
        },
        TypedExprKind::Null => Ok("DafnyRef::null()".to_owned()),
        TypedExprKind::Tuple(elems) => {
            let es: Vec<String> = elems
                .iter()
                .map(|e| rust_expr(g, e))
                .collect::<Result<_, _>>()?;
            if es.len() == 1 {
                Ok(format!("({},)", es[0]))
            } else {
                Ok(format!("({})", es.join(", ")))
            }
        }
        TypedExprKind::TupleIndex { receiver, index } => {
            Ok(format!("({}).{index}.clone()", rust_expr(g, receiver)?))
        }
        TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::MultiSetFrom(_)
        | TypedExprKind::MapDisplay { .. } => rust_collection_expr(g, expr),
        TypedExprKind::Cardinality(inner) => {
            let ins = rust_expr(g, inner)?;
            match g.ctx.cp.unwrap_ty(&inner.ty) {
                Ty::MultiSet(_) => Ok(format!("{ins}.len()")),
                _ => Ok(format!("({ins}.len() as i128)")),
            }
        }
        TypedExprKind::Unary { op, expr: inner } => {
            let s = rust_expr(g, inner)?;
            match op {
                UnOp::Neg => Ok(format!("-({s})")),
                UnOp::Not | UnOp::BitNot => Ok(format!("!({s})")),
            }
        }
        TypedExprKind::Binary { op, left, right } => {
            let ls = rust_expr(g, left)?;
            let rs = rust_expr(g, right)?;
            rust_binary_parts(g.ctx.cp, *op, &ls, &left.ty, &rs, &right.ty)
        }
        TypedExprKind::ChainedRel { first, ops } => rust_chained_rel(g, first, ops),
        TypedExprKind::Cast { expr: inner, to } => rust_cast_expr(g, inner, to),
        TypedExprKind::DatatypeCtor { .. }
        | TypedExprKind::DatatypeDiscriminator { .. }
        | TypedExprKind::DatatypeDestructor { .. }
        | TypedExprKind::DatatypeUpdate { .. } => rust_datatype_expr(g, expr),
        TypedExprKind::FunctionCall { .. }
        | TypedExprKind::Apply { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. }
        | TypedExprKind::FieldRead { .. }
        | TypedExprKind::ArrayLength { .. } => rust_call_and_heap_expr(g, expr),
        TypedExprKind::Index { .. }
        | TypedExprKind::IndexUpdate { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::MapMember { .. }
        | TypedExprKind::RealFloor(_) => rust_index_and_member_expr(g, expr),
        TypedExprKind::If { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::StmtExpr { .. } => rust_control_expr(g, expr),
        _ => rust_unsupported_expr(&expr.kind),
    }
}

fn rust_unsupported_expr(kind: &TypedExprKind) -> Result<String, String> {
    match kind {
        TypedExprKind::Quantifier { .. } => {
            Err("quantifier expression is not supported in executable Rust codegen".to_owned())
        }
        TypedExprKind::SetComprehension { .. } => {
            Err("set/map comprehension is not supported in executable Rust codegen".to_owned())
        }
        TypedExprKind::IsType { .. } => {
            Err("runtime `is` type test is not supported in Rust codegen".to_owned())
        }
        _ => Err("ghost or invalid expression encountered in executable Rust codegen".to_owned()),
    }
}

fn rust_control_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => Ok(format!(
            "if {} {{ {} }} else {{ {} }}",
            rust_expr(g, cond)?,
            rust_expr(g, then_branch)?,
            rust_expr(g, else_branch)?
        )),
        TypedExprKind::Let {
            vars,
            is_such_that,
            rhs,
            body,
            ..
        } => {
            if *is_such_that {
                return Err(
                    "executable let-such-that (`:|`) expression is not supported in Rust codegen"
                        .to_owned(),
                );
            }
            let mut stmts = String::from("{ ");
            for (v, r) in exec_let_bindings(vars, rhs) {
                let vn = g.ctx.local_name(v);
                let rs = rust_expr(g, r)?;
                let _ = write!(stmts, "let {vn} = {rs}; ");
            }
            let bs = rust_expr(g, body)?;
            let _ = write!(stmts, "{bs} }}");
            Ok(stmts)
        }
        TypedExprKind::Match { scrutinee, cases } => rust_match_expr(g, scrutinee, cases),
        TypedExprKind::Lambda { params, body, .. } => {
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !p.is_ghost)
                .map(|p| {
                    format!(
                        "{}: {}",
                        g.ctx.local_name(p),
                        rust_ty(g.ctx.cp, &g.ctx, &p.ty)
                    )
                })
                .collect();
            let b = rust_expr(g, body)?;
            Ok(format!("move |{}| {b}", ps.join(", ")))
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            if is_ghost_stmt_in(g.ctx.cp, stmt) {
                return rust_expr(g, inner);
            }
            let saved = std::mem::replace(
                &mut g.ctx.writer,
                crate::common::CodeWriter::new("    ", 256),
            );
            let res = (|| -> Result<String, String> {
                emit_method_stmt(g, stmt, &[])?;
                rust_expr(g, inner)
            })();
            let body_writer = std::mem::replace(&mut g.ctx.writer, saved);
            let inner_s = res?;
            let stmt_s = body_writer.finish();
            Ok(format!("{{ {stmt_s} {inner_s} }}"))
        }
        _ => Err("internal error in rust_control_expr".to_owned()),
    }
}

fn rust_collection_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::SeqDisplay(elems) => {
            if elems.is_empty() {
                let elem_ty = match g.ctx.cp.unwrap_ty(&expr.ty) {
                    Ty::Seq(inner) => rust_ty(g.ctx.cp, &g.ctx, inner),
                    _ => "i128".to_owned(),
                };
                Ok(format!("Vec::<{elem_ty}>::new()"))
            } else {
                let es: Vec<String> = elems
                    .iter()
                    .map(|e| rust_expr(g, e))
                    .collect::<Result<_, _>>()?;
                Ok(format!("vec![{}]", es.join(", ")))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = rust_expr(g, len)?;
            let is = rust_expr(g, init)?;
            Ok(format!(
                "{{ let _n = usize::try_from({ls}).unwrap_or(0); let _f = {is}; (0.._n).map(|_i| _f(_i as i128)).collect::<Vec<_>>() }}"
            ))
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            if *is_iset {
                return Err("infinite set (`iset`) is not supported in Rust codegen".to_owned());
            }
            if elems.is_empty() {
                let elem_ty = match g.ctx.cp.unwrap_ty(&expr.ty) {
                    Ty::Set(inner) | Ty::ISet(inner) => rust_ty(g.ctx.cp, &g.ctx, inner),
                    _ => "i128".to_owned(),
                };
                Ok(format!("BTreeSet::<{elem_ty}>::new()"))
            } else {
                let es: Vec<String> = elems
                    .iter()
                    .map(|e| rust_expr(g, e))
                    .collect::<Result<_, _>>()?;
                Ok(format!("BTreeSet::from([{}])", es.join(", ")))
            }
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            if elems.is_empty() {
                let elem_ty = match g.ctx.cp.unwrap_ty(&expr.ty) {
                    Ty::MultiSet(inner) => rust_ty(g.ctx.cp, &g.ctx, inner),
                    _ => "i128".to_owned(),
                };
                Ok(format!("DafnyMultiSet::<{elem_ty}>::new()"))
            } else {
                let es: Vec<String> = elems
                    .iter()
                    .map(|e| rust_expr(g, e))
                    .collect::<Result<_, _>>()?;
                Ok(format!("DafnyMultiSet::from_vec(vec![{}])", es.join(", ")))
            }
        }
        TypedExprKind::MultiSetFrom(inner) => {
            let ins = rust_expr(g, inner)?;
            if matches!(g.ctx.cp.unwrap_ty(&inner.ty), Ty::Seq(_)) {
                Ok(format!("DafnyMultiSet::from_vec({ins})"))
            } else {
                Ok(format!("DafnyMultiSet::from_set({ins})"))
            }
        }
        TypedExprKind::MapDisplay { is_imap, entries } => {
            if *is_imap {
                return Err("infinite map (`imap`) is not supported in Rust codegen".to_owned());
            }
            if entries.is_empty() {
                let (kt, vt) = match g.ctx.cp.unwrap_ty(&expr.ty) {
                    Ty::Map(k, v) | Ty::IMap(k, v) => {
                        (rust_ty(g.ctx.cp, &g.ctx, k), rust_ty(g.ctx.cp, &g.ctx, v))
                    }
                    _ => ("i128".to_owned(), "i128".to_owned()),
                };
                Ok(format!("BTreeMap::<{kt}, {vt}>::new()"))
            } else {
                let es: Vec<String> = entries
                    .iter()
                    .map(|(k, v)| Ok(format!("({}, {})", rust_expr(g, k)?, rust_expr(g, v)?)))
                    .collect::<Result<_, String>>()?;
                Ok(format!("BTreeMap::from([{}])", es.join(", ")))
            }
        }
        _ => Err("internal error in rust_collection_expr".to_owned()),
    }
}

fn rust_chained_rel(
    g: &mut RustGen<'_>,
    first: &TypedExpr,
    ops: &[(BinOp, TypedExpr)],
) -> Result<String, String> {
    if ops.is_empty() {
        return Ok("true".to_owned());
    }
    if ops.len() == 1 {
        let ls = rust_expr(g, first)?;
        let rs = rust_expr(g, &ops[0].1)?;
        return rust_binary_parts(g.ctx.cp, ops[0].0, &ls, &first.ty, &rs, &ops[0].1.ty);
    }
    let mut binds = Vec::with_capacity(ops.len());
    let first_tmp = g.ctx.fresh_tmp("_cr");
    let first_s = rust_expr(g, first)?;
    binds.push(format!("let {first_tmp} = {first_s};"));
    let mut prev_var = first_tmp;
    let mut prev_ty = &first.ty;
    let mut checks = Vec::with_capacity(ops.len());
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        if idx + 1 < ops.len() {
            let tmp = g.ctx.fresh_tmp("_cr");
            let rs = rust_expr(g, rhs)?;
            binds.push(format!("let {tmp} = {rs};"));
            checks.push(format!(
                "({})",
                rust_binary_parts(g.ctx.cp, *op, &prev_var, prev_ty, &tmp, &rhs.ty)?
            ));
            prev_var = tmp;
            prev_ty = &rhs.ty;
        } else {
            let rs = rust_expr(g, rhs)?;
            checks.push(format!(
                "({})",
                rust_binary_parts(g.ctx.cp, *op, &prev_var, prev_ty, &rs, &rhs.ty)?
            ));
        }
    }
    Ok(format!("{{ {} {} }}", binds.join(" "), checks.join(" && ")))
}

fn rust_cast_expr(g: &mut RustGen<'_>, inner: &TypedExpr, to: &Ty) -> Result<String, String> {
    let ins = rust_expr(g, inner)?;
    match (g.ctx.cp.unwrap_ty(&inner.ty), g.ctx.cp.unwrap_ty(to)) {
        (Ty::Char, Ty::Int | Ty::Nat) => Ok(format!("({ins} as u32 as i128)")),
        (Ty::Int | Ty::Nat, Ty::Char) => Ok(format!(
            "char::from_u32(u32::try_from({ins}).unwrap_or(0)).unwrap_or('\\0')"
        )),
        (_, Ty::Real) => Ok(format!("DafnyReal({ins} as f64)")),
        (Ty::Real, Ty::Int | Ty::Nat) => Ok(format!("({ins}.0.floor() as i128)")),
        _ => Ok(ins),
    }
}

fn rust_datatype_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in constructor expression".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in datatype".to_owned());
            };
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            let zipped = exec_ctor_args(ctor, args);
            if zipped.is_empty() {
                Ok(format!("{dt_name}::{cname}"))
            } else {
                let binds: Vec<String> = zipped
                    .into_iter()
                    .map(|(p, a)| {
                        let val = rust_expr(g, a)?;
                        let wrapped = if is_boxed_field(g.ctx.cp, *datatype, &p.ty) {
                            format!("Box::new({val})")
                        } else {
                            val
                        };
                        Ok(format!(
                            "{}: {wrapped}",
                            sanitize_ident(&p.name, RUST_RESERVED)
                        ))
                    })
                    .collect::<Result<_, String>>()?;
                Ok(format!("{dt_name}::{cname} {{ {} }}", binds.join(", ")))
            }
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in discriminator".to_owned());
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return Err("missing constructor in discriminator".to_owned());
            };
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            let r_s = rust_expr(g, receiver)?;
            let has_fields = ctor.params.iter().any(|p| !p.is_ghost);
            if has_fields {
                Ok(format!("matches!({r_s}, {dt_name}::{cname} {{ .. }})"))
            } else {
                Ok(format!("matches!({r_s}, {dt_name}::{cname})"))
            }
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let dt_name = g.ctx.ty_name(*datatype);
            let r_s = rust_expr(g, receiver)?;
            let f_ident = sanitize_ident(field_name, RUST_RESERVED);
            let Some(dt) = g.ctx.cp.datatypes.get(datatype) else {
                return Err("missing datatype in destructor".to_owned());
            };
            let mut arms = Vec::new();
            for ctor in &dt.ctors {
                if let Some(fld) = ctor
                    .params
                    .iter()
                    .find(|p| !p.is_ghost && p.name == *field_name)
                {
                    let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
                    let ret_expr = if is_boxed_field(g.ctx.cp, *datatype, &fld.ty) {
                        format!("*{f_ident}")
                    } else {
                        f_ident.clone()
                    };
                    arms.push(format!(
                        "{dt_name}::{cname} {{ {f_ident}, .. }} => {ret_expr}"
                    ));
                }
            }
            if arms.is_empty() {
                return Err(format!("destructor `{field_name}` has no non-ghost fields"));
            }
            arms.push("_ => unreachable!(\"invalid destructor\")".to_owned());
            Ok(format!("match {r_s} {{ {} }}", arms.join(", ")))
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => rust_datatype_update(g, receiver, *datatype, updates),
        _ => Err("internal error in rust_datatype_expr".to_owned()),
    }
}

fn rust_datatype_update(
    g: &mut RustGen<'_>,
    receiver: &TypedExpr,
    datatype: DefId,
    updates: &[(String, TypedExpr)],
) -> Result<String, String> {
    let r_s = rust_expr(g, receiver)?;
    let dt_name = g.ctx.ty_name(datatype);
    let Some(dt) = g.ctx.cp.datatypes.get(&datatype) else {
        return Err("missing datatype in update expression".to_owned());
    };
    let mut non_ghost_upd_names = HashSet::new();
    for ctor in &dt.ctors {
        for p in &ctor.params {
            if !p.is_ghost {
                non_ghost_upd_names.insert(p.name.as_str());
            }
        }
    }
    let mut upd_map: HashMap<String, String> = HashMap::new();
    for (k, v) in updates {
        if non_ghost_upd_names.contains(k.as_str()) {
            upd_map.insert(sanitize_ident(k, RUST_RESERVED), rust_expr(g, v)?);
        }
    }
    if upd_map.is_empty() {
        return Ok(r_s);
    }
    let mut arms = Vec::new();
    for ctor in &dt.ctors {
        let non_ghost: Vec<_> = ctor.params.iter().filter(|p| !p.is_ghost).collect();
        let field_idents: Vec<String> = non_ghost
            .iter()
            .map(|p| sanitize_ident(&p.name, RUST_RESERVED))
            .collect();
        if !upd_map.keys().all(|k| field_idents.contains(k)) {
            continue;
        }
        let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
        let pat = field_idents.join(", ");
        let ctor_args: Vec<String> = non_ghost
            .iter()
            .zip(field_idents.iter())
            .map(|(p, f)| {
                upd_map.get(f).map_or_else(
                    || f.clone(),
                    |val| {
                        if is_boxed_field(g.ctx.cp, datatype, &p.ty) {
                            format!("{f}: Box::new({val})")
                        } else {
                            format!("{f}: {val}")
                        }
                    },
                )
            })
            .collect();
        arms.push(format!(
            "{dt_name}::{cname} {{ {pat} }} => {dt_name}::{cname} {{ {} }}",
            ctor_args.join(", ")
        ));
    }
    if arms.is_empty() {
        return Err("datatype update matches no constructors".to_owned());
    }
    arms.push("_ => unreachable!(\"invalid datatype update\")".to_owned());
    Ok(format!("match {r_s} {{ {} }}", arms.join(", ")))
}

fn rust_call_and_heap_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => rust_fn_call_expr(g, *func, receiver.as_deref(), args),
        TypedExprKind::Apply { callee, args } => {
            let cs = rust_expr(g, callee)?;
            let args_s: Vec<String> = args
                .iter()
                .map(|a| rust_expr(g, a))
                .collect::<Result<_, _>>()?;
            Ok(format!("({cs})({})", args_s.join(", ")))
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => {
            let fname = sanitize_ident(field, RUST_RESERVED);
            if matches!(receiver.kind, TypedExprKind::This) && g.impl_kind == ImplKind::Class {
                Ok(format!("_dafny_this.borrow().{fname}.clone()"))
            } else {
                Ok(format!(
                    "{}.borrow().{fname}.clone()",
                    rust_expr(g, receiver)?
                ))
            }
        }
        TypedExprKind::ArrayLength { receiver, .. } => Ok(format!(
            "({}.borrow().len() as i128)",
            rust_expr(g, receiver)?
        )),
        TypedExprKind::NewObject { .. } | TypedExprKind::NewArray { .. } => {
            rust_new_obj_or_array_expr(g, expr)
        }
        _ => Err("internal error in rust_call_and_heap_expr".to_owned()),
    }
}

fn rust_fn_call_expr(
    g: &mut RustGen<'_>,
    func: DefId,
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
) -> Result<String, String> {
    let fname = g.ctx.fn_name(func);
    let f_hir = g.ctx.cp.functions.get(&func).copied();
    let cargs: Vec<String> = exec_call_args(f_hir.map(|f| f.params.as_slice()), args)
        .into_iter()
        .map(|a| rust_expr(g, a))
        .collect::<Result<_, _>>()?;
    if let Some(recv) = receiver
        && f_hir.is_some_and(|f| !f.is_static)
    {
        let r_s = rust_expr(g, recv)?;
        if let Some(owner_id) = f_hir.and_then(|f| f.enclosing_datatype)
            && g.ctx.cp.classes.contains_key(&owner_id)
        {
            let oname = g.ctx.ty_name(owner_id);
            let mut full_args = vec![r_s];
            full_args.extend(cargs);
            Ok(format!("{oname}::{fname}({})", full_args.join(", ")))
        } else {
            Ok(format!("{r_s}.{fname}({})", cargs.join(", ")))
        }
    } else if let Some(owner_id) = f_hir.and_then(|f| f.enclosing_datatype) {
        Ok(format!(
            "{}::{fname}({})",
            g.ctx.ty_name(owner_id),
            cargs.join(", ")
        ))
    } else {
        Ok(format!("{fname}({})", cargs.join(", ")))
    }
}

fn rust_new_obj_or_array_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            args,
            ..
        } => {
            let Some(cid) = class_id else {
                return Ok("DafnyRef::null()".to_owned());
            };
            let cname = g.ctx.ty_name(*cid);
            if let Some(ctor) = ctor_id {
                let ctor_hir = g.ctx.cp.methods.get(ctor).copied();
                if ctor_hir.is_some_and(|m| m.is_ghost) {
                    return Ok(format!("DafnyRef::new({cname}::default())"));
                }
                let mname = g.ctx.method_name(*ctor);
                let cargs: Vec<String> =
                    exec_call_args(ctor_hir.map(|m| m.params.as_slice()), args)
                        .into_iter()
                        .map(|a| rust_expr(g, a))
                        .collect::<Result<_, _>>()?;
                let obj = g.ctx.fresh_tmp("_obj");
                let mut full_args = vec![format!("{obj}.clone()")];
                full_args.extend(cargs);
                Ok(format!(
                    "{{ let {obj} = DafnyRef::new({cname}::default()); {cname}::{mname}({}); {obj} }}",
                    full_args.join(", ")
                ))
            } else {
                Ok(format!("DafnyRef::new({cname}::default())"))
            }
        }
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => {
            if dims.is_empty() {
                match init.as_ref() {
                    None => Ok("DafnyRef::new(Vec::new())".to_owned()),
                    Some(e) => Ok(format!("DafnyRef::new({})", rust_expr(g, e)?)),
                }
            } else {
                let d0 = match dims.first() {
                    None => "0_i128".to_owned(),
                    Some(d) => rust_expr(g, d)?,
                };
                if let Some(e) = init {
                    let f_s = rust_expr(g, e)?;
                    Ok(format!(
                        "DafnyRef::new({{ let _n = usize::try_from({d0}).unwrap_or(0); let _f = {f_s}; (0.._n).map(|_i| _f(_i as i128)).collect::<Vec<_>>() }})"
                    ))
                } else {
                    let val = rust_default(g.ctx.cp, &g.ctx, elem_ty);
                    Ok(format!(
                        "DafnyRef::new(vec![{val}; usize::try_from({d0}).unwrap_or(0)])"
                    ))
                }
            }
        }
        _ => Err("internal error in rust_new_obj_or_array_expr".to_owned()),
    }
}

fn rust_index_and_member_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            let rs = rust_expr(g, receiver)?;
            let idx0 = match indices.first() {
                None => "0_i128".to_owned(),
                Some(i) => rust_expr(g, i)?,
            };
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!(
                    "{rs}.get(&({idx0})).expect(\"map key missing\").clone()"
                )),
                Ty::MultiSet(_) => Ok(format!("{rs}.count(&({idx0}))")),
                Ty::Array { .. } => {
                    let arr = g.ctx.fresh_tmp("_arr");
                    let idx = g.ctx.fresh_tmp("_idx");
                    Ok(format!(
                        "{{ let {arr} = {rs}; let {idx} = usize::try_from({idx0}).expect(\"index\"); let _elem = {arr}.borrow()[{idx}].clone(); _elem }}"
                    ))
                }
                _ => Ok(format!(
                    "{rs}[usize::try_from({idx0}).expect(\"index\")].clone()"
                )),
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rs = rust_expr(g, receiver)?;
            let is = rust_expr(g, index)?;
            let vs = rust_expr(g, value)?;
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("dafny_map_update({rs}, {is}, {vs})")),
                Ty::MultiSet(_) => Ok(format!("{rs}.update({is}, {vs})")),
                _ => Ok(format!("dafny_seq_update({rs}, {is}, {vs})")),
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let ss = match start.as_ref() {
                None => "0_i128".to_owned(),
                Some(s) => rust_expr(g, s)?,
            };
            let es = match end.as_ref() {
                None => "i128::MAX".to_owned(),
                Some(e) => rust_expr(g, e)?,
            };
            let r_s = rust_expr(g, receiver)?;
            if matches!(g.ctx.cp.unwrap_ty(&receiver.ty), Ty::Array { .. }) {
                let arr = g.ctx.fresh_tmp("_arr");
                let st = g.ctx.fresh_tmp("_st");
                let en = g.ctx.fresh_tmp("_en");
                Ok(format!(
                    "{{ let {arr} = {r_s}; let {st} = {ss}; let {en} = {es}; let _slice = dafny_seq_slice({arr}.borrow().as_slice(), {st}, {en}); _slice }}"
                ))
            } else {
                Ok(format!("dafny_seq_slice(&({r_s}), {ss}, {es})"))
            }
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = rust_expr(g, receiver)?;
            match member {
                MapMemberKind::Keys => Ok(format!("{rs}.keys().cloned().collect::<BTreeSet<_>>()")),
                MapMemberKind::Values => {
                    Ok(format!("{rs}.values().cloned().collect::<BTreeSet<_>>()"))
                }
                MapMemberKind::Items => Ok(format!("{rs}.into_iter().collect::<BTreeSet<_>>()")),
            }
        }
        TypedExprKind::RealFloor(inner) => {
            Ok(format!("({}.0.floor() as i128)", rust_expr(g, inner)?))
        }
        _ => Err("internal error in rust_index_and_member_expr".to_owned()),
    }
}

fn rust_match_expr(
    g: &mut RustGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
) -> Result<String, String> {
    let sc = rust_expr(g, scrutinee)?;
    let needs_unbox = cases
        .iter()
        .any(|c| pattern_has_boxed_subpat(g.ctx.cp, &c.pattern));
    if !needs_unbox {
        let mut arms = Vec::with_capacity(cases.len());
        for c in cases {
            g.ctx.register_pattern_aliases(&c.pattern);
            let p = rust_pattern(g, &c.pattern)?;
            let b = rust_expr(g, &c.body)?;
            arms.push(format!("{p} => {b}"));
        }
        return Ok(format!("match {sc} {{ {} }}", arms.join(", ")));
    }

    let sc_var = g.ctx.fresh_tmp("_me");
    let done_lbl = g.ctx.fresh_tmp("'_me");
    let saved = std::mem::replace(
        &mut g.ctx.writer,
        crate::common::CodeWriter::new("    ", 512),
    );
    let res = (|| -> Result<(), String> {
        g.ctx.line(&format!("let {sc_var} = {sc};"));
        g.ctx.line(&format!("{done_lbl}: {{"));
        g.ctx.indent();
        for c in cases {
            g.ctx.register_pattern_aliases(&c.pattern);
            emit_rust_pattern_guard(g, &sc_var, &c.pattern, &mut |g_inner| {
                let b = rust_expr(g_inner, &c.body)?;
                g_inner.ctx.line(&format!("break {done_lbl} ({b});"));
                Ok(())
            })?;
        }
        g.ctx.line("unreachable!(\"non-exhaustive match\")");
        g.ctx.dedent();
        g.ctx.line("}");
        Ok(())
    })();
    let body_writer = std::mem::replace(&mut g.ctx.writer, saved);
    res?;
    Ok(format!("{{ {} }}", body_writer.finish()))
}

fn rust_binary_parts(
    cp: &CompiledProgram<'_>,
    op: BinOp,
    ls: &str,
    lty_raw: &Ty,
    rs: &str,
    rty_raw: &Ty,
) -> Result<String, String> {
    let lty = cp.unwrap_ty(lty_raw);
    let rty = cp.unwrap_ty(rty_raw);
    match op {
        BinOp::Implies => Ok(format!("(!({ls}) || ({rs}))")),
        BinOp::Explies => Ok(format!("(({ls}) || !({rs}))")),
        BinOp::And => Ok(format!("(({ls}) && ({rs}))")),
        BinOp::Or => Ok(format!("(({ls}) || ({rs}))")),
        BinOp::Equiv | BinOp::Eq => Ok(format!("(({ls}) == ({rs}))")),
        BinOp::Neq => Ok(format!("(({ls}) != ({rs}))")),
        BinOp::Lt => match lty {
            Ty::Seq(_) => Ok(format!(
                "({ls}.len() < {rs}.len() && {rs}.starts_with(&{ls}))"
            )),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!(
                "({ls}.len() < {rs}.len() && {ls}.is_subset(&{rs}))"
            )),
            Ty::MultiSet(_) => Ok(format!("({ls}.is_proper_submultiset(&{rs}))")),
            _ => Ok(format!("(({ls}) < ({rs}))")),
        },
        BinOp::Le => match lty {
            Ty::Seq(_) => Ok(format!(
                "({ls}.len() <= {rs}.len() && {rs}.starts_with(&{ls}))"
            )),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("({ls}.is_subset(&{rs}))")),
            Ty::MultiSet(_) => Ok(format!("({ls}.is_submultiset(&{rs}))")),
            _ => Ok(format!("(({ls}) <= ({rs}))")),
        },
        BinOp::Gt => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!(
                "({ls}.len() > {rs}.len() && {ls}.is_superset(&{rs}))"
            )),
            Ty::MultiSet(_) => Ok(format!("({rs}.is_proper_submultiset(&{ls}))")),
            _ => Ok(format!("(({ls}) > ({rs}))")),
        },
        BinOp::Ge => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("({ls}.is_superset(&{rs}))")),
            Ty::MultiSet(_) => Ok(format!("({rs}.is_submultiset(&{ls}))")),
            _ => Ok(format!("(({ls}) >= ({rs}))")),
        },
        BinOp::Disjoint => Ok(format!("({ls}.is_disjoint(&{rs}))")),
        BinOp::In => match rty {
            Ty::Seq(_) | Ty::MultiSet(_) | Ty::Set(_) | Ty::ISet(_) => {
                Ok(format!("({rs}.contains(&({ls})))"))
            }
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("({rs}.contains_key(&({ls})))")),
            _ => Err("unsupported `in` right-hand type in Rust codegen".to_owned()),
        },
        BinOp::NotIn => match rty {
            Ty::Seq(_) | Ty::MultiSet(_) | Ty::Set(_) | Ty::ISet(_) => {
                Ok(format!("!({rs}.contains(&({ls})))"))
            }
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("!({rs}.contains_key(&({ls})))")),
            _ => Err("unsupported `!in` right-hand type in Rust codegen".to_owned()),
        },
        BinOp::Add => match lty {
            Ty::Seq(_) => Ok(format!("dafny_seq_concat({ls}, {rs})")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("dafny_set_union({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("({ls}.union(&{rs}))")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("dafny_map_union({ls}, {rs})")),
            _ => Ok(format!("(({ls}) + ({rs}))")),
        },
        BinOp::Sub => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("dafny_set_diff(&({ls}), &({rs}))")),
            Ty::MultiSet(_) => Ok(format!("({ls}.diff(&{rs}))")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("dafny_map_diff({ls}, {rs})")),
            _ => Ok(format!("(({ls}) - ({rs}))")),
        },
        BinOp::Mul => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("dafny_set_inter(&({ls}), &({rs}))")),
            Ty::MultiSet(_) => Ok(format!("({ls}.inter(&{rs}))")),
            _ => Ok(format!("(({ls}) * ({rs}))")),
        },
        BinOp::Div => match lty {
            Ty::Real => Ok(format!("(({ls}) / ({rs}))")),
            _ => Ok(format!("dafny_div({ls}, {rs})")),
        },
        BinOp::Mod => Ok(format!("dafny_mod({ls}, {rs})")),
        BinOp::ShiftLeft => Ok(format!("(({ls}) << ({rs}))")),
        BinOp::ShiftRight => Ok(format!("(({ls}) >> ({rs}))")),
        BinOp::BitAnd => Ok(format!("(({ls}) & ({rs}))")),
        BinOp::BitOr => Ok(format!("(({ls}) | ({rs}))")),
        BinOp::BitXor => Ok(format!("(({ls}) ^ ({rs}))")),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => Err(
            "decreases relation operator is not supported in executable Rust codegen".to_owned(),
        ),
    }
}

fn fmt_type_params_decl(tps: &[bayleaf_resolve::hir::TypeParamHir], bounds: &str) -> String {
    if tps.is_empty() {
        return String::new();
    }
    let ps: Vec<String> = tps
        .iter()
        .map(|tp| format!("{}{bounds}", sanitize_ident(&tp.name, RUST_RESERVED)))
        .collect();
    format!("<{}>", ps.join(", "))
}

fn fmt_type_params_use(tps: &[bayleaf_resolve::hir::TypeParamHir]) -> String {
    if tps.is_empty() {
        return String::new();
    }
    let ps: Vec<String> = tps
        .iter()
        .map(|tp| sanitize_ident(&tp.name, RUST_RESERVED))
        .collect();
    format!("<{}>", ps.join(", "))
}
