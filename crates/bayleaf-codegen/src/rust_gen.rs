use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeHir, FunctionHir, MethodHir, NewtypeHir, TraitHir, TypedAssignLhs,
    TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
    TypedWitness, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::{BinOp, CompKind, ForDir, QuantKind, UnOp};

use crate::CodegenOptions;
use crate::dast::{
    BinderDomain, CompiledProgram, arrow_depth, binder_type_constraints, choose_grounding_ctor,
    collect_class_traits, collect_conjuncts, collect_ghost_locals, compiled_tuple_indices,
    disambiguate_top, dt_ctor_display_name, escape_char_lit, escape_string_lit,
    extract_binder_domain, func_is_compiled, is_compiled_noop, is_erasable_wrapper_dt,
    is_ghost_lhs, is_ghost_stmt, is_instance_ref_const, method_is_compiled, qual_type_name,
    quantifier_domain_parts, sanitize_ident, should_emit_top_const, stmts_have_tail_self_call,
    tail_call_rewrite_args, tail_fn_assign_call, unwrap_single_assign,
};

const RUST_RESERVED: &[&str] = &[
    "as",
    "break",
    "const",
    "continue",
    "crate",
    "else",
    "enum",
    "extern",
    "false",
    "fn",
    "for",
    "if",
    "impl",
    "in",
    "let",
    "loop",
    "match",
    "mod",
    "move",
    "mut",
    "pub",
    "ref",
    "return",
    "self",
    "Self",
    "static",
    "struct",
    "super",
    "trait",
    "true",
    "type",
    "unsafe",
    "use",
    "where",
    "while",
    "async",
    "await",
    "dyn",
    "abstract",
    "become",
    "box",
    "do",
    "final",
    "macro",
    "override",
    "priv",
    "typeof",
    "unsized",
    "virtual",
    "yield",
    "try",
    "gen",
    "Option",
    "Result",
    "Some",
    "None",
    "Ok",
    "Err",
    "String",
    "Vec",
    "Box",
    "DafnyPrint",
    "DafnyRef",
    "DafnyReal",
    "DafnyFn",
    "DafnyClassName",
    "dafny_div",
    "dafny_mod",
];

#[derive(Clone)]
struct RustTailTarget {
    id: DefId,
    ret_ids: Vec<LocalId>,
    param_names: Vec<String>,
}

struct RustCtx<'a> {
    cp: &'a CompiledProgram<'a>,
    type_names: HashMap<DefId, String>,
    fn_names: HashMap<DefId, String>,
    method_names: HashMap<DefId, String>,
    const_names: HashMap<DefId, String>,
    locals: HashMap<LocalId, String>,
    ghost_locals: HashSet<LocalId>,
    type_param_defaults: HashMap<u32, String>,
    in_scope_type_params: HashSet<String>,
    this_override: Option<String>,
    tail_target: Option<RustTailTarget>,
    loop_labels: Vec<String>,
    pending_loop_label: Option<String>,
    loop_label_counter: usize,
    out: String,
    indent: usize,
}

impl<'a> RustCtx<'a> {
    fn new(cp: &'a CompiledProgram<'a>) -> Self {
        let mut type_names = HashMap::new();
        for d in &cp.program.datatypes {
            let full = qual_type_name(&d.module_path, &d.name);
            type_names.insert(d.id, unique_name(&full, d.id, RUST_RESERVED));
        }
        for c in &cp.program.classes {
            let full = qual_type_name(&c.module_path, &c.name);
            type_names.insert(c.id, unique_name(&full, c.id, RUST_RESERVED));
        }
        for t in &cp.program.traits {
            let full = qual_type_name(&t.module_path, &t.name);
            type_names.insert(t.id, unique_name(&full, t.id, RUST_RESERVED));
        }
        for n in &cp.program.newtypes {
            let full = qual_type_name(&n.module_path, &n.name);
            type_names.insert(n.id, unique_name(&full, n.id, RUST_RESERVED));
        }

        let mut used_top = HashSet::new();
        let mut fn_names = HashMap::new();
        for f in &cp.program.functions {
            let base = if f.enclosing_datatype.is_some() {
                f.name.clone()
            } else {
                f.full_name.clone()
            };
            let mut clean = sanitize_ident(&base, RUST_RESERVED);
            if f.enclosing_datatype.is_none() && func_is_compiled(f) {
                clean = disambiguate_top(&mut used_top, clean, f.id);
            }
            fn_names.insert(f.id, clean);
        }

        let mut method_names = HashMap::new();
        for m in &cp.program.methods {
            let base = if m.enclosing_datatype.is_some() {
                m.name.clone()
            } else {
                m.full_name.clone()
            };
            let mut clean = if base == "Main" {
                "dafny_Main".to_owned()
            } else {
                sanitize_ident(&base, RUST_RESERVED)
            };
            if m.enclosing_datatype.is_none() && method_is_compiled(m) {
                clean = disambiguate_top(&mut used_top, clean, m.id);
            }
            method_names.insert(m.id, clean);
        }

        let mut const_names = HashMap::new();
        for c in &cp.program.consts {
            let mut clean = unique_name(&c.name, c.id, RUST_RESERVED);
            if should_emit_top_const(cp, c) {
                clean = disambiguate_top(&mut used_top, clean, c.id);
            }
            const_names.insert(c.id, clean);
        }

        Self {
            cp,
            type_names,
            fn_names,
            method_names,
            const_names,
            locals: HashMap::new(),
            ghost_locals: HashSet::new(),
            type_param_defaults: HashMap::new(),
            in_scope_type_params: HashSet::new(),
            this_override: None,
            tail_target: None,
            loop_labels: Vec::new(),
            pending_loop_label: None,
            loop_label_counter: 0,
            out: String::with_capacity(8192),
            indent: 0,
        }
    }

    fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn local_name(&mut self, var: &VarDeclHir) -> String {
        if let Some(existing) = self.locals.get(&var.id) {
            return existing.clone();
        }
        let clean = format!("{}_{}", sanitize_ident(&var.name, RUST_RESERVED), var.id.0);
        self.locals.insert(var.id, clean.clone());
        clean
    }

    fn lookup_local(&self, id: LocalId, fallback: &str) -> String {
        self.locals
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("{}_{}", sanitize_ident(fallback, RUST_RESERVED), id.0))
    }

    fn ty_name(&self, id: DefId) -> String {
        self.type_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("DafnyType_{}", id.0))
    }

    fn fn_name(&self, id: DefId) -> String {
        self.fn_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("dafny_fn_{}", id.0))
    }

    fn method_name(&self, id: DefId) -> String {
        self.method_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("dafny_method_{}", id.0))
    }

    fn const_name(&self, id: DefId) -> String {
        self.const_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("dafny_const_{}", id.0))
    }
}

fn unique_name(raw: &str, id: DefId, reserved: &[&str]) -> String {
    let base = sanitize_ident(raw, reserved);
    let _ = id;
    base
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
    fn fmt_dafny_raw(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.fmt_dafny(f)
    }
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
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "'{self}'") }
    fn fmt_dafny_raw(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{self}") }
    fn dafny_is_char() -> bool { true }
}
impl<T: DafnyPrint> DafnyPrint for Vec<T> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if T::dafny_is_char() {
            for item in self { item.fmt_dafny_raw(f)?; }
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
impl<T: DafnyPrint> DafnyPrint for Box<T> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { (**self).fmt_dafny(f) }
}
impl<A: DafnyPrint> DafnyPrint for (A,) {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt_dafny(f)
    }
}
macro_rules! impl_dafny_print_tuple {
    ($($idx:tt : $T:ident),+) => {
        impl<$($T: DafnyPrint),+> DafnyPrint for ($($T,)+) {
            fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "(")?;
                let mut _first = true;
                $(
                    if !_first { write!(f, ", ")?; }
                    _first = false;
                    self.$idx.fmt_dafny(f)?;
                )+
                write!(f, ")")
            }
        }
    };
}
impl_dafny_print_tuple!(0: A, 1: B);
impl_dafny_print_tuple!(0: A, 1: B, 2: C);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I, 9: J);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I, 9: J, 10: K);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I, 9: J, 10: K, 11: L);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I, 9: J, 10: K, 11: L, 12: M);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I, 9: J, 10: K, 11: L, 12: M, 13: N);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I, 9: J, 10: K, 11: L, 12: M, 13: N, 14: O);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I, 9: J, 10: K, 11: L, 12: M, 13: N, 14: O, 15: P);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I, 9: J, 10: K, 11: L, 12: M, 13: N, 14: O, 15: P, 16: Q);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I, 9: J, 10: K, 11: L, 12: M, 13: N, 14: O, 15: P, 16: Q, 17: R);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I, 9: J, 10: K, 11: L, 12: M, 13: N, 14: O, 15: P, 16: Q, 17: R, 18: S);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I, 9: J, 10: K, 11: L, 12: M, 13: N, 14: O, 15: P, 16: Q, 17: R, 18: S, 19: T);
impl_dafny_print_tuple!(0: A, 1: B, 2: C, 3: D, 4: E, 5: F, 6: G, 7: H, 8: I, 9: J, 10: K, 11: L, 12: M, 13: N, 14: O, 15: P, 16: Q, 17: R, 18: S, 19: T, 20: U);

struct DafnyFmt<'a, T: DafnyPrint>(&'a T);
impl<'a, T: DafnyPrint> fmt::Display for DafnyFmt<'a, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { self.0.fmt_dafny(f) }
}

#[derive(Clone, Copy, Debug, Default)]
struct DafnyReal(f64);
impl PartialEq for DafnyReal {
    fn eq(&self, other: &Self) -> bool { self.0 == other.0 }
}
impl Eq for DafnyReal {}
impl PartialOrd for DafnyReal {
    fn partial_cmp(&self, other: &Self) -> std::option::Option<Ordering> { std::option::Option::Some(self.cmp(other)) }
}
impl Ord for DafnyReal {
    fn cmp(&self, other: &Self) -> Ordering { self.0.total_cmp(&other.0) }
}
impl Add for DafnyReal { type Output = Self; fn add(self, r: Self) -> Self { Self(self.0 + r.0) } }
impl Sub for DafnyReal { type Output = Self; fn sub(self, r: Self) -> Self { Self(self.0 - r.0) } }
impl Mul for DafnyReal { type Output = Self; fn mul(self, r: Self) -> Self { Self(self.0 * r.0) } }
impl Div for DafnyReal { type Output = Self; fn div(self, r: Self) -> Self { Self(self.0 / r.0) } }
impl Rem for DafnyReal { type Output = Self; fn rem(self, r: Self) -> Self { Self(self.0 % r.0) } }
impl std::ops::Neg for DafnyReal { type Output = Self; fn neg(self) -> Self { Self(-self.0) } }
impl DafnyPrint for DafnyReal {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.fract() == 0.0 { write!(f, "{:.1}", self.0) } else { write!(f, "{}", self.0) }
    }
}

trait DafnyClassName {
    fn dafny_class_name() -> &'static str { "<object>" }
}
impl<T> DafnyClassName for Vec<T> {
    fn dafny_class_name() -> &'static str { "<array>" }
}
impl DafnyClassName for () {}

#[derive(Clone, Debug)]
struct DafnyRef<T>(std::option::Option<Rc<RefCell<T>>>);
impl<T> Default for DafnyRef<T> {
    fn default() -> Self { Self(std::option::Option::None) }
}
impl<T> DafnyRef<T> {
    fn null() -> Self { Self(std::option::Option::None) }
    fn new(v: T) -> Self { Self(std::option::Option::Some(Rc::new(RefCell::new(v)))) }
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
    fn partial_cmp(&self, other: &Self) -> std::option::Option<Ordering> { std::option::Option::Some(self.cmp(other)) }
}
impl<T> Ord for DafnyRef<T> {
    fn cmp(&self, other: &Self) -> Ordering { self.ptr_addr().cmp(&other.ptr_addr()) }
}
impl<T: DafnyClassName> DafnyPrint for DafnyRef<T> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_null() { write!(f, "null") } else { write!(f, "{}", T::dafny_class_name()) }
    }
}

struct DafnyFn<F: ?Sized>(Rc<F>);
impl<F: ?Sized> Clone for DafnyFn<F> {
    fn clone(&self) -> Self { Self(Rc::clone(&self.0)) }
}
impl<F: ?Sized> std::ops::Deref for DafnyFn<F> {
    type Target = F;
    fn deref(&self) -> &Self::Target { &self.0 }
}
impl<F: ?Sized> fmt::Debug for DafnyFn<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "DafnyFn({:p})", Rc::as_ptr(&self.0) as *const ())
    }
}
impl<F: ?Sized> PartialEq for DafnyFn<F> {
    fn eq(&self, other: &Self) -> bool {
        (Rc::as_ptr(&self.0) as *const () as usize)
            == (Rc::as_ptr(&other.0) as *const () as usize)
    }
}
impl<F: ?Sized> Eq for DafnyFn<F> {}
impl<F: ?Sized> PartialOrd for DafnyFn<F> {
    fn partial_cmp(&self, other: &Self) -> std::option::Option<Ordering> {
        std::option::Option::Some(self.cmp(other))
    }
}
impl<F: ?Sized> Ord for DafnyFn<F> {
    fn cmp(&self, other: &Self) -> Ordering {
        (Rc::as_ptr(&self.0) as *const () as usize)
            .cmp(&(Rc::as_ptr(&other.0) as *const () as usize))
    }
}
impl<F: ?Sized> DafnyPrint for DafnyFn<F> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "<function>") }
}
impl<R: Default + 'static> Default for DafnyFn<dyn Fn() -> R> {
    fn default() -> Self { Self(Rc::new(|| R::default())) }
}
macro_rules! impl_dafny_fn_default {
    ($($A:ident),+) => {
        impl<$($A: 'static,)+ R: Default + 'static> Default for DafnyFn<dyn Fn($($A),+) -> R> {
            fn default() -> Self { Self(Rc::new(|$(_: $A),+| R::default())) }
        }
    };
}
impl_dafny_fn_default!(A0);
impl_dafny_fn_default!(A0, A1);
impl_dafny_fn_default!(A0, A1, A2);
impl_dafny_fn_default!(A0, A1, A2, A3);
impl_dafny_fn_default!(A0, A1, A2, A3, A4);
impl_dafny_fn_default!(A0, A1, A2, A3, A4, A5);

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct DafnyMultiSet<T: Ord + Clone>(BTreeMap<T, i128>);
impl<T: Ord + Clone> DafnyMultiSet<T> {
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
    fn union(&self, other: &Self) -> Self {
        let mut m = self.0.clone();
        for (k, v) in &other.0 { *m.entry(k.clone()).or_insert(0) += v; }
        Self(m)
    }
    fn inter(&self, other: &Self) -> Self {
        let mut m = BTreeMap::new();
        for (k, &v) in &self.0 {
            let ov = other.count(k);
            let mn = v.min(ov);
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
    fn is_subset(&self, other: &Self) -> bool {
        self.0.iter().all(|(k, &cnt)| cnt <= other.count(k))
    }
    fn is_superset(&self, other: &Self) -> bool {
        other.is_subset(self)
    }
    fn is_disjoint(&self, other: &Self) -> bool {
        self.0.iter().all(|(k, &cnt)| cnt == 0 || other.count(k) == 0)
    }
    fn update(&self, k: T, cnt: i128) -> Self {
        let mut m = self.0.clone();
        if cnt > 0 { m.insert(k, cnt); } else { m.remove(&k); }
        Self(m)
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

fn dafny_div(a: i128, b: i128) -> i128 {
    a.div_euclid(b)
}

fn dafny_mod(a: i128, b: i128) -> i128 {
    a.rem_euclid(b)
}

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
    let mut ctx = RustCtx::new(cp);
    ctx.out.push_str(RUST_PRELUDE);
    ctx.out.push('\n');

    for dt in &cp.program.datatypes {
        emit_datatype(&mut ctx, dt);
    }
    for tr in &cp.program.traits {
        emit_trait(&mut ctx, tr);
    }
    for nt in &cp.program.newtypes {
        emit_newtype(&mut ctx, nt);
    }
    for cls in &cp.program.classes {
        emit_class(&mut ctx, cls);
    }
    for c in &cp.program.consts {
        if should_emit_top_const(cp, c) {
            emit_const(&mut ctx, c);
        }
    }
    for f in &cp.program.functions {
        if f.enclosing_datatype.is_none() && func_is_compiled(f) {
            emit_function(&mut ctx, f, false);
        }
    }
    for m in &cp.program.methods {
        if m.enclosing_datatype.is_none() && method_is_compiled(m) {
            emit_method(&mut ctx, m, false);
        }
    }

    emit_rust_entry(&mut ctx, opts);
    Ok(ctx.out)
}

fn emit_rust_entry(ctx: &mut RustCtx<'_>, opts: &CodegenOptions) {
    if opts.test_mode {
        ctx.line("fn main() {");
        ctx.indent += 1;
        ctx.line("let mut passed = 0_usize;");
        ctx.line("let mut failed = 0_usize;");
        for tm in ctx.cp.test_methods.clone() {
            let fn_ident = ctx.method_name(tm.id);
            let label = escape_string_lit(&tm.full_name, true);
            ctx.line(&format!(
                "match std::panic::catch_unwind(|| {fn_ident}()) {{"
            ));
            ctx.indent += 1;
            ctx.line(&format!(
                "Ok(_) => {{ println!(\"PASS {label}\"); passed += 1; }}"
            ));
            ctx.line(&format!(
                "Err(_) => {{ println!(\"FAIL {label}\"); failed += 1; }}"
            ));
            ctx.indent -= 1;
            ctx.line("}");
        }
        ctx.line("println!(\"Test summary: {passed} passed, {failed} failed\");");
        ctx.line("if failed > 0 { std::process::exit(1); }");
        ctx.indent -= 1;
        ctx.line("}");
        return;
    }

    ctx.line("fn main() {");
    ctx.indent += 1;
    if let Some(main_m) = ctx.cp.main_method {
        let m_ident = ctx.method_name(main_m.id);
        let arg = if main_m.params.iter().any(|p| !p.is_ghost) {
            "std::env::args().map(|s| s.chars().collect::<Vec<char>>()).collect::<Vec<Vec<char>>>()"
        } else {
            ""
        };
        ctx.line(&format!("{m_ident}({arg});"));
    }
    ctx.indent -= 1;
    ctx.line("}");
}

fn emit_datatype(ctx: &mut RustCtx<'_>, dt: &DatatypeHir) {
    let name = ctx.ty_name(dt.id);
    let tp_decl = fmt_type_params_decl(&dt.type_params, "");
    let tp_use = fmt_type_params_use(&dt.type_params);
    let unused_tp = has_unused_dt_type_param(ctx.cp, dt);
    ctx.line("#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]");
    ctx.line(&format!("enum {name}{tp_decl} {{"));
    ctx.indent += 1;
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
        let non_ghost: Vec<&bayleaf_resolve::hir::DatatypeFieldHir> =
            ctor.params.iter().filter(|p| !p.is_ghost).collect();
        if non_ghost.is_empty() {
            ctx.line(&format!("{cname},"));
        } else {
            let fields: Vec<String> = non_ghost
                .iter()
                .map(|p| {
                    let raw_fty = rust_ty(ctx, &p.ty);
                    let fty = if is_boxed_dt_field(ctx.cp, &p.ty) {
                        format!("Box<{raw_fty}>")
                    } else {
                        raw_fty
                    };
                    format!("{}: {fty}", sanitize_ident(&p.name, RUST_RESERVED))
                })
                .collect();
            ctx.line(&format!("{cname} {{ {} }},", fields.join(", ")));
        }
    }
    if unused_tp && let Some(pt) = phantom_tuple_ty(&dt.type_params) {
        ctx.line(&format!(
            "_Phantom(std::marker::PhantomData<fn() -> {pt}>),"
        ));
    }
    ctx.indent -= 1;
    ctx.line("}");

    let impl_bounds = fmt_type_params_decl(&dt.type_params, ": DafnyPrint");
    ctx.line(&format!(
        "impl{impl_bounds} DafnyPrint for {name}{tp_use} {{"
    ));
    ctx.indent += 1;
    ctx.line("fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {");
    ctx.indent += 1;
    ctx.line("match self {");
    ctx.indent += 1;
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
        let non_ghost: Vec<String> = ctor
            .params
            .iter()
            .filter(|p| !p.is_ghost)
            .map(|p| sanitize_ident(&p.name, RUST_RESERVED))
            .collect();
        let raw_cname = escape_string_lit(&dt_ctor_display_name(dt, &ctor.name), true);
        if non_ghost.is_empty() {
            ctx.line(&format!("Self::{cname} => write!(f, \"{raw_cname}\"),"));
        } else if dt.is_codatatype {
            ctx.line(&format!(
                "Self::{cname} {{ .. }} => write!(f, \"{raw_cname}\"),"
            ));
        } else if is_erasable_wrapper_dt(ctx.cp, dt) {
            let pat = non_ghost.join(", ");
            ctx.line(&format!(
                "Self::{cname} {{ {pat} }} => {}.fmt_dafny(f),",
                non_ghost[0]
            ));
        } else {
            let pat = non_ghost.join(", ");
            ctx.line(&format!("Self::{cname} {{ {pat} }} => {{"));
            ctx.indent += 1;
            ctx.line(&format!("write!(f, \"{raw_cname}(\")?;"));
            for (idx, field) in non_ghost.iter().enumerate() {
                if idx > 0 {
                    ctx.line("write!(f, \", \")?;");
                }
                ctx.line(&format!("{field}.fmt_dafny(f)?;"));
            }
            ctx.line("write!(f, \")\")");
            ctx.indent -= 1;
            ctx.line("}");
        }
    }
    if unused_tp {
        ctx.line("Self::_Phantom(_) => Ok(()),");
    }
    ctx.indent -= 1;
    ctx.line("}");
    ctx.indent -= 1;
    ctx.line("}");
    ctx.indent -= 1;
    ctx.line("}");
    emit_datatype_default(ctx, dt, &name, &tp_use);
    emit_datatype_impl(ctx, dt, &name, &tp_use);
    ctx.out.push('\n');
}

fn emit_datatype_impl(ctx: &mut RustCtx<'_>, dt: &DatatypeHir, name: &str, tp_use: &str) {
    let inst_consts: Vec<&ConstHir> = ctx
        .cp
        .program
        .consts
        .iter()
        .filter(|c| {
            !c.is_ghost
                && !c.is_static
                && c.enclosing_type == Some(dt.id)
                && is_instance_ref_const(ctx.cp, c.id).is_some()
        })
        .collect();
    let funcs: Vec<&FunctionHir> = dt
        .functions
        .iter()
        .filter_map(|id| ctx.cp.functions.get(id).copied())
        .filter(|f| func_is_compiled(f))
        .collect();
    let methods: Vec<&MethodHir> = dt
        .methods
        .iter()
        .filter_map(|id| ctx.cp.methods.get(id).copied())
        .filter(|m| method_is_compiled(m))
        .collect();
    if funcs.is_empty() && methods.is_empty() && inst_consts.is_empty() {
        return;
    }
    let prev_tps = ctx.in_scope_type_params.clone();
    for tp in &dt.type_params {
        ctx.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }
    let member_bounds = fmt_type_params_decl(
        &dt.type_params,
        ": Clone + Ord + Default + DafnyPrint + 'static",
    );
    ctx.line(&format!("impl{member_bounds} {name}{tp_use} {{"));
    ctx.indent += 1;
    for c in inst_consts {
        let fname = sanitize_ident(&c.name, RUST_RESERVED);
        let cty = rust_ty(ctx, &c.ty);
        let val = if let Some(e) = &c.init {
            rust_expr(ctx, e)
        } else {
            rust_default(ctx, &c.ty)
        };
        ctx.line(&format!("fn {fname}(&self) -> {cty} {{ {val} }}"));
    }
    for f in funcs {
        emit_function(ctx, f, true);
    }
    for m in methods {
        emit_method(ctx, m, true);
    }
    ctx.indent -= 1;
    ctx.line("}");
    ctx.in_scope_type_params = prev_tps;
}

fn emit_datatype_default(ctx: &mut RustCtx<'_>, dt: &DatatypeHir, name: &str, tp_use: &str) {
    let default_bounds = fmt_type_params_decl(&dt.type_params, ": Default");
    ctx.line(&format!(
        "impl{default_bounds} Default for {name}{tp_use} {{"
    ));
    ctx.indent += 1;
    ctx.line("fn default() -> Self {");
    ctx.indent += 1;
    let chosen = choose_grounding_ctor(ctx.cp, dt);
    if let Some(ctor) = chosen {
        let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
        let non_ghost: Vec<&bayleaf_resolve::hir::DatatypeFieldHir> =
            ctor.params.iter().filter(|p| !p.is_ghost).collect();
        if non_ghost.is_empty() {
            ctx.line(&format!("Self::{cname}"));
        } else {
            let fields: Vec<String> = non_ghost
                .iter()
                .map(|p| {
                    let fname = sanitize_ident(&p.name, RUST_RESERVED);
                    let def = rust_default(ctx, &p.ty);
                    let val = if is_boxed_dt_field(ctx.cp, &p.ty) {
                        format!("Box::new({def})")
                    } else {
                        def
                    };
                    format!("{fname}: {val}")
                })
                .collect();
            ctx.line(&format!("Self::{cname} {{ {} }}", fields.join(", ")));
        }
    } else {
        ctx.line("panic!(\"no finite default value for recursive datatype\")");
    }
    ctx.indent -= 1;
    ctx.line("}");
    ctx.indent -= 1;
    ctx.line("}");
}

fn emit_trait(ctx: &mut RustCtx<'_>, tr: &TraitHir) {
    let name = ctx.ty_name(tr.id);
    emit_static_namespace_struct(ctx, &name, &tr.functions, &tr.methods, None);
}

fn emit_newtype(ctx: &mut RustCtx<'_>, nt: &NewtypeHir) {
    let name = ctx.ty_name(nt.id);
    let base_ty = rust_ty(ctx, &nt.base);
    emit_static_namespace_struct(ctx, &name, &nt.functions, &nt.methods, Some(&base_ty));
}

fn emit_static_namespace_struct(
    ctx: &mut RustCtx<'_>,
    name: &str,
    function_ids: &[DefId],
    method_ids: &[DefId],
    newtype_base_ty: Option<&str>,
) {
    ctx.line(&format!("struct {name};"));
    let funcs: Vec<&FunctionHir> = function_ids
        .iter()
        .filter_map(|id| ctx.cp.functions.get(id).copied())
        .filter(|f| (f.is_static || newtype_base_ty.is_some()) && func_is_compiled(f))
        .collect();
    let methods: Vec<&MethodHir> = method_ids
        .iter()
        .filter_map(|id| ctx.cp.methods.get(id).copied())
        .filter(|m| {
            (m.is_static || newtype_base_ty.is_some()) && method_is_compiled(m) && m.body.is_some()
        })
        .collect();
    if !funcs.is_empty() || !methods.is_empty() {
        ctx.line(&format!("impl {name} {{"));
        ctx.indent += 1;
        for f in funcs {
            let nt_self = if f.is_static { None } else { newtype_base_ty };
            emit_function_ex(ctx, f, true, nt_self);
        }
        for m in methods {
            let nt_self = if m.is_static { None } else { newtype_base_ty };
            emit_method_ex(ctx, m, true, nt_self);
        }
        ctx.indent -= 1;
        ctx.line("}");
    }
    ctx.out.push('\n');
}

fn emit_class_default(
    ctx: &mut RustCtx<'_>,
    cls: &ClassHir,
    fields: &[(String, Ty)],
    inst_consts: &[&ConstHir],
    name: &str,
    tp_use: &str,
) {
    let def_bounds = fmt_type_params_decl(&cls.type_params, ": Default");
    ctx.line(&format!("impl{def_bounds} Default for {name}{tp_use} {{"));
    ctx.indent += 1;
    ctx.line("fn default() -> Self {");
    ctx.indent += 1;
    ctx.line("Self {");
    ctx.indent += 1;
    for (fname, fty) in fields {
        let fdef = rust_default(ctx, fty);
        ctx.line(&format!("{fname}: {fdef},"));
    }
    for c in inst_consts {
        let fname = sanitize_ident(&c.name, RUST_RESERVED);
        let val = if let Some(e) = &c.init {
            rust_expr(ctx, e)
        } else {
            rust_default(ctx, &c.ty)
        };
        ctx.line(&format!("{fname}: {val},"));
    }
    if !cls.type_params.is_empty() {
        ctx.line("_phantom: std::marker::PhantomData,");
    }
    ctx.indent -= 1;
    ctx.line("}");
    ctx.indent -= 1;
    ctx.line("}");
    ctx.indent -= 1;
    ctx.line("}");
}

fn emit_class(ctx: &mut RustCtx<'_>, cls: &ClassHir) {
    let name = ctx.ty_name(cls.id);
    let traits = collect_class_traits(ctx.cp, cls);
    let tp_decl = fmt_type_params_decl(&cls.type_params, ": Default");
    let tp_use = fmt_type_params_use(&cls.type_params);
    let mut seen_fields = HashSet::new();
    let mut fields: Vec<(String, Ty)> = Vec::new();
    for fld in cls
        .fields
        .iter()
        .chain(traits.iter().flat_map(|t| t.fields.iter()))
    {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, RUST_RESERVED);
            if seen_fields.insert(fname.clone()) {
                fields.push((fname, fld.ty.clone()));
            }
        }
    }
    let owner_ids: Vec<DefId> = std::iter::once(cls.id)
        .chain(traits.iter().map(|t| t.id))
        .collect();
    let mut inst_consts: Vec<&ConstHir> = Vec::new();
    for oid in owner_ids {
        for c in &ctx.cp.program.consts {
            if !c.is_ghost && !c.is_static && c.enclosing_type == Some(oid) {
                let fname = sanitize_ident(&c.name, RUST_RESERVED);
                if seen_fields.insert(fname) {
                    inst_consts.push(c);
                }
            }
        }
    }
    let has_const_init = inst_consts.iter().any(|c| c.init.is_some());
    ctx.line(if has_const_init {
        "#[derive(Clone, Debug)]"
    } else {
        "#[derive(Clone, Debug, Default)]"
    });
    ctx.line(&format!("struct {name}{tp_decl} {{"));
    ctx.indent += 1;
    for (fname, raw_ty) in &fields {
        let fty = rust_ty(ctx, raw_ty);
        ctx.line(&format!("pub {fname}: {fty},"));
    }
    for c in &inst_consts {
        let fname = sanitize_ident(&c.name, RUST_RESERVED);
        let fty = rust_ty(ctx, &c.ty);
        ctx.line(&format!("pub {fname}: {fty},"));
    }
    if let Some(pt) = phantom_tuple_ty(&cls.type_params) {
        ctx.line(&format!(
            "pub _phantom: std::marker::PhantomData<fn() -> {pt}>,"
        ));
    }
    ctx.indent -= 1;
    ctx.line("}");
    if has_const_init {
        emit_class_default(ctx, cls, &fields, &inst_consts, &name, &tp_use);
    }
    let display_cls = if cls.module_path.is_empty() {
        format!("_module.{}", cls.name)
    } else {
        format!("{}.{}", cls.module_path.join("."), cls.name)
    };
    let display_esc = escape_string_lit(&display_cls, true);
    ctx.line(&format!(
        "impl{tp_decl} DafnyClassName for {name}{tp_use} {{ fn dafny_class_name() -> &'static str {{ \"{display_esc}\" }} }}"
    ));
    emit_class_impl(ctx, cls, &traits, &name, &tp_use);
    ctx.out.push('\n');
}

fn emit_class_impl(
    ctx: &mut RustCtx<'_>,
    cls: &ClassHir,
    traits: &[&TraitHir],
    name: &str,
    tp_use: &str,
) {
    let mut seen_fns = HashSet::new();
    let mut funcs: Vec<&FunctionHir> = Vec::new();
    for fid in &cls.functions {
        if let Some(f) = ctx.cp.functions.get(fid).copied()
            && func_is_compiled(f)
        {
            seen_fns.insert(ctx.fn_name(*fid));
            funcs.push(f);
        }
    }
    for tr in traits {
        for fid in &tr.functions {
            if let Some(f) = ctx.cp.functions.get(fid).copied()
                && !f.is_static
                && func_is_compiled(f)
                && seen_fns.insert(ctx.fn_name(*fid))
            {
                funcs.push(f);
            }
        }
    }
    let mut seen_methods = HashSet::new();
    let mut methods: Vec<&MethodHir> = Vec::new();
    for mid in &cls.methods {
        if let Some(m) = ctx.cp.methods.get(mid).copied()
            && method_is_compiled(m)
        {
            seen_methods.insert(ctx.method_name(*mid));
            methods.push(m);
        }
    }
    for tr in traits {
        for mid in &tr.methods {
            if let Some(m) = ctx.cp.methods.get(mid).copied()
                && !m.is_static
                && method_is_compiled(m)
                && m.body.is_some()
                && seen_methods.insert(ctx.method_name(*mid))
            {
                methods.push(m);
            }
        }
    }
    if funcs.is_empty() && methods.is_empty() {
        return;
    }
    let prev_tps = ctx.in_scope_type_params.clone();
    for tp in &cls.type_params {
        ctx.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }
    let impl_bounds = fmt_type_params_decl(
        &cls.type_params,
        ": Clone + Ord + Default + DafnyPrint + 'static",
    );
    ctx.line(&format!("impl{impl_bounds} {name}{tp_use} {{"));
    ctx.indent += 1;
    for f in funcs {
        emit_function(ctx, f, true);
    }
    for m in methods {
        emit_method(ctx, m, true);
    }
    ctx.indent -= 1;
    ctx.line("}");
    ctx.in_scope_type_params = prev_tps;
}

fn emit_const(ctx: &mut RustCtx<'_>, c: &ConstHir) {
    let name = ctx.const_name(c.id);
    let ty = rust_ty(ctx, &c.ty);
    let expr_s = match &c.init {
        Some(init) => rust_expr(ctx, init),
        None => rust_default(ctx, &c.ty),
    };
    ctx.line(&format!("fn {name}() -> {ty} {{ {expr_s} }}"));
}

fn emit_function(ctx: &mut RustCtx<'_>, f: &FunctionHir, in_impl: bool) {
    emit_function_ex(ctx, f, in_impl, None);
}

fn emit_function_ex(
    ctx: &mut RustCtx<'_>,
    f: &FunctionHir,
    in_impl: bool,
    newtype_base_ty: Option<&str>,
) {
    ctx.locals.clear();
    let prev_td = std::mem::take(&mut ctx.type_param_defaults);
    let prev_this = ctx.this_override.take();
    let prev_tail = ctx.tail_target.take();
    ctx.ghost_locals = f.by_method.as_deref().map_or_else(HashSet::new, |stmts| {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        collect_ghost_locals(&f.params, &rets, stmts)
    });
    let prev_tps = ctx.in_scope_type_params.clone();
    for tp in &f.type_params {
        ctx.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }
    let fn_name = ctx.fn_name(f.id);
    let tp_decl = fmt_type_params_decl(
        &f.type_params,
        ": Clone + Ord + Default + DafnyPrint + 'static",
    );
    let mut params = Vec::new();
    if let Some(base_ty) = newtype_base_ty {
        params.push(format!("_this: {base_ty}"));
        ctx.this_override = Some("_this.clone()".to_owned());
    } else if in_impl && !f.is_static {
        params.push("&self".to_owned());
    }
    for tp in &f.type_params {
        if tp.is_auto_init {
            let td = format!("_td_{}", tp.id);
            let tp_ty = sanitize_ident(&tp.name, RUST_RESERVED);
            ctx.type_param_defaults
                .insert(tp.id, format!("{td}.clone()"));
            params.push(format!("{td}: {tp_ty}"));
        }
    }
    let mut param_names = Vec::new();
    for p in &f.params {
        if !p.is_ghost {
            let pname = ctx.local_name(p);
            let pty = rust_ty(ctx, &p.ty);
            param_names.push(pname.clone());
            params.push(format!("{pname}: {pty}"));
        }
    }
    let ret_ty = rust_ty(ctx, &f.return_ty);
    ctx.line(&format!(
        "fn {fn_name}{tp_decl}({}) -> {ret_ty} {{",
        params.join(", ")
    ));
    ctx.indent += 1;
    emit_function_body(ctx, f, in_impl, &param_names, &ret_ty);
    ctx.indent -= 1;
    ctx.line("}");
    ctx.out.push('\n');
    ctx.in_scope_type_params = prev_tps;
    ctx.type_param_defaults = prev_td;
    ctx.this_override = prev_this;
    ctx.tail_target = prev_tail;
}

fn emit_function_body(
    ctx: &mut RustCtx<'_>,
    f: &FunctionHir,
    in_impl: bool,
    param_names: &[String],
    ret_ty: &str,
) {
    if let Some(stmts) = &f.by_method {
        let ret_ids: Vec<LocalId> = f.return_var.iter().map(|r| r.id).collect();
        if let Some(rv) = &f.return_var {
            let rname = ctx.local_name(rv);
            let def = rust_default(ctx, &rv.ty);
            ctx.line(&format!("let mut {rname}: {ret_ty} = {def};"));
        }
        let is_tail = (!in_impl || f.is_static)
            && stmts_have_tail_self_call(ctx.cp, &ctx.ghost_locals, f.id, &ret_ids, stmts);
        if is_tail {
            for pn in param_names {
                ctx.line(&format!("let mut {pn} = {pn};"));
            }
            ctx.tail_target = Some(RustTailTarget {
                id: f.id,
                ret_ids,
                param_names: param_names.to_vec(),
            });
            ctx.line("loop {");
            ctx.indent += 1;
        }
        let rets: Vec<&VarDeclHir> = f.return_var.iter().collect();
        emit_method_stmt_seq(ctx, stmts, &rets, is_tail);
        if is_tail {
            if let Some(rv) = &f.return_var {
                let rname = ctx.local_name(rv);
                ctx.line(&format!("return {rname};"));
            }
            ctx.indent -= 1;
            ctx.line("}");
        } else if let Some(rv) = &f.return_var {
            let rname = ctx.local_name(rv);
            ctx.line(&rname);
        }
    } else if let Some(body) = &f.body {
        if (!in_impl || f.is_static) && rust_expr_has_self_tail(body, f.id) {
            for pn in param_names {
                ctx.line(&format!("let mut {pn} = {pn};"));
            }
            let tail = RustTailTarget {
                id: f.id,
                ret_ids: Vec::new(),
                param_names: param_names.to_vec(),
            };
            ctx.line("loop {");
            ctx.indent += 1;
            emit_rust_tail_fn_expr(ctx, body, &tail);
            ctx.indent -= 1;
            ctx.line("}");
        } else {
            let b = rust_expr(ctx, body);
            ctx.line(&b);
        }
    } else {
        let def = rust_default(ctx, &f.return_ty);
        ctx.line(&def);
    }
}

fn emit_method(ctx: &mut RustCtx<'_>, m: &MethodHir, in_impl: bool) {
    emit_method_ex(ctx, m, in_impl, None);
}

fn emit_method_ex(
    ctx: &mut RustCtx<'_>,
    m: &MethodHir,
    in_impl: bool,
    newtype_base_ty: Option<&str>,
) {
    ctx.locals.clear();
    let prev_td = std::mem::take(&mut ctx.type_param_defaults);
    let prev_this = ctx.this_override.take();
    let prev_tail = ctx.tail_target.take();
    ctx.ghost_locals =
        collect_ghost_locals(&m.params, &m.returns, m.body.as_deref().unwrap_or(&[]));
    let prev_tps = ctx.in_scope_type_params.clone();
    for tp in &m.type_params {
        ctx.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }
    let mname = ctx.method_name(m.id);
    let tp_decl = fmt_type_params_decl(
        &m.type_params,
        ": Clone + Ord + Default + DafnyPrint + 'static",
    );
    let mut params = Vec::new();
    if let Some(base_ty) = newtype_base_ty {
        params.push(format!("_this: {base_ty}"));
        ctx.this_override = Some("_this.clone()".to_owned());
    } else if in_impl && !m.is_static {
        params.push("&mut self".to_owned());
    }
    for tp in &m.type_params {
        if tp.is_auto_init {
            let td = format!("_td_{}", tp.id);
            let tp_ty = sanitize_ident(&tp.name, RUST_RESERVED);
            ctx.type_param_defaults
                .insert(tp.id, format!("{td}.clone()"));
            params.push(format!("{td}: {tp_ty}"));
        }
    }
    let mut param_names = Vec::new();
    for p in &m.params {
        if !p.is_ghost {
            let pname = ctx.local_name(p);
            let pty = rust_ty(ctx, &p.ty);
            param_names.push(pname.clone());
            params.push(format!("{pname}: {pty}"));
        }
    }
    let non_ghost_rets: Vec<&VarDeclHir> = m.returns.iter().filter(|r| !r.is_ghost).collect();
    let ret_sig = if non_ghost_rets.is_empty() {
        String::new()
    } else if non_ghost_rets.len() == 1 {
        format!(" -> {}", rust_ty(ctx, &non_ghost_rets[0].ty))
    } else {
        let parts: Vec<String> = non_ghost_rets.iter().map(|r| rust_ty(ctx, &r.ty)).collect();
        format!(" -> ({})", parts.join(", "))
    };
    ctx.line(&format!(
        "fn {mname}{tp_decl}({}){ret_sig} {{",
        params.join(", ")
    ));
    ctx.indent += 1;
    emit_method_body(ctx, m, in_impl, &param_names, &non_ghost_rets);
    ctx.indent -= 1;
    ctx.line("}");
    ctx.out.push('\n');
    ctx.in_scope_type_params = prev_tps;
    ctx.type_param_defaults = prev_td;
    ctx.this_override = prev_this;
    ctx.tail_target = prev_tail;
}

fn emit_method_body(
    ctx: &mut RustCtx<'_>,
    m: &MethodHir,
    in_impl: bool,
    param_names: &[String],
    non_ghost_rets: &[&VarDeclHir],
) {
    let ret_ids: Vec<LocalId> = non_ghost_rets.iter().map(|r| r.id).collect();
    for r in non_ghost_rets {
        let rname = ctx.local_name(r);
        let rty = rust_ty(ctx, &r.ty);
        let rdef = rust_default(ctx, &r.ty);
        ctx.line(&format!("let mut {rname}: {rty} = {rdef};"));
    }
    let body = m.body.as_deref().unwrap_or(&[]);
    let is_tail = (!in_impl || m.is_static)
        && stmts_have_tail_self_call(ctx.cp, &ctx.ghost_locals, m.id, &ret_ids, body);
    if is_tail {
        for pn in param_names {
            ctx.line(&format!("let mut {pn} = {pn};"));
        }
        ctx.tail_target = Some(RustTailTarget {
            id: m.id,
            ret_ids,
            param_names: param_names.to_vec(),
        });
        ctx.line("loop {");
        ctx.indent += 1;
    }
    emit_method_stmt_seq(ctx, body, non_ghost_rets, is_tail);
    if is_tail {
        if non_ghost_rets.is_empty() {
            ctx.line("return;");
        } else if non_ghost_rets.len() == 1 {
            let r = ctx.local_name(non_ghost_rets[0]);
            ctx.line(&format!("return {r};"));
        } else {
            let names: Vec<String> = non_ghost_rets.iter().map(|r| ctx.local_name(r)).collect();
            ctx.line(&format!("return ({});", names.join(", ")));
        }
        ctx.indent -= 1;
        ctx.line("}");
    } else if !non_ghost_rets.is_empty() {
        let names: Vec<String> = non_ghost_rets.iter().map(|r| ctx.local_name(r)).collect();
        if names.len() == 1 {
            ctx.line(&names[0]);
        } else {
            ctx.line(&format!("({})", names.join(", ")));
        }
    }
}

fn emit_method_stmt_seq(
    ctx: &mut RustCtx<'_>,
    stmts: &[TypedStmt],
    ret_vars: &[&VarDeclHir],
    in_tail: bool,
) {
    let last_exec = if in_tail {
        stmts
            .iter()
            .rposition(|s| !is_compiled_noop(ctx.cp, &ctx.ghost_locals, s))
    } else {
        None
    };
    for (idx, s) in stmts.iter().enumerate() {
        emit_method_stmt_impl(ctx, s, ret_vars, last_exec == Some(idx));
    }
}

fn emit_method_stmt(ctx: &mut RustCtx<'_>, stmt: &TypedStmt, ret_vars: &[&VarDeclHir]) {
    emit_method_stmt_impl(ctx, stmt, ret_vars, false);
}

#[allow(clippy::too_many_lines)]
fn emit_method_stmt_impl(
    ctx: &mut RustCtx<'_>,
    stmt: &TypedStmt,
    ret_vars: &[&VarDeclHir],
    in_tail: bool,
) {
    if is_ghost_stmt(stmt) || is_compiled_noop(ctx.cp, &ctx.ghost_locals, stmt) {
        return;
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            emit_method_stmt_seq(ctx, stmts, ret_vars, in_tail);
        }
        TypedStmtKind::VarDecl { vars, init } => emit_var_decl(ctx, vars, init.as_ref()),
        TypedStmtKind::Assign { lhs, rhs } => {
            if in_tail
                && let Some(tt) = ctx.tail_target.clone()
                && let Some((recv, fn_args)) =
                    tail_fn_assign_call(ctx.cp, &ctx.ghost_locals, tt.id, &tt.ret_ids, lhs, rhs)
                && recv.is_none_or(|r| matches!(r.kind, TypedExprKind::This))
            {
                let f_hir = ctx.cp.functions.get(&tt.id).copied();
                let mut new_vals = Vec::new();
                for (idx, a) in fn_args.iter().enumerate() {
                    if f_hir.is_none_or(|f| f.params.get(idx).is_none_or(|p| !p.is_ghost)) {
                        new_vals.push(rust_expr(ctx, a));
                    }
                }
                emit_rust_tail_continue(ctx, &tt, &new_vals);
                return;
            }
            emit_assign(ctx, lhs, rhs);
        }
        TypedStmtKind::MethodCall {
            method,
            type_args,
            receiver,
            args,
            outs,
            ..
        } => {
            if in_tail
                && receiver
                    .as_ref()
                    .is_none_or(|r| matches!(r.kind, TypedExprKind::This))
                && let Some(tt) = ctx.tail_target.clone()
                && tail_call_rewrite_args(
                    ctx.cp,
                    &ctx.ghost_locals,
                    tt.id,
                    &tt.ret_ids,
                    outs,
                    *method,
                    &[],
                )
            {
                let m_hir = ctx.cp.methods.get(method).copied();
                let mut new_vals = Vec::new();
                for (idx, a) in args.iter().enumerate() {
                    if m_hir.is_none_or(|m| m.params.get(idx).is_none_or(|p| !p.is_ghost)) {
                        new_vals.push(rust_expr(ctx, a));
                    }
                }
                emit_rust_tail_continue(ctx, &tt, &new_vals);
                return;
            }
            emit_method_call(ctx, *method, type_args, receiver.as_ref(), args, outs);
        }
        TypedStmtKind::ExprStmt(e) => {
            let es = rust_expr(ctx, e);
            ctx.line(&format!("let _ = {es};"));
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = cond
                .as_ref()
                .map_or_else(|| "true".to_owned(), |c| rust_expr(ctx, c));
            ctx.line(&format!("if {cs} {{"));
            ctx.indent += 1;
            emit_method_stmt_seq(ctx, then_branch, ret_vars, in_tail);
            ctx.indent -= 1;
            if let Some(el) = else_branch {
                ctx.line("} else {");
                ctx.indent += 1;
                emit_method_stmt_impl(ctx, el, ret_vars, in_tail);
                ctx.indent -= 1;
            }
            ctx.line("}");
        }
        TypedStmtKind::IfCase { cases } => {
            for (idx, (guard, body, _)) in cases.iter().enumerate() {
                let gs = rust_expr(ctx, guard);
                let kw = if idx == 0 { "if" } else { "} else if" };
                ctx.line(&format!("{kw} {gs} {{"));
                ctx.indent += 1;
                emit_method_stmt_seq(ctx, body, ret_vars, in_tail);
                ctx.indent -= 1;
            }
            if !cases.is_empty() {
                ctx.line("}");
            }
        }
        TypedStmtKind::While { cond, body, .. } => {
            let lbl = ctx.pending_loop_label.take().unwrap_or_else(|| {
                let id = format!("__loop_{}", ctx.loop_label_counter);
                ctx.loop_label_counter += 1;
                id
            });
            let cs = cond
                .as_ref()
                .map_or_else(|| "true".to_owned(), |c| rust_expr(ctx, c));
            ctx.loop_labels.push(lbl.clone());
            ctx.line(&format!("'{lbl}: while {cs} {{"));
            ctx.indent += 1;
            if let Some(b) = body {
                for s in b {
                    emit_method_stmt(ctx, s, ret_vars);
                }
            }
            ctx.indent -= 1;
            ctx.line("}");
            ctx.loop_labels.pop();
        }
        TypedStmtKind::For {
            var,
            start,
            dir,
            end,
            body,
            ..
        } => {
            let lbl = ctx.pending_loop_label.take().unwrap_or_else(|| {
                let id = format!("__loop_{}", ctx.loop_label_counter);
                ctx.loop_label_counter += 1;
                id
            });
            let vname = ctx.local_name(var);
            let ss = rust_expr(ctx, start);
            ctx.line(&format!("let mut {vname}: i128 = {ss};"));
            ctx.loop_labels.push(lbl.clone());
            let limit_var = end.as_ref().map(|end_e| {
                let es = rust_expr(ctx, end_e);
                let lv = format!("_for_end_{}", ctx.loop_label_counter);
                ctx.loop_label_counter += 1;
                ctx.line(&format!("let {lv}: i128 = {es};"));
                lv
            });
            if *dir == ForDir::To {
                let first_var = format!("_for_first_{}", ctx.loop_label_counter);
                ctx.loop_label_counter += 1;
                ctx.line(&format!("let mut {first_var} = true;"));
                ctx.line(&format!("'{lbl}: loop {{"));
                ctx.indent += 1;
                ctx.line(&format!(
                    "if {first_var} {{ {first_var} = false; }} else {{ {vname} += 1; }}"
                ));
                if let Some(lv) = &limit_var {
                    ctx.line(&format!("if !({vname} < {lv}) {{ break; }}"));
                }
            } else if let Some(lv) = &limit_var {
                ctx.line(&format!("'{lbl}: while {vname} > {lv} {{"));
                ctx.indent += 1;
                ctx.line(&format!("{vname} -= 1;"));
            } else {
                ctx.line(&format!("'{lbl}: loop {{"));
                ctx.indent += 1;
                ctx.line(&format!("{vname} -= 1;"));
            }
            if let Some(b) = body {
                for s in b {
                    emit_method_stmt(ctx, s, ret_vars);
                }
            }
            ctx.indent -= 1;
            ctx.line("}");
            ctx.loop_labels.pop();
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            let sc = rust_expr(ctx, scrutinee);
            ctx.line(&format!("match ({sc}) {{"));
            ctx.indent += 1;
            let mut has_wildcard = false;
            for c in cases {
                if matches!(
                    c.pattern,
                    TypedPattern::Wildcard(_, _) | TypedPattern::Var(_)
                ) {
                    has_wildcard = true;
                }
                let mut boxed_vars = Vec::new();
                let mut guards = Vec::new();
                let mut extracts = Vec::new();
                let pat =
                    rust_pattern_arm(ctx, &c.pattern, &mut boxed_vars, &mut guards, &mut extracts);
                let arm_guard = if guards.is_empty() {
                    String::new()
                } else {
                    format!(" if {}", guards.join(" && "))
                };
                ctx.line(&format!("{pat}{arm_guard} => {{"));
                ctx.indent += 1;
                for bv in boxed_vars {
                    ctx.line(&format!("let {bv} = *{bv};"));
                }
                for ex in extracts {
                    ctx.line(&ex);
                }
                emit_method_stmt_seq(ctx, &c.body, ret_vars, in_tail);
                ctx.indent -= 1;
                ctx.line("}");
            }
            if !has_wildcard {
                ctx.line("_ => unreachable!(),");
            }
            ctx.indent -= 1;
            ctx.line("}");
        }
        TypedStmtKind::Expect { expr, msg } => {
            let es = rust_expr(ctx, expr);
            let ms = msg.as_ref().map_or_else(
                || "\"expectation violation\"".to_owned(),
                |m| format!("format!(\"{{}}\", DafnyFmt(&{}))", rust_expr(ctx, m)),
            );
            ctx.line(&format!("if !({es}) {{ panic!(\"{{}}\", {ms}); }}"));
        }
        TypedStmtKind::Return { values } => {
            if values.is_empty() {
                if ret_vars.is_empty() {
                    ctx.line("return;");
                } else if ret_vars.len() == 1 {
                    let r = ctx.local_name(ret_vars[0]);
                    ctx.line(&format!("return {r};"));
                } else {
                    let names: Vec<String> = ret_vars.iter().map(|r| ctx.local_name(r)).collect();
                    ctx.line(&format!("return ({});", names.join(", ")));
                }
            } else if values.len() == 1 {
                let v = rust_expr(ctx, &values[0]);
                ctx.line(&format!("return {v};"));
            } else {
                let vs: Vec<String> = values.iter().map(|v| rust_expr(ctx, v)).collect();
                ctx.line(&format!("return ({});", vs.join(", ")));
            }
        }
        TypedStmtKind::Break { label, count } => {
            if let Some(l) = label {
                ctx.line(&format!("break 'L_{};", sanitize_ident(l, RUST_RESERVED)));
            } else if *count > 1 && ctx.loop_labels.len() >= *count {
                let target = &ctx.loop_labels[ctx.loop_labels.len() - *count];
                ctx.line(&format!("break '{target};"));
            } else {
                ctx.line("break;");
            }
        }
        TypedStmtKind::Continue { label, count } => {
            if let Some(l) = label {
                ctx.line(&format!(
                    "continue 'L_{};",
                    sanitize_ident(l, RUST_RESERVED)
                ));
            } else {
                let n = (*count).max(1);
                if ctx.loop_labels.len() >= n {
                    let target = &ctx.loop_labels[ctx.loop_labels.len() - n];
                    ctx.line(&format!("continue '{target};"));
                } else {
                    ctx.line("continue;");
                }
            }
        }
        TypedStmtKind::Label { label, stmt } => {
            let lbl = format!("L_{}", sanitize_ident(label, RUST_RESERVED));
            if matches!(
                stmt.kind,
                TypedStmtKind::While { .. } | TypedStmtKind::For { .. }
            ) {
                let prev = ctx.pending_loop_label.replace(lbl);
                emit_method_stmt_impl(ctx, stmt, ret_vars, in_tail);
                ctx.pending_loop_label = prev;
            } else {
                ctx.line(&format!("'{lbl}: {{"));
                ctx.indent += 1;
                emit_method_stmt_impl(ctx, stmt, ret_vars, in_tail);
                ctx.indent -= 1;
                ctx.line("}");
            }
        }
        TypedStmtKind::Print(args) => {
            for arg in args {
                let as_s = rust_expr(ctx, arg);
                ctx.line(&format!("print!(\"{{}}\", DafnyFmt(&({as_s})));"));
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            let mut target_vars = Vec::new();
            for l in lhs {
                if !is_ghost_lhs(ctx.cp, &ctx.ghost_locals, l)
                    && let TypedAssignLhs::Local(id, name, ty, _) = l
                {
                    target_vars.push((*id, ctx.lookup_local(*id, name), ty.clone()));
                }
            }
            if !target_vars.is_empty() {
                emit_rust_such_that_multi(ctx, &target_vars, predicate);
            }
        }
        TypedStmtKind::Forall {
            binders,
            range,
            body: Some(stmts),
            ..
        } if !stmts
            .iter()
            .all(|s| is_compiled_noop(ctx.cp, &ctx.ghost_locals, s)) =>
        {
            emit_rust_forall(ctx, binders, range.as_ref(), stmts, ret_vars);
        }
        TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Forall { .. }
        | TypedStmtKind::Opaque { .. } => {}
    }
}

fn emit_var_decl(ctx: &mut RustCtx<'_>, vars: &[VarDeclHir], init: Option<&TypedVarInit>) {
    let exec_vars: Vec<&VarDeclHir> = vars.iter().filter(|v| !v.is_ghost).collect();
    if exec_vars.is_empty() {
        return;
    }
    match init {
        Some(TypedVarInit::Assign(rhss)) => {
            if exec_vars.len() == rhss.len() {
                for (v, r) in exec_vars.iter().zip(rhss.iter()) {
                    let vname = ctx.local_name(v);
                    let vty = rust_ty(ctx, &v.ty);
                    let r_s = match r {
                        TypedAssignRhs::Expr(e) => rust_expr(ctx, e),
                        TypedAssignRhs::Havoc(_) => rust_default(ctx, &v.ty),
                    };
                    ctx.line(&format!("let mut {vname}: {vty} = {r_s};"));
                }
            } else {
                for v in exec_vars {
                    let vname = ctx.local_name(v);
                    let vty = rust_ty(ctx, &v.ty);
                    let def = rust_default(ctx, &v.ty);
                    ctx.line(&format!("let mut {vname}: {vty} = {def};"));
                }
            }
        }
        Some(TypedVarInit::SuchThat { predicate, .. }) => {
            let mut target_vars = Vec::new();
            for v in &exec_vars {
                let vname = ctx.local_name(v);
                let vty = rust_ty(ctx, &v.ty);
                let def = rust_default(ctx, &v.ty);
                ctx.line(&format!("let mut {vname}: {vty} = {def};"));
                target_vars.push((v.id, vname, v.ty.clone()));
            }
            if !target_vars.is_empty() {
                emit_rust_such_that_multi(ctx, &target_vars, predicate);
            }
        }
        None => {
            for v in exec_vars {
                let vname = ctx.local_name(v);
                let vty = rust_ty(ctx, &v.ty);
                let def = rust_default(ctx, &v.ty);
                ctx.line(&format!("let mut {vname}: {vty} = {def};"));
            }
        }
    }
}

fn emit_assign(ctx: &mut RustCtx<'_>, lhs: &[TypedAssignLhs], rhs: &[TypedAssignRhs]) {
    let pairs: Vec<(&TypedAssignLhs, &TypedAssignRhs)> = lhs
        .iter()
        .zip(rhs.iter())
        .filter(|(l, _)| !is_ghost_lhs(ctx.cp, &ctx.ghost_locals, l))
        .collect();
    let mut vals = Vec::with_capacity(pairs.len());
    for (idx, (l, r)) in pairs.iter().enumerate() {
        let tmp = format!("_rhs_{}_{}", ctx.loop_label_counter, idx);
        let rs = match r {
            TypedAssignRhs::Expr(e) => rust_expr(ctx, e),
            TypedAssignRhs::Havoc(_) => {
                let ty = match l {
                    TypedAssignLhs::Local(_, _, t, _)
                    | TypedAssignLhs::Field { ty: t, .. }
                    | TypedAssignLhs::Index { ty: t, .. } => t,
                };
                rust_default(ctx, ty)
            }
        };
        ctx.line(&format!("let {tmp} = {rs};"));
        vals.push(tmp);
    }
    ctx.loop_label_counter += 1;

    for ((l, _), val) in pairs.into_iter().zip(vals.iter()) {
        emit_single_lhs_assign(ctx, l, val);
    }
}

fn emit_single_lhs_assign(ctx: &mut RustCtx<'_>, lhs: &TypedAssignLhs, val: &str) {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            let lname = ctx.lookup_local(*id, name);
            ctx.line(&format!("{lname} = {val};"));
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let fname = sanitize_ident(field, RUST_RESERVED);
            if matches!(receiver.kind, TypedExprKind::This) {
                ctx.line(&format!("self.{fname} = {val};"));
            } else {
                let rs = rust_expr(ctx, receiver);
                ctx.line(&format!("{rs}.borrow_mut().{fname} = {val};"));
            }
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let rs = rust_expr(ctx, receiver);
            let idx_s = indices.first().map_or_else(
                || "0_usize".to_owned(),
                |i| {
                    format!(
                        "usize::try_from({}).expect(\"array index\")",
                        rust_expr(ctx, i)
                    )
                },
            );
            ctx.line(&format!("{rs}.borrow_mut()[{idx_s}] = {val};"));
        }
    }
}

fn emit_method_call(
    ctx: &mut RustCtx<'_>,
    method: DefId,
    type_args: &[Ty],
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
) {
    let mname = ctx.method_name(method);
    let m_hir = ctx.cp.methods.get(&method).copied();
    if m_hir.is_some_and(|m| m.is_ghost) {
        return;
    }
    let mut compiled_args = rust_tp_default_args(
        ctx,
        m_hir.map_or(&[][..], |m| m.type_params.as_slice()),
        type_args,
    );
    compiled_args.extend(
        args.iter()
            .enumerate()
            .filter(|(idx, _)| m_hir.is_none_or(|m| m.params.get(*idx).is_none_or(|p| !p.is_ghost)))
            .map(|(_, a)| rust_expr(ctx, a)),
    );
    let targs = turbofish_suffix(ctx, m_hir.map_or(0, |m| m.type_params.len()), type_args);
    let call_expr = format_method_call_expr(
        ctx,
        &mname,
        &targs,
        m_hir.is_none_or(|m| m.is_static),
        m_hir.and_then(|m| m.enclosing_datatype),
        receiver,
        compiled_args,
    );

    let total_ret_slots = m_hir.map_or(outs.len(), |m| {
        m.returns.iter().filter(|r| !r.is_ghost).count()
    });
    let mut assigns = Vec::new();
    let mut slot = 0_usize;
    for (idx, l) in outs.iter().enumerate() {
        if m_hir.is_some_and(|m| m.returns.get(idx).is_some_and(|r| r.is_ghost)) {
            continue;
        }
        if !is_ghost_lhs(ctx.cp, &ctx.ghost_locals, l) {
            assigns.push((slot, l));
        }
        slot += 1;
    }
    if total_ret_slots == 0 || assigns.is_empty() {
        ctx.line(&format!("{call_expr};"));
    } else if total_ret_slots == 1 {
        let tmp = format!("_call_{}", ctx.loop_label_counter);
        ctx.loop_label_counter += 1;
        ctx.line(&format!("let {tmp} = {call_expr};"));
        emit_single_lhs_assign(ctx, assigns[0].1, &tmp);
    } else {
        let tmp = format!("_call_{}", ctx.loop_label_counter);
        ctx.loop_label_counter += 1;
        ctx.line(&format!("let {tmp} = {call_expr};"));
        for (s_idx, l) in assigns {
            let elem = format!("{tmp}.{s_idx}");
            emit_single_lhs_assign(ctx, l, &elem);
        }
    }
}

fn rust_ty(ctx: &RustCtx<'_>, ty: &Ty) -> String {
    match ctx.cp.unwrap_ty(ty) {
        Ty::Bool => "bool".to_owned(),
        Ty::Real => "DafnyReal".to_owned(),
        Ty::Char => "char".to_owned(),
        Ty::Seq(inner) => format!("Vec<{}>", rust_ty(ctx, inner)),
        Ty::Set(inner) | Ty::ISet(inner) => format!("BTreeSet<{}>", rust_ty(ctx, inner)),
        Ty::MultiSet(inner) => format!("DafnyMultiSet<{}>", rust_ty(ctx, inner)),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            format!("BTreeMap<{}, {}>", rust_ty(ctx, k), rust_ty(ctx, v))
        }
        Ty::Tuple(elems) => {
            let ps: Vec<String> = elems
                .iter()
                .filter(|e| !matches!(e, Ty::Ghost(_)))
                .map(|e| rust_ty(ctx, e))
                .collect();
            match ps.len() {
                0 => "()".to_owned(),
                1 => format!("({},)", ps[0]),
                _ => format!("({})", ps.join(", ")),
            }
        }
        Ty::Datatype { id, args, .. } => {
            let base = ctx.ty_name(*id);
            if args.is_empty() {
                base
            } else {
                let ps: Vec<String> = args.iter().map(|a| rust_ty(ctx, a)).collect();
                format!("{base}<{}>", ps.join(", "))
            }
        }
        Ty::Class { id, args, .. } => {
            let base = ctx.ty_name(*id);
            if args.is_empty() {
                format!("DafnyRef<{base}>")
            } else {
                let ps: Vec<String> = args.iter().map(|a| rust_ty(ctx, a)).collect();
                format!("DafnyRef<{base}<{}>>", ps.join(", "))
            }
        }
        Ty::Array { elem, .. } => format!("DafnyRef<Vec<{}>>", rust_ty(ctx, elem)),
        Ty::Arrow { params, ret, .. } => {
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !matches!(p, Ty::Ghost(_)))
                .map(|p| rust_ty(ctx, p))
                .collect();
            format!(
                "DafnyFn<dyn Fn({}) -> {}>",
                ps.join(", "),
                rust_ty(ctx, ret)
            )
        }
        Ty::TypeParam { name, .. } => sanitize_ident(name, RUST_RESERVED),
        _ => "i128".to_owned(),
    }
}

fn rust_default(ctx: &mut RustCtx<'_>, ty: &Ty) -> String {
    let cp = ctx.cp;
    match ty {
        Ty::Subset { id, .. } => {
            if let Some(sub) = cp.subsets.get(id).copied()
                && let TypedWitness::Expr(w) = &sub.witness
            {
                return rust_expr(ctx, w);
            }
        }
        Ty::Newtype { id, .. } => {
            if let Some(nt) = cp.newtypes.get(id).copied()
                && let TypedWitness::Expr(w) = &nt.witness
            {
                return rust_expr(ctx, w);
            }
        }
        Ty::Ghost(inner) => return rust_default(ctx, inner),
        _ => {}
    }
    match cp.unwrap_ty(ty) {
        Ty::Bool => "false".to_owned(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => "0_i128".to_owned(),
        Ty::Real => "DafnyReal(0.0)".to_owned(),
        Ty::Char => "'D'.to_owned()".to_owned(),
        Ty::TypeParam { id, .. } => ctx
            .type_param_defaults
            .get(id)
            .cloned()
            .unwrap_or_else(|| "Default::default()".to_owned()),
        Ty::Seq(_) => "Vec::new()".to_owned(),
        Ty::Set(_) | Ty::ISet(_) => "BTreeSet::new()".to_owned(),
        Ty::MultiSet(_) => "DafnyMultiSet(BTreeMap::new())".to_owned(),
        Ty::Map(_, _) | Ty::IMap(_, _) => "BTreeMap::new()".to_owned(),
        Ty::Class { .. } | Ty::Array { .. } => "DafnyRef::null()".to_owned(),
        Ty::Tuple(elems) => {
            let mut ds = Vec::new();
            for e in elems {
                if !matches!(e, Ty::Ghost(_)) {
                    ds.push(rust_default(ctx, e));
                }
            }
            match ds.len() {
                0 => "()".to_owned(),
                1 => format!("({},)", ds[0]),
                _ => format!("({})", ds.join(", ")),
            }
        }
        Ty::Arrow { params, ret, .. } => {
            let compiled: Vec<&Ty> = params
                .iter()
                .filter(|p| !matches!(p, Ty::Ghost(_)))
                .collect();
            let ptys: Vec<String> = compiled.iter().map(|p| rust_ty(ctx, p)).collect();
            let pbinds: Vec<String> = compiled
                .iter()
                .map(|p| format!("_: {}", rust_ty(ctx, p)))
                .collect();
            let rty = rust_ty(ctx, ret);
            let def_ret = rust_default(ctx, ret);
            format!(
                "DafnyFn::<dyn Fn({}) -> {rty}>(Rc::new(move |{}| {def_ret}))",
                ptys.join(", "),
                pbinds.join(", ")
            )
        }
        _ => "Default::default()".to_owned(),
    }
}

fn rust_pattern_arm(
    ctx: &mut RustCtx<'_>,
    pat: &TypedPattern,
    boxed_vars: &mut Vec<String>,
    guards: &mut Vec<String>,
    extracts: &mut Vec<String>,
) -> String {
    match pat {
        TypedPattern::Wildcard(_, _) => "_".to_owned(),
        TypedPattern::Var(v) => ctx.local_name(v),
        TypedPattern::Lit(e) => rust_expr(ctx, e),
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = ctx.ty_name(*datatype);
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return "_".to_owned();
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return "_".to_owned();
            };
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            let non_ghost_empty = ctor.params.iter().all(|p| p.is_ghost);
            if non_ghost_empty {
                format!("{dt_name}::{cname}")
            } else if args.is_empty() {
                format!("{dt_name}::{cname} {{ .. }}")
            } else {
                let binds: Vec<String> = ctor
                    .params
                    .iter()
                    .zip(args.iter())
                    .filter(|(f, _)| !f.is_ghost)
                    .map(|(f, p)| {
                        let fname = sanitize_ident(&f.name, RUST_RESERVED);
                        let sub = if is_boxed_dt_field(ctx.cp, &f.ty) {
                            match p {
                                TypedPattern::Wildcard(_, _) => "_".to_owned(),
                                TypedPattern::Var(v) => {
                                    let vn = ctx.local_name(v);
                                    boxed_vars.push(vn.clone());
                                    vn
                                }
                                other => {
                                    let tmp = format!("_bx_{}", ctx.loop_label_counter);
                                    ctx.loop_label_counter += 1;
                                    guards.push(rust_pat_cond(
                                        ctx,
                                        &format!("{tmp}.as_ref()"),
                                        other,
                                    ));
                                    rust_pat_extract_stmts(
                                        ctx,
                                        &format!("(*{tmp})"),
                                        other,
                                        extracts,
                                    );
                                    tmp
                                }
                            }
                        } else {
                            rust_pattern_arm(ctx, p, boxed_vars, guards, extracts)
                        };
                        format!("{fname}: {sub}")
                    })
                    .collect();
                format!("{dt_name}::{cname} {{ {} }}", binds.join(", "))
            }
        }
        TypedPattern::Tuple { elems, ty, .. } => {
            let ps: Vec<String> = if let Some(ids) = compiled_tuple_indices(ctx.cp, ty) {
                ids.into_iter()
                    .filter_map(|i| elems.get(i))
                    .map(|e| rust_pattern_arm(ctx, e, boxed_vars, guards, extracts))
                    .collect()
            } else {
                elems
                    .iter()
                    .map(|e| rust_pattern_arm(ctx, e, boxed_vars, guards, extracts))
                    .collect()
            };
            match ps.len() {
                0 => "()".to_owned(),
                1 => format!("({},)", ps[0]),
                _ => format!("({})", ps.join(", ")),
            }
        }
        TypedPattern::Or { left, right, .. } => format!(
            "{} | {}",
            rust_pattern_arm(ctx, left, boxed_vars, guards, extracts),
            rust_pattern_arm(ctx, right, boxed_vars, guards, extracts)
        ),
    }
}

#[allow(clippy::too_many_lines)]
fn rust_expr(ctx: &mut RustCtx<'_>, expr: &TypedExpr) -> String {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => b.to_string(),
        TypedExprKind::IntLit(s) => rust_int_lit(s),
        TypedExprKind::RealLit(s) => format!("DafnyReal({s}_f64)"),
        TypedExprKind::CharLit(s, _) => format!("'{}'", escape_char_lit(s, true)),
        TypedExprKind::StringLit(s, _) => {
            format!(
                "\"{}\".chars().collect::<Vec<char>>()",
                escape_string_lit(s, true)
            )
        }
        TypedExprKind::Local(id, name) => format!("{}.clone()", ctx.lookup_local(*id, name)),
        TypedExprKind::ConstRef(id, _, receiver) => {
            if let Some(c) = is_instance_ref_const(ctx.cp, *id) {
                let fname = sanitize_ident(&c.name, RUST_RESERVED);
                let is_dt = c
                    .enclosing_type
                    .is_some_and(|eid| ctx.cp.datatypes.contains_key(&eid));
                if is_dt {
                    receiver.as_ref().map_or_else(
                        || format!("self.{fname}()"),
                        |rec| format!("({}).{fname}()", rust_expr(ctx, rec)),
                    )
                } else {
                    receiver.as_ref().map_or_else(
                        || format!("self.{fname}.clone()"),
                        |rec| format!("({}).borrow().{fname}.clone()", rust_expr(ctx, rec)),
                    )
                }
            } else {
                format!("{}()", ctx.const_name(*id))
            }
        }
        TypedExprKind::This => ctx
            .this_override
            .clone()
            .unwrap_or_else(|| "DafnyRef::null()".to_owned()),
        TypedExprKind::Null => "DafnyRef::null()".to_owned(),
        TypedExprKind::Tuple(elems) => {
            let es: Vec<String> = if let Some(ids) = compiled_tuple_indices(ctx.cp, &expr.ty) {
                ids.into_iter()
                    .filter_map(|i| elems.get(i).map(|e| rust_expr(ctx, e)))
                    .collect()
            } else {
                elems.iter().map(|e| rust_expr(ctx, e)).collect()
            };
            match es.len() {
                0 => "()".to_owned(),
                1 => format!("({},)", es[0]),
                _ => format!("({})", es.join(", ")),
            }
        }
        TypedExprKind::TupleIndex { receiver, index } => {
            let mapped = compiled_tuple_indices(ctx.cp, &receiver.ty)
                .and_then(|ids| ids.iter().position(|&i| i == *index))
                .unwrap_or(*index);
            format!("({}).{mapped}.clone()", rust_expr(ctx, receiver))
        }
        TypedExprKind::SeqDisplay(elems) => {
            if elems.is_empty() {
                format!(
                    "Vec::<{}>::new()",
                    match ctx.cp.unwrap_ty(&expr.ty) {
                        Ty::Seq(inner) => rust_ty(ctx, inner),
                        _ => "i128".to_owned(),
                    }
                )
            } else {
                let es: Vec<String> = elems.iter().map(|e| rust_expr(ctx, e)).collect();
                format!("vec![{}]", es.join(", "))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = rust_expr(ctx, len);
            let is = rust_expr(ctx, init);
            format!(
                "{{ let _n = usize::try_from({ls}).unwrap_or(0); let _f = {is}; (0.._n).map(|_i| _f(_i as i128)).collect::<Vec<_>>() }}"
            )
        }
        TypedExprKind::SetDisplay { elems, .. } => {
            let es: Vec<String> = elems.iter().map(|e| rust_expr(ctx, e)).collect();
            format!("BTreeSet::from([{}])", es.join(", "))
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            let es: Vec<String> = elems.iter().map(|e| rust_expr(ctx, e)).collect();
            format!("DafnyMultiSet::from_vec(vec![{}])", es.join(", "))
        }
        TypedExprKind::MultiSetFrom(inner) => {
            let ins = rust_expr(ctx, inner);
            if matches!(ctx.cp.unwrap_ty(&inner.ty), Ty::Seq(_)) {
                format!("DafnyMultiSet::from_vec({ins})")
            } else {
                format!("DafnyMultiSet::from_set({ins})")
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            if entries.is_empty() {
                "BTreeMap::new()".to_owned()
            } else {
                let es: Vec<String> = entries
                    .iter()
                    .map(|(k, v)| format!("({}, {})", rust_expr(ctx, k), rust_expr(ctx, v)))
                    .collect();
                format!("BTreeMap::from([{}])", es.join(", "))
            }
        }
        TypedExprKind::Cardinality(inner) => {
            let ins = rust_expr(ctx, inner);
            match ctx.cp.unwrap_ty(&inner.ty) {
                Ty::MultiSet(_) => format!("{ins}.len()"),
                _ => format!("({ins}.len() as i128)"),
            }
        }
        TypedExprKind::Unary { op, expr: inner } => {
            let inner_ty = ctx.cp.unwrap_ty(&inner.ty);
            if *op == UnOp::Neg
                && !matches!(inner_ty, Ty::BitVec(_))
                && let TypedExprKind::IntLit(lit_s) = &inner.kind
                && parse_rust_int_u128(lit_s) == std::option::Option::Some(1_u128 << 127)
            {
                return "i128::MIN".to_owned();
            }
            let s = rust_expr(ctx, inner);
            match op {
                UnOp::Neg if matches!(inner_ty, Ty::BitVec(_)) => {
                    rust_mask_bv(&format!("({s}).wrapping_neg()"), &expr.ty, ctx.cp)
                }
                UnOp::Neg => format!("-({s})"),
                UnOp::BitNot if matches!(inner_ty, Ty::BitVec(_)) => {
                    rust_mask_bv(&format!("!({s})"), &expr.ty, ctx.cp)
                }
                UnOp::Not | UnOp::BitNot => format!("!({s})"),
            }
        }
        TypedExprKind::Binary { op, left, right } => rust_binary(ctx, *op, left, right),
        TypedExprKind::ChainedRel { first, ops } => {
            let mut prev = first.as_ref();
            let mut parts = Vec::with_capacity(ops.len());
            for (op, rhs) in ops {
                parts.push(format!("({})", rust_binary(ctx, *op, prev, rhs)));
                prev = rhs;
            }
            parts.join(" && ")
        }
        TypedExprKind::Cast { expr: inner, to } => {
            let ins = rust_expr(ctx, inner);
            let to_u = ctx.cp.unwrap_ty(to);
            match (ctx.cp.unwrap_ty(&inner.ty), to_u) {
                (Ty::Char, Ty::BitVec(_)) => {
                    rust_mask_bv(&format!("({ins} as u32 as i128)"), to, ctx.cp)
                }
                (Ty::Char, Ty::Int | Ty::Nat) => format!("({ins} as u32 as i128)"),
                (Ty::Int | Ty::Nat | Ty::BitVec(_), Ty::Char) => {
                    format!("char::from_u32(u32::try_from({ins}).unwrap_or(0)).unwrap_or('\\0')")
                }
                (Ty::Char, Ty::Real) => format!("DafnyReal((({ins}) as u32) as f64)"),
                (Ty::Real, Ty::Real) => ins,
                (Ty::Real, Ty::Char) => {
                    format!(
                        "char::from_u32(u32::try_from({ins}.0.floor() as i64).unwrap_or(0)).unwrap_or('\\0')"
                    )
                }
                (_, Ty::Real) => format!("DafnyReal({ins} as f64)"),
                (Ty::Real, Ty::BitVec(_)) => {
                    rust_mask_bv(&format!("({ins}.0.floor() as i128)"), to, ctx.cp)
                }
                (Ty::Real, Ty::Int | Ty::Nat) => format!("({ins}.0.floor() as i128)"),
                (_, Ty::BitVec(_)) => rust_mask_bv(&ins, to, ctx.cp),
                _ => ins,
            }
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = ctx.ty_name(*datatype);
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return "Default::default()".to_owned();
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return "Default::default()".to_owned();
            };
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            let non_ghost: Vec<(&bayleaf_resolve::hir::DatatypeFieldHir, &TypedExpr)> = ctor
                .params
                .iter()
                .zip(args.iter())
                .filter(|(p, _)| !p.is_ghost)
                .collect();
            if non_ghost.is_empty() {
                format!("{dt_name}::{cname}")
            } else {
                let binds: Vec<String> = non_ghost
                    .into_iter()
                    .map(|(p, a)| {
                        let val = rust_expr(ctx, a);
                        let rhs = if is_boxed_dt_field(ctx.cp, &p.ty) {
                            format!("Box::new({val})")
                        } else {
                            val
                        };
                        format!("{}: {rhs}", sanitize_ident(&p.name, RUST_RESERVED))
                    })
                    .collect();
                format!("{dt_name}::{cname} {{ {} }}", binds.join(", "))
            }
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let dt_name = ctx.ty_name(*datatype);
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return "false".to_owned();
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return "false".to_owned();
            };
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            let r_s = rust_expr(ctx, receiver);
            let has_fields = ctor.params.iter().any(|p| !p.is_ghost);
            if has_fields {
                format!("matches!({r_s}, {dt_name}::{cname} {{ .. }})")
            } else {
                format!("matches!({r_s}, {dt_name}::{cname})")
            }
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let dt_name = ctx.ty_name(*datatype);
            let r_s = rust_expr(ctx, receiver);
            let f_ident = sanitize_ident(field_name, RUST_RESERVED);
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return "Default::default()".to_owned();
            };
            let mut arms = Vec::new();
            for ctor in &dt.ctors {
                if let Some(p) = ctor
                    .params
                    .iter()
                    .find(|p| !p.is_ghost && p.name == *field_name)
                {
                    let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
                    let rhs = if is_boxed_dt_field(ctx.cp, &p.ty) {
                        format!("*{f_ident}")
                    } else {
                        f_ident.clone()
                    };
                    arms.push(format!("{dt_name}::{cname} {{ {f_ident}, .. }} => {rhs}"));
                }
            }
            arms.push("_ => unreachable!(\"invalid destructor\")".to_owned());
            format!("match ({r_s}) {{ {} }}", arms.join(", "))
        }
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            args,
            ..
        } => {
            let fname = ctx.fn_name(*func);
            let f_hir = ctx.cp.functions.get(func).copied();
            if f_hir.is_some_and(|f| !func_is_compiled(f)) {
                return rust_default(ctx, &expr.ty);
            }
            let mut cargs = rust_tp_default_args(
                ctx,
                f_hir.map_or(&[][..], |f| f.type_params.as_slice()),
                type_args,
            );
            if args.is_empty()
                && let Some(f) = f_hir
                && arrow_depth(ctx.cp, &expr.ty) > arrow_depth(ctx.cp, &f.return_ty)
            {
                return rust_fn_value(ctx, f, &expr.ty, receiver.as_deref(), type_args, cargs);
            }
            cargs.extend(
                args.iter()
                    .enumerate()
                    .filter(|(idx, _)| {
                        f_hir.is_none_or(|f| f.params.get(*idx).is_none_or(|p| !p.is_ghost))
                    })
                    .map(|(_, a)| rust_expr(ctx, a)),
            );
            let targs = turbofish_suffix(ctx, f_hir.map_or(0, |f| f.type_params.len()), type_args);
            let is_static = f_hir.is_none_or(|f| f.is_static);
            let owner_id = f_hir.and_then(|f| f.enclosing_datatype);
            if let Some(oid) = owner_id
                && !is_static
                && ctx.cp.newtypes.contains_key(&oid)
            {
                let recv_s = if let Some(r) = receiver.as_deref() {
                    rust_expr(ctx, r)
                } else {
                    ctx.this_override
                        .as_deref()
                        .unwrap_or("_this.clone()")
                        .to_owned()
                };
                let mut all_args = vec![recv_s];
                all_args.extend(cargs);
                format!(
                    "{}::{fname}{targs}({})",
                    ctx.ty_name(oid),
                    all_args.join(", ")
                )
            } else if !is_static && let Some(recv) = receiver {
                if matches!(recv.kind, TypedExprKind::This) {
                    format!("self.{fname}{targs}({})", cargs.join(", "))
                } else if matches!(ctx.cp.unwrap_ty(&recv.ty), Ty::Datatype { .. }) {
                    format!(
                        "({}).{fname}{targs}({})",
                        rust_expr(ctx, recv),
                        cargs.join(", ")
                    )
                } else {
                    format!(
                        "{}.borrow().{fname}{targs}({})",
                        rust_expr(ctx, recv),
                        cargs.join(", ")
                    )
                }
            } else if !is_static && owner_id.is_some() {
                format!("self.{fname}{targs}({})", cargs.join(", "))
            } else if let Some(oid) = owner_id {
                format!("{}::{fname}{targs}({})", ctx.ty_name(oid), cargs.join(", "))
            } else {
                format!("{fname}{targs}({})", cargs.join(", "))
            }
        }
        TypedExprKind::Apply { callee, args } => {
            let cs = rust_expr(ctx, callee);
            let args_s: Vec<String> = args.iter().map(|a| rust_expr(ctx, a)).collect();
            format!("({cs})({})", args_s.join(", "))
        }
        TypedExprKind::Index { receiver, indices } => {
            let rs = rust_expr(ctx, receiver);
            let idx0 = indices
                .first()
                .map_or_else(|| "0".to_owned(), |i| rust_expr(ctx, i));
            match ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => {
                    format!("{rs}.get(&({idx0})).expect(\"map key missing\").clone()")
                }
                Ty::MultiSet(_) => format!("{rs}.count(&({idx0}))"),
                Ty::Array { .. } => {
                    format!("{rs}.borrow()[usize::try_from({idx0}).expect(\"index\")].clone()")
                }
                _ => format!("{rs}[usize::try_from({idx0}).expect(\"index\")].clone()"),
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rs = rust_expr(ctx, receiver);
            let is = rust_expr(ctx, index);
            let vs = rust_expr(ctx, value);
            match ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(_, _) | Ty::IMap(_, _) => format!("dafny_map_update({rs}, {is}, {vs})"),
                Ty::MultiSet(_) => format!("{rs}.update({is}, {vs})"),
                _ => format!("dafny_seq_update({rs}, {is}, {vs})"),
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let rs = match ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Array { .. } => format!("{}.borrow().as_slice()", rust_expr(ctx, receiver)),
                _ => format!("&{}", rust_expr(ctx, receiver)),
            };
            let ss = start
                .as_ref()
                .map_or_else(|| "0_i128".to_owned(), |s| rust_expr(ctx, s));
            let es = end
                .as_ref()
                .map_or_else(|| "i128::MAX".to_owned(), |e| rust_expr(ctx, e));
            format!("dafny_seq_slice({rs}, {ss}, {es})")
        }
        TypedExprKind::MapMember { receiver, member } => {
            let rs = rust_expr(ctx, receiver);
            match member {
                bayleaf_resolve::hir::MapMemberKind::Keys => {
                    format!("{rs}.keys().cloned().collect::<BTreeSet<_>>()")
                }
                bayleaf_resolve::hir::MapMemberKind::Values => {
                    format!("{rs}.values().cloned().collect::<BTreeSet<_>>()")
                }
                bayleaf_resolve::hir::MapMemberKind::Items => {
                    format!("{rs}.into_iter().collect::<BTreeSet<_>>()")
                }
            }
        }
        TypedExprKind::RealFloor(inner) => format!("({}.0.floor() as i128)", rust_expr(ctx, inner)),
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            format!(
                "if {} {{ {} }} else {{ {} }}",
                rust_expr(ctx, cond),
                rust_expr(ctx, then_branch),
                rust_expr(ctx, else_branch)
            )
        }
        TypedExprKind::Let {
            is_such_that,
            vars,
            rhs,
            body,
            ..
        } => rust_let_expr(ctx, *is_such_that, vars, rhs, body),
        TypedExprKind::Match { scrutinee, cases } => {
            let sc = rust_expr(ctx, scrutinee);
            let mut arms = Vec::with_capacity(cases.len() + 1);
            let mut has_wildcard = false;
            for c in cases {
                if matches!(
                    c.pattern,
                    TypedPattern::Wildcard(_, _) | TypedPattern::Var(_)
                ) {
                    has_wildcard = true;
                }
                let mut boxed_vars = Vec::new();
                let mut guards = Vec::new();
                let mut extracts = Vec::new();
                let p =
                    rust_pattern_arm(ctx, &c.pattern, &mut boxed_vars, &mut guards, &mut extracts);
                let b = rust_expr(ctx, &c.body);
                let arm_guard = if guards.is_empty() {
                    String::new()
                } else {
                    format!(" if {}", guards.join(" && "))
                };
                if boxed_vars.is_empty() && extracts.is_empty() {
                    arms.push(format!("{p}{arm_guard} => {b}"));
                } else {
                    let mut arm_body = String::from("{ ");
                    for bv in boxed_vars {
                        let _ = write!(arm_body, "let {bv} = *{bv}; ");
                    }
                    for ex in extracts {
                        let _ = write!(arm_body, "{ex} ");
                    }
                    let _ = write!(arm_body, "{b} }}");
                    arms.push(format!("{p}{arm_guard} => {arm_body}"));
                }
            }
            if !has_wildcard {
                arms.push("_ => unreachable!()".to_owned());
            }
            format!("match ({sc}) {{ {} }}", arms.join(", "))
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => {
            let fname = sanitize_ident(field, RUST_RESERVED);
            if matches!(receiver.kind, TypedExprKind::This) {
                format!("self.{fname}.clone()")
            } else {
                format!("{}.borrow().{fname}.clone()", rust_expr(ctx, receiver))
            }
        }
        TypedExprKind::ArrayLength { receiver, .. } => {
            format!("({}.borrow().len() as i128)", rust_expr(ctx, receiver))
        }
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            type_args,
            args,
        } => {
            let Some(cid) = class_id else {
                return "DafnyRef::null()".to_owned();
            };
            let cname = ctx.ty_name(*cid);
            ctor_id.as_ref().map_or_else(
                || format!("DafnyRef::new({cname}::default())"),
                |ctor| {
                    let m_hir = ctx.cp.methods.get(ctor).copied();
                    if m_hir.is_some_and(|m| m.is_ghost) {
                        return "DafnyRef::null()".to_owned();
                    }
                    let mname = ctx.method_name(*ctor);
                    let mut cargs = rust_tp_default_args(
                        ctx,
                        m_hir.map_or(&[][..], |m| m.type_params.as_slice()),
                        type_args,
                    );
                    cargs.extend(
                        args.iter()
                            .enumerate()
                            .filter(|(idx, _)| {
                                m_hir.is_none_or(|m| m.params.get(*idx).is_none_or(|p| !p.is_ghost))
                            })
                            .map(|(_, a)| rust_expr(ctx, a)),
                    );
                    let targs =
                        turbofish_suffix(ctx, m_hir.map_or(0, |m| m.type_params.len()), type_args);
                    format!(
                        "{{ let _obj = DafnyRef::new({cname}::default()); _obj.borrow_mut().{mname}{targs}({}); _obj }}",
                        cargs.join(", ")
                    )
                },
            )
        }
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => {
            if dims.is_empty() {
                init.as_ref().map_or_else(
                    || "DafnyRef::new(Vec::new())".to_owned(),
                    |e| format!("DafnyRef::new({})", rust_expr(ctx, e)),
                )
            } else {
                let d0 = dims
                    .first()
                    .map_or_else(|| "0_i128".to_owned(), |d| rust_expr(ctx, d));
                match init.as_deref() {
                    Some(e) if matches!(ctx.cp.unwrap_ty(&e.ty), Ty::Seq(_)) => {
                        format!("DafnyRef::new(({}).clone())", rust_expr(ctx, e))
                    }
                    Some(e) if matches!(ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. }) => {
                        let f_s = rust_expr(ctx, e);
                        format!(
                            "DafnyRef::new({{ let _n = usize::try_from({d0}).unwrap_or(0); let _f = {f_s}; (0.._n).map(|_i| _f(_i as i128)).collect::<Vec<_>>() }})"
                        )
                    }
                    _ => {
                        let val = rust_default(ctx, elem_ty);
                        format!("DafnyRef::new(vec![{val}; usize::try_from({d0}).unwrap_or(0)])")
                    }
                }
            }
        }
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            ..
        } => rust_quantifier(ctx, *kind, binders, range.as_deref(), body),
        TypedExprKind::Lambda { params, body, .. } => {
            let non_ghost: Vec<&VarDeclHir> = params.iter().filter(|p| !p.is_ghost).collect();
            let ptys: Vec<String> = non_ghost.iter().map(|p| rust_ty(ctx, &p.ty)).collect();
            let ps: Vec<String> = non_ghost
                .iter()
                .map(|p| format!("{}: {}", ctx.local_name(p), rust_ty(ctx, &p.ty)))
                .collect();
            let rty = match ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Arrow { ret, .. } => rust_ty(ctx, ret),
                _ => rust_ty(ctx, &body.ty),
            };
            let b = rust_expr(ctx, body);
            format!(
                "DafnyFn::<dyn Fn({}) -> {rty}>(Rc::new(move |{}| {b}))",
                ptys.join(", "),
                ps.join(", ")
            )
        }
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            ..
        } => rust_comprehension(
            ctx,
            *kind,
            binders,
            range.as_deref(),
            term.as_deref(),
            map_val.as_deref(),
        ),
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => {
            let r_s = rust_expr(ctx, receiver);
            let dt_name = ctx.ty_name(*datatype);
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return r_s;
            };
            let upd_map: HashMap<String, String> = updates
                .iter()
                .map(|(k, v)| (sanitize_ident(k, RUST_RESERVED), rust_expr(ctx, v)))
                .collect();
            let mut arms = Vec::new();
            for ctor in &dt.ctors {
                let non_ghost: Vec<String> = ctor
                    .params
                    .iter()
                    .filter(|p| !p.is_ghost)
                    .map(|p| sanitize_ident(&p.name, RUST_RESERVED))
                    .collect();
                if non_ghost.iter().all(|f| !upd_map.contains_key(f)) {
                    continue;
                }
                let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
                let pat = non_ghost.join(", ");
                let ctor_args: Vec<String> = ctor
                    .params
                    .iter()
                    .filter(|p| !p.is_ghost)
                    .map(|p| {
                        let f = sanitize_ident(&p.name, RUST_RESERVED);
                        upd_map.get(&f).map_or_else(
                            || f.clone(),
                            |v| {
                                if is_boxed_dt_field(ctx.cp, &p.ty) {
                                    format!("{f}: Box::new({v})")
                                } else {
                                    format!("{f}: {v}")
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
                return r_s;
            }
            arms.push("_ => unreachable!(\"invalid datatype update\")".to_owned());
            format!("match ({r_s}) {{ {} }}", arms.join(", "))
        }
        TypedExprKind::StmtExpr { .. }
        | TypedExprKind::IsType { .. }
        | TypedExprKind::ArrowRequires { .. }
        | TypedExprKind::ArrowReads { .. }
        | TypedExprKind::Old { .. }
        | TypedExprKind::Fresh { .. }
        | TypedExprKind::Allocated(_)
        | TypedExprKind::Unchanged { .. }
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::PrefixEq { .. }
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => rust_default(ctx, &expr.ty),
    }
}

fn rust_expr_has_self_tail(expr: &TypedExpr, self_id: DefId) -> bool {
    match &expr.kind {
        TypedExprKind::FunctionCall { func, receiver, .. } => {
            *func == self_id
                && receiver
                    .as_ref()
                    .is_none_or(|r| matches!(r.kind, TypedExprKind::This))
        }
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            rust_expr_has_self_tail(then_branch, self_id)
                || rust_expr_has_self_tail(else_branch, self_id)
        }
        TypedExprKind::Match { cases, .. } => cases
            .iter()
            .any(|c| rust_expr_has_self_tail(&c.body, self_id)),
        TypedExprKind::Let {
            is_such_that: false,
            body,
            ..
        } => rust_expr_has_self_tail(body, self_id),
        _ => false,
    }
}

fn emit_rust_tail_continue(ctx: &mut RustCtx<'_>, tt: &RustTailTarget, new_arg_exprs: &[String]) {
    let base = ctx.loop_label_counter;
    ctx.loop_label_counter += new_arg_exprs.len();
    let mut tmps = Vec::with_capacity(new_arg_exprs.len());
    for (idx, val_s) in new_arg_exprs.iter().enumerate() {
        let t = format!("_tr_{}", base + idx);
        ctx.line(&format!("let {t} = {val_s};"));
        tmps.push(t);
    }
    for (p, t) in tt.param_names.iter().zip(tmps.iter()) {
        ctx.line(&format!("{p} = {t};"));
    }
    ctx.line("continue;");
}

fn emit_rust_tail_fn_expr(ctx: &mut RustCtx<'_>, expr: &TypedExpr, tt: &RustTailTarget) {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } if *func == tt.id
            && receiver
                .as_ref()
                .is_none_or(|r| matches!(r.kind, TypedExprKind::This)) =>
        {
            let f_hir = ctx.cp.functions.get(func).copied();
            let mut new_vals = Vec::new();
            for (idx, a) in args.iter().enumerate() {
                if f_hir.is_none_or(|f| f.params.get(idx).is_none_or(|p| !p.is_ghost)) {
                    new_vals.push(rust_expr(ctx, a));
                }
            }
            emit_rust_tail_continue(ctx, tt, &new_vals);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = rust_expr(ctx, cond);
            ctx.line(&format!("if {cs} {{"));
            ctx.indent += 1;
            emit_rust_tail_fn_expr(ctx, then_branch, tt);
            ctx.indent -= 1;
            ctx.line("} else {");
            ctx.indent += 1;
            emit_rust_tail_fn_expr(ctx, else_branch, tt);
            ctx.indent -= 1;
            ctx.line("}");
        }
        TypedExprKind::Let {
            is_such_that: false,
            vars,
            rhs,
            body,
            ..
        } => {
            for (v, r) in vars.iter().zip(rhs.iter()) {
                if !v.is_ghost {
                    let vn = ctx.local_name(v);
                    let rs = rust_expr(ctx, r);
                    ctx.line(&format!("let {vn} = {rs};"));
                }
            }
            emit_rust_tail_fn_expr(ctx, body, tt);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            let sc = rust_expr(ctx, scrutinee);
            ctx.line(&format!("match ({sc}) {{"));
            ctx.indent += 1;
            let mut has_wildcard = false;
            for c in cases {
                if matches!(
                    c.pattern,
                    TypedPattern::Wildcard(_, _) | TypedPattern::Var(_)
                ) {
                    has_wildcard = true;
                }
                let mut boxed_vars = Vec::new();
                let mut guards = Vec::new();
                let mut extracts = Vec::new();
                let pat =
                    rust_pattern_arm(ctx, &c.pattern, &mut boxed_vars, &mut guards, &mut extracts);
                let arm_guard = if guards.is_empty() {
                    String::new()
                } else {
                    format!(" if {}", guards.join(" && "))
                };
                ctx.line(&format!("{pat}{arm_guard} => {{"));
                ctx.indent += 1;
                for bv in boxed_vars {
                    ctx.line(&format!("let {bv} = *{bv};"));
                }
                for ex in extracts {
                    ctx.line(&ex);
                }
                emit_rust_tail_fn_expr(ctx, &c.body, tt);
                ctx.indent -= 1;
                ctx.line("}");
            }
            if !has_wildcard {
                ctx.line("_ => unreachable!(),");
            }
            ctx.indent -= 1;
            ctx.line("}");
        }
        _ => {
            let es = rust_expr(ctx, expr);
            ctx.line(&format!("return {es};"));
        }
    }
}

fn emit_rust_domain_loops(
    ctx: &mut RustCtx<'_>,
    binders: &[(LocalId, String, Ty)],
    init_conjuncts: Vec<&TypedExpr>,
    assign_existing: bool,
    inner_body: &mut dyn FnMut(&mut RustCtx<'_>, &[String]) -> String,
) -> Option<String> {
    let extra: Vec<TypedExpr> = binders
        .iter()
        .flat_map(|(id, name, ty)| binder_type_constraints(ctx.cp, *id, name, ty))
        .collect();
    let mut rem = init_conjuncts;
    rem.extend(extra.iter());
    let mut opens: Vec<String> = Vec::new();
    let mut closes: usize = 0;

    for (idx, (bid, bname, bty)) in binders.iter().enumerate() {
        let unbound: HashSet<LocalId> = binders[idx..].iter().map(|(id, _, _)| *id).collect();
        let (dom, next_rem) = extract_binder_domain(&rem, *bid, bty, &unbound, ctx.cp)?;
        rem = next_rem;
        let cand_var = if assign_existing {
            let c = format!("_cand_{}", ctx.loop_label_counter);
            ctx.loop_label_counter += 1;
            c
        } else {
            bname.clone()
        };
        match dom {
            BinderDomain::Collection(coll) => {
                let cs = rust_expr(ctx, coll);
                match ctx.cp.unwrap_ty(&coll.ty) {
                    Ty::Set(_) | Ty::ISet(_) | Ty::Seq(_) => {
                        opens.push(format!("for {cand_var} in ({cs}) {{"));
                        closes += 1;
                    }
                    Ty::MultiSet(_) => {
                        let cnt = format!("_cnt_{}", ctx.loop_label_counter);
                        ctx.loop_label_counter += 1;
                        opens.push(format!(
                            "for ({cand_var}, {cnt}) in ({cs}).0 {{ if {cnt} > 0 {{"
                        ));
                        closes += 2;
                    }
                    Ty::Map(_, _) | Ty::IMap(_, _) => {
                        opens.push(format!("for ({cand_var}, _) in ({cs}) {{"));
                        closes += 1;
                    }
                    _ => return None,
                }
            }
            BinderDomain::IntRange {
                lo,
                lo_inc,
                hi,
                hi_inc,
            } => {
                let lo_s = rust_expr(ctx, lo);
                let start_s = if lo_inc {
                    lo_s
                } else {
                    format!("(({lo_s}) + 1)")
                };
                let hi_s = rust_expr(ctx, hi);
                let hi_var = format!("_hi_{}", ctx.loop_label_counter);
                let first_var = format!("_f_{}", ctx.loop_label_counter);
                ctx.loop_label_counter += 1;
                let cmp = if hi_inc { "<=" } else { "<" };
                opens.push(format!(
                    "let {hi_var}: i128 = {hi_s}; let mut {cand_var}: i128 = {start_s}; let mut {first_var} = true; loop {{ if {first_var} {{ {first_var} = false; }} else {{ {cand_var} += 1; }} if !({cand_var} {cmp} {hi_var}) {{ break; }}"
                ));
                closes += 1;
            }
            BinderDomain::Bool => {
                opens.push(format!("for {cand_var} in [false, true] {{"));
                closes += 1;
            }
            BinderDomain::NullaryDatatype(dt_id) => {
                let dt_name = ctx.ty_name(dt_id);
                let items: Vec<String> = ctx.cp.datatypes.get(&dt_id).map_or_default(|dt| {
                    dt.ctors
                        .iter()
                        .filter(|c| !c.is_ghost)
                        .map(|c| format!("{dt_name}::{}", sanitize_ident(&c.name, RUST_RESERVED)))
                        .collect()
                });
                opens.push(format!("for {cand_var} in [{}] {{", items.join(", ")));
                closes += 1;
            }
        }
        if assign_existing {
            opens.push(format!("{bname} = {cand_var};"));
        }
    }

    let guard_parts: Vec<String> = rem
        .iter()
        .map(|e| format!("({})", rust_expr(ctx, e)))
        .collect();
    let inner = inner_body(ctx, &guard_parts);
    let close_str = "} ".repeat(closes);
    Some(format!("{} {inner} {close_str}", opens.join(" ")))
}

fn rust_let_expr(
    ctx: &mut RustCtx<'_>,
    is_such_that: bool,
    vars: &[VarDeclHir],
    rhs: &[TypedExpr],
    body: &TypedExpr,
) -> String {
    if !is_such_that {
        let mut stmts = String::from("{ ");
        for (v, r) in vars.iter().zip(rhs.iter()) {
            if !v.is_ghost {
                let vn = ctx.local_name(v);
                let rs = rust_expr(ctx, r);
                let _ = write!(stmts, "let {vn} = {rs}; ");
            }
        }
        let bs = rust_expr(ctx, body);
        let _ = write!(stmts, "{bs} }}");
        return stmts;
    }
    let exec_vars: Vec<(LocalId, String, Ty)> = vars
        .iter()
        .filter(|v| !v.is_ghost)
        .map(|v| (v.id, ctx.local_name(v), v.ty.clone()))
        .collect();
    let mut decls = String::from("{ ");
    for (_, name, ty) in &exec_vars {
        let rty = rust_ty(ctx, ty);
        let def = rust_default(ctx, ty);
        let _ = write!(decls, "let mut {name}: {rty} = {def}; ");
    }
    if let Some(pred) = rhs.first()
        && !exec_vars.is_empty()
    {
        let mut conjs = Vec::new();
        collect_conjuncts(pred, &mut conjs);
        let lbl = format!("_st_{}", ctx.loop_label_counter);
        ctx.loop_label_counter += 1;
        if let Some(loops) =
            emit_rust_domain_loops(ctx, &exec_vars, conjs, true, &mut |_ctx, rem| {
                if rem.is_empty() {
                    format!("break '{lbl};")
                } else {
                    format!("if {} {{ break '{lbl}; }}", rem.join(" && "))
                }
            })
        {
            let _ = write!(decls, "'{lbl}: {{ {loops} }} ");
        }
    }
    let bs = rust_expr(ctx, body);
    let _ = write!(decls, "{bs} }}");
    decls
}

fn rust_comprehension(
    ctx: &mut RustCtx<'_>,
    kind: CompKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: Option<&TypedExpr>,
    map_val: Option<&TypedExpr>,
) -> String {
    let exec_binders: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, ctx.local_name(b), b.ty.clone()))
        .collect();
    let is_map = matches!(kind, CompKind::Map | CompKind::Imap);
    let empty = if is_map {
        "BTreeMap::new()"
    } else {
        "BTreeSet::new()"
    };
    if exec_binders.is_empty() {
        return empty.to_owned();
    }
    let mut conjs = Vec::new();
    if let Some(r) = range {
        collect_conjuncts(r, &mut conjs);
    }
    let binder_key = || -> String {
        if exec_binders.len() == 1 {
            format!("{}.clone()", exec_binders[0].1)
        } else {
            let names: Vec<String> = exec_binders
                .iter()
                .map(|(_, n, _)| format!("{n}.clone()"))
                .collect();
            format!("({})", names.join(", "))
        }
    };
    emit_rust_domain_loops(ctx, &exec_binders, conjs, false, &mut |ctx, rem| {
        let item_push = if is_map {
            let k = term.map_or_else(binder_key, |t| rust_expr(ctx, t));
            let v = map_val.map_or_else(|| "Default::default()".to_owned(), |e| rust_expr(ctx, e));
            format!("_acc.insert({k}, {v});")
        } else {
            let elem = term.map_or_else(binder_key, |t| rust_expr(ctx, t));
            format!("_acc.insert({elem});")
        };
        wrap_rust_rem_guard(rem, &item_push)
    })
    .map_or_else(
        || empty.to_owned(),
        |loops| format!("{{ let mut _acc = {empty}; {loops} _acc }}"),
    )
}

fn rust_quantifier(
    ctx: &mut RustCtx<'_>,
    kind: QuantKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &TypedExpr,
) -> String {
    let exec_binders: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, ctx.local_name(b), b.ty.clone()))
        .collect();
    let fallback = match kind {
        QuantKind::Forall => "true",
        QuantKind::Exists => "false",
    };
    if exec_binders.is_empty() {
        return rust_expr(ctx, body);
    }
    let (conjs, check_expr) = quantifier_domain_parts(kind, range, body);

    let lbl = format!("_q_{}", ctx.loop_label_counter);
    ctx.loop_label_counter += 1;
    let res_var = format!("_qr_{}", ctx.loop_label_counter);
    ctx.loop_label_counter += 1;
    emit_rust_domain_loops(ctx, &exec_binders, conjs, false, &mut |ctx, rem| {
        let mut parts = rem.to_vec();
        match (kind, check_expr) {
            (QuantKind::Forall, Some(b)) => {
                let bs = rust_expr(ctx, b);
                if parts.is_empty() {
                    format!("if !({bs}) {{ {res_var} = false; break '{lbl}; }}")
                } else {
                    format!(
                        "if ({}) && !({bs}) {{ {res_var} = false; break '{lbl}; }}",
                        parts.join(" && ")
                    )
                }
            }
            (QuantKind::Exists, ce) => {
                if let Some(b) = ce {
                    parts.push(format!("({})", rust_expr(ctx, b)));
                }
                if parts.is_empty() {
                    format!("{res_var} = true; break '{lbl};")
                } else {
                    format!(
                        "if {} {{ {res_var} = true; break '{lbl}; }}",
                        parts.join(" && ")
                    )
                }
            }
            _ => String::new(),
        }
    })
    .map_or_else(
        || fallback.to_owned(),
        |loops| format!("{{ let mut {res_var} = {fallback}; '{lbl}: {{ {loops} }} {res_var} }}"),
    )
}

fn rust_mask_bv(expr_s: &str, ty: &Ty, cp: &CompiledProgram<'_>) -> String {
    if let Ty::BitVec(w) = cp.unwrap_ty(ty) {
        if *w == 0 {
            "0_i128".to_owned()
        } else if *w < 127 {
            format!("(({expr_s}) & ((1_i128 << {w}) - 1))")
        } else if *w == 127 {
            format!("(({expr_s}) & i128::MAX)")
        } else {
            expr_s.to_owned()
        }
    } else {
        expr_s.to_owned()
    }
}

fn rust_tp_default_args(
    ctx: &mut RustCtx<'_>,
    tps: &[bayleaf_resolve::hir::TypeParamHir],
    type_args: &[Ty],
) -> Vec<String> {
    tps.iter()
        .enumerate()
        .filter(|(_, tp)| tp.is_auto_init)
        .map(|(idx, _)| {
            type_args.get(idx).map_or_else(
                || "Default::default()".to_owned(),
                |ta| rust_default(ctx, ta),
            )
        })
        .collect()
}

fn rust_binary(ctx: &mut RustCtx<'_>, op: BinOp, left: &TypedExpr, right: &TypedExpr) -> String {
    let ls = rust_expr(ctx, left);
    let rs = rust_expr(ctx, right);
    let lty = ctx.cp.unwrap_ty(&left.ty);
    match op {
        BinOp::Implies => format!("(!({ls}) || ({rs}))"),
        BinOp::Explies => format!("(({ls}) || !({rs}))"),
        BinOp::And => format!("(({ls}) && ({rs}))"),
        BinOp::Or => format!("(({ls}) || ({rs}))"),
        BinOp::Equiv | BinOp::Eq => format!("(({ls}) == ({rs}))"),
        BinOp::Neq => format!("(({ls}) != ({rs}))"),
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => rust_cmp_binary(op, lty, &ls, &rs),
        BinOp::Disjoint => format!("({ls}.is_disjoint(&{rs}))"),
        BinOp::In => match ctx.cp.unwrap_ty(&right.ty) {
            Ty::Seq(_) | Ty::MultiSet(_) | Ty::Set(_) | Ty::ISet(_) => {
                format!("({rs}.contains(&({ls})))")
            }
            Ty::Map(_, _) | Ty::IMap(_, _) => format!("({rs}.contains_key(&({ls})))"),
            _ => "false".to_owned(),
        },
        BinOp::NotIn => match ctx.cp.unwrap_ty(&right.ty) {
            Ty::Seq(_) | Ty::MultiSet(_) | Ty::Set(_) | Ty::ISet(_) => {
                format!("!({rs}.contains(&({ls})))")
            }
            Ty::Map(_, _) | Ty::IMap(_, _) => format!("!({rs}.contains_key(&({ls})))"),
            _ => "true".to_owned(),
        },
        BinOp::Add => match lty {
            Ty::Char => format!(
                "char::from_u32((({ls}) as u32).wrapping_add(({rs}) as u32)).unwrap_or('\\0')"
            ),
            Ty::Seq(_) => format!("dafny_seq_concat({ls}, {rs})"),
            Ty::Set(_) | Ty::ISet(_) => format!("dafny_set_union({ls}, {rs})"),
            Ty::MultiSet(_) => format!("({ls}.union(&{rs}))"),
            Ty::Map(_, _) | Ty::IMap(_, _) => format!("dafny_map_union({ls}, {rs})"),
            Ty::BitVec(_) => rust_mask_bv(&format!("({ls}).wrapping_add({rs})"), &left.ty, ctx.cp),
            _ => format!("(({ls}) + ({rs}))"),
        },
        BinOp::Sub => match lty {
            Ty::Char => format!(
                "char::from_u32((({ls}) as u32).wrapping_sub(({rs}) as u32)).unwrap_or('\\0')"
            ),
            Ty::Set(_) | Ty::ISet(_) => format!("dafny_set_diff(&({ls}), &({rs}))"),
            Ty::MultiSet(_) => format!("({ls}.diff(&{rs}))"),
            Ty::Map(_, _) | Ty::IMap(_, _) => format!("dafny_map_diff({ls}, {rs})"),
            Ty::BitVec(_) => rust_mask_bv(&format!("({ls}).wrapping_sub({rs})"), &left.ty, ctx.cp),
            _ => format!("(({ls}) - ({rs}))"),
        },
        BinOp::Mul => match lty {
            Ty::Set(_) | Ty::ISet(_) => format!("dafny_set_inter(&({ls}), &({rs}))"),
            Ty::MultiSet(_) => format!("({ls}.inter(&{rs}))"),
            Ty::BitVec(_) => rust_mask_bv(&format!("({ls}).wrapping_mul({rs})"), &left.ty, ctx.cp),
            _ => format!("(({ls}) * ({rs}))"),
        },
        BinOp::Div => match lty {
            Ty::Real => format!("(({ls}) / ({rs}))"),
            _ => format!("dafny_div({ls}, {rs})"),
        },
        BinOp::Mod => format!("dafny_mod({ls}, {rs})"),
        BinOp::ShiftLeft => {
            if matches!(lty, Ty::BitVec(_)) {
                rust_mask_bv(
                    &format!("({ls}).wrapping_shl(u32::try_from({rs}).unwrap_or(0))"),
                    &left.ty,
                    ctx.cp,
                )
            } else {
                format!("(({ls}) << ({rs}))")
            }
        }
        BinOp::ShiftRight => format!("(({ls}) >> ({rs}))"),
        BinOp::BitAnd => format!("(({ls}) & ({rs}))"),
        BinOp::BitOr => format!("(({ls}) | ({rs}))"),
        BinOp::BitXor => format!("(({ls}) ^ ({rs}))"),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => "true".to_owned(),
    }
}

fn rust_cmp_binary(op: BinOp, lty: &Ty, ls: &str, rs: &str) -> String {
    match op {
        BinOp::Lt => match lty {
            Ty::Seq(_) => format!("({ls}.len() < {rs}.len() && {rs}.starts_with(&{ls}))"),
            Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_) => {
                format!("({ls}.len() < {rs}.len() && {ls}.is_subset(&{rs}))")
            }
            _ => format!("(({ls}) < ({rs}))"),
        },
        BinOp::Le => match lty {
            Ty::Seq(_) => format!("({ls}.len() <= {rs}.len() && {rs}.starts_with(&{ls}))"),
            Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_) => format!("({ls}.is_subset(&{rs}))"),
            _ => format!("(({ls}) <= ({rs}))"),
        },
        BinOp::Gt => match lty {
            Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_) => {
                format!("({ls}.len() > {rs}.len() && {ls}.is_superset(&{rs}))")
            }
            _ => format!("(({ls}) > ({rs}))"),
        },
        BinOp::Ge => match lty {
            Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_) => format!("({ls}.is_superset(&{rs}))"),
            _ => format!("(({ls}) >= ({rs}))"),
        },
        _ => "false".to_owned(),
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

fn is_boxed_dt_field(cp: &CompiledProgram<'_>, ty: &Ty) -> bool {
    matches!(cp.unwrap_ty(ty), Ty::Datatype { .. })
}

fn phantom_tuple_ty(tps: &[bayleaf_resolve::hir::TypeParamHir]) -> Option<String> {
    match tps.len() {
        0 => None,
        1 => Some(format!(
            "({},)",
            sanitize_ident(&tps[0].name, RUST_RESERVED)
        )),
        _ => {
            let ps: Vec<String> = tps
                .iter()
                .map(|tp| sanitize_ident(&tp.name, RUST_RESERVED))
                .collect();
            Some(format!("({})", ps.join(", ")))
        }
    }
}

fn has_unused_dt_type_param(cp: &CompiledProgram<'_>, dt: &DatatypeHir) -> bool {
    fn mentions_tp(cp: &CompiledProgram<'_>, ty: &Ty, dt_id: DefId, name: &str) -> bool {
        match cp.unwrap_ty(ty) {
            Ty::TypeParam { name: tp_name, .. } => tp_name == name,
            Ty::Seq(i) | Ty::Set(i) | Ty::ISet(i) | Ty::MultiSet(i) | Ty::Array { elem: i, .. } => {
                mentions_tp(cp, i, dt_id, name)
            }
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                mentions_tp(cp, k, dt_id, name) || mentions_tp(cp, v, dt_id, name)
            }
            Ty::Tuple(ts) => ts
                .iter()
                .filter(|t| !matches!(t, Ty::Ghost(_)))
                .any(|t| mentions_tp(cp, t, dt_id, name)),
            Ty::Datatype { id, args, .. } => {
                *id != dt_id && args.iter().any(|a| mentions_tp(cp, a, dt_id, name))
            }
            Ty::Class { args, .. } | Ty::Trait { args, .. } => {
                args.iter().any(|a| mentions_tp(cp, a, dt_id, name))
            }
            Ty::Arrow { params, ret, .. } => {
                params
                    .iter()
                    .filter(|p| !matches!(p, Ty::Ghost(_)))
                    .any(|p| mentions_tp(cp, p, dt_id, name))
                    || mentions_tp(cp, ret, dt_id, name)
            }
            _ => false,
        }
    }

    dt.type_params.iter().any(|tp| {
        !dt.ctors.iter().any(|c| {
            c.params
                .iter()
                .filter(|p| !p.is_ghost)
                .any(|p| mentions_tp(cp, &p.ty, dt.id, &tp.name))
        })
    })
}

fn ty_safe_for_turbofish<S: std::hash::BuildHasher>(
    cp: &CompiledProgram<'_>,
    ty: &Ty,
    in_scope: &HashSet<String, S>,
) -> bool {
    match cp.unwrap_ty(ty) {
        Ty::Bool | Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal | Ty::Real | Ty::Char => true,
        Ty::Seq(i) | Ty::Set(i) | Ty::ISet(i) | Ty::MultiSet(i) | Ty::Array { elem: i, .. } => {
            ty_safe_for_turbofish(cp, i, in_scope)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_safe_for_turbofish(cp, k, in_scope) && ty_safe_for_turbofish(cp, v, in_scope)
        }
        Ty::Tuple(ts) => ts
            .iter()
            .filter(|t| !matches!(t, Ty::Ghost(_)))
            .all(|t| ty_safe_for_turbofish(cp, t, in_scope)),
        Ty::Datatype { args, .. } | Ty::Class { args, .. } => {
            args.iter().all(|a| ty_safe_for_turbofish(cp, a, in_scope))
        }
        Ty::TypeParam { name, .. } => in_scope.contains(&sanitize_ident(name, RUST_RESERVED)),
        _ => false,
    }
}

fn turbofish_suffix(ctx: &RustCtx<'_>, expected_arity: usize, type_args: &[Ty]) -> String {
    if expected_arity == 0
        || type_args.len() != expected_arity
        || !type_args
            .iter()
            .all(|t| ty_safe_for_turbofish(ctx.cp, t, &ctx.in_scope_type_params))
    {
        return String::new();
    }
    let ps: Vec<String> = type_args.iter().map(|t| rust_ty(ctx, t)).collect();
    format!("::<{}>", ps.join(", "))
}

fn pattern_has_vars(pat: &TypedPattern) -> bool {
    match pat {
        TypedPattern::Wildcard(_, _) | TypedPattern::Lit(_) => false,
        TypedPattern::Var(_) => true,
        TypedPattern::Ctor { args, .. } => args.iter().any(pattern_has_vars),
        TypedPattern::Tuple { elems, .. } => elems.iter().any(pattern_has_vars),
        TypedPattern::Or { left, right, .. } => pattern_has_vars(left) || pattern_has_vars(right),
    }
}

fn rust_pat_cond(ctx: &mut RustCtx<'_>, ref_expr: &str, pat: &TypedPattern) -> String {
    match pat {
        TypedPattern::Wildcard(_, _) | TypedPattern::Var(_) => "true".to_owned(),
        TypedPattern::Lit(e) => format!("(*{ref_expr}) == ({})", rust_expr(ctx, e)),
        TypedPattern::Or { left, right, .. } => format!(
            "(({}) || ({}))",
            rust_pat_cond(ctx, ref_expr, left),
            rust_pat_cond(ctx, ref_expr, right)
        ),
        TypedPattern::Tuple { elems, ty, .. } => {
            let cs: Vec<String> = if let Some(ids) = compiled_tuple_indices(ctx.cp, ty) {
                ids.into_iter()
                    .enumerate()
                    .filter_map(|(ci, oi)| elems.get(oi).map(|e| (ci, e)))
                    .filter(|(_, e)| {
                        !matches!(e, TypedPattern::Wildcard(_, _) | TypedPattern::Var(_))
                    })
                    .map(|(ci, e)| rust_pat_cond(ctx, &format!("(&({ref_expr}).{ci})"), e))
                    .collect()
            } else {
                elems
                    .iter()
                    .enumerate()
                    .filter(|(_, e)| {
                        !matches!(e, TypedPattern::Wildcard(_, _) | TypedPattern::Var(_))
                    })
                    .map(|(i, e)| rust_pat_cond(ctx, &format!("(&({ref_expr}).{i})"), e))
                    .collect()
            };
            if cs.is_empty() {
                "true".to_owned()
            } else {
                cs.join(" && ")
            }
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = ctx.ty_name(*datatype);
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return "false".to_owned();
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return "false".to_owned();
            };
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            if ctor.params.iter().all(|p| p.is_ghost) {
                format!("matches!({ref_expr}, {dt_name}::{cname})")
            } else {
                let mut conds = vec![format!("matches!({ref_expr}, {dt_name}::{cname} {{ .. }})")];
                for (f, p) in ctor
                    .params
                    .iter()
                    .zip(args.iter())
                    .filter(|(p, _)| !p.is_ghost)
                {
                    if !matches!(p, TypedPattern::Wildcard(_, _) | TypedPattern::Var(_)) {
                        let fn_id = sanitize_ident(&f.name, RUST_RESERVED);
                        let sub_tmp = format!("_sub_{}", ctx.loop_label_counter);
                        ctx.loop_label_counter += 1;
                        let inner_ref = if is_boxed_dt_field(ctx.cp, &f.ty) {
                            format!("{sub_tmp}.as_ref()")
                        } else {
                            sub_tmp.clone()
                        };
                        let sc = rust_pat_cond(ctx, &inner_ref, p);
                        conds.push(format!(
                            "match {ref_expr} {{ {dt_name}::{cname} {{ ref {fn_id}, .. }} => {{ let {sub_tmp} = {fn_id}; {sc} }}, _ => false }}"
                        ));
                    }
                }
                conds.join(" && ")
            }
        }
    }
}

fn rust_pat_extract_stmts(
    ctx: &mut RustCtx<'_>,
    val_expr: &str,
    pat: &TypedPattern,
    out: &mut Vec<String>,
) {
    match pat {
        TypedPattern::Wildcard(_, _) | TypedPattern::Lit(_) => {}
        TypedPattern::Var(v) => out.push(format!("let {} = {val_expr};", ctx.local_name(v))),
        TypedPattern::Tuple { elems, ty, .. } => {
            if let Some(ids) = compiled_tuple_indices(ctx.cp, ty) {
                for (ci, oi) in ids.into_iter().enumerate() {
                    if let Some(e) = elems.get(oi) {
                        rust_pat_extract_stmts(ctx, &format!("({val_expr}).{ci}"), e, out);
                    }
                }
            } else {
                for (i, e) in elems.iter().enumerate() {
                    rust_pat_extract_stmts(ctx, &format!("({val_expr}).{i}"), e, out);
                }
            }
        }
        TypedPattern::Or { left, .. } => rust_pat_extract_stmts(ctx, val_expr, left, out),
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let dt_name = ctx.ty_name(*datatype);
            let Some(dt) = ctx.cp.datatypes.get(datatype) else {
                return;
            };
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return;
            };
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            let mut field_binds = Vec::new();
            let mut subs = Vec::new();
            for (f, p) in ctor
                .params
                .iter()
                .zip(args.iter())
                .filter(|(p, _)| !p.is_ghost)
            {
                if !pattern_has_vars(p) {
                    continue;
                }
                let fn_id = sanitize_ident(&f.name, RUST_RESERVED);
                let tmp = format!("_ex_{}", ctx.loop_label_counter);
                ctx.loop_label_counter += 1;
                field_binds.push(format!("{fn_id}: {tmp}"));
                let val_next = if is_boxed_dt_field(ctx.cp, &f.ty) {
                    format!("(*{tmp})")
                } else {
                    tmp
                };
                subs.push((val_next, p));
            }
            if subs.is_empty() {
                return;
            }
            let base = ctx.loop_label_counter;
            ctx.loop_label_counter += subs.len();
            let ev_names: Vec<String> = (0..subs.len())
                .map(|i| format!("_ev_{}", base + i))
                .collect();
            let rhs_vals: Vec<String> = subs.iter().map(|(v, _)| v.clone()).collect();
            let pat_inner = field_binds.join(", ");
            if subs.len() == 1 {
                out.push(format!(
                    "let {} = match ({val_expr}) {{ {dt_name}::{cname} {{ {pat_inner}, .. }} => {}, _ => unreachable!() }};",
                    ev_names[0], rhs_vals[0]
                ));
            } else {
                out.push(format!(
                    "let ({}) = match ({val_expr}) {{ {dt_name}::{cname} {{ {pat_inner}, .. }} => ({}), _ => unreachable!() }};",
                    ev_names.join(", "),
                    rhs_vals.join(", ")
                ));
            }
            for (ev, (_, sub_p)) in ev_names.into_iter().zip(subs) {
                rust_pat_extract_stmts(ctx, &ev, sub_p, out);
            }
        }
    }
}

fn emit_rust_such_that_multi(
    ctx: &mut RustCtx<'_>,
    vars: &[(LocalId, String, Ty)],
    pred: &TypedExpr,
) {
    let mut conjs = Vec::new();
    collect_conjuncts(pred, &mut conjs);
    let lbl = format!("_st_{}", ctx.loop_label_counter);
    ctx.loop_label_counter += 1;
    if let Some(loops) = emit_rust_domain_loops(ctx, vars, conjs, true, &mut |_ctx, rem| {
        if rem.is_empty() {
            format!("break '{lbl};")
        } else {
            format!("if {} {{ break '{lbl}; }}", rem.join(" && "))
        }
    }) {
        ctx.line(&format!("'{lbl}: {{ {loops} }}"));
    }
}

fn rust_fn_value(
    ctx: &mut RustCtx<'_>,
    f: &FunctionHir,
    expr_ty: &Ty,
    receiver: Option<&TypedExpr>,
    type_args: &[Ty],
    mut cargs: Vec<String>,
) -> String {
    let fname = ctx.fn_name(f.id);
    let (ptys, pbinds, rty): (Vec<String>, Vec<String>, String) = if let Ty::Arrow {
        params: ap,
        ret: ar,
        ..
    } = ctx.cp.unwrap_ty(expr_ty)
    {
        let non_ghost_ap: Vec<&Ty> = ap.iter().filter(|t| !matches!(t, Ty::Ghost(_))).collect();
        let ptys = non_ghost_ap.iter().map(|t| rust_ty(ctx, t)).collect();
        let pbinds = non_ghost_ap
            .iter()
            .enumerate()
            .map(|(i, t)| format!("_p{i}: {}", rust_ty(ctx, t)))
            .collect();
        (ptys, pbinds, rust_ty(ctx, ar))
    } else {
        let mut ptys = Vec::new();
        let mut pbinds = Vec::new();
        for p in &f.params {
            if !p.is_ghost {
                let t = rust_ty(ctx, &p.ty);
                pbinds.push(format!("_p{}: {t}", ptys.len()));
                ptys.push(t);
            }
        }
        (ptys, pbinds, rust_ty(ctx, &f.return_ty))
    };
    let arg_names: Vec<String> = (0..ptys.len()).map(|i| format!("_p{i}")).collect();
    cargs.extend(arg_names);
    let targs = turbofish_suffix(ctx, f.type_params.len(), type_args);
    let sig = format!("dyn Fn({}) -> {rty}", ptys.join(", "));
    if let Some(oid) = f.enclosing_datatype
        && !f.is_static
        && ctx.cp.newtypes.contains_key(&oid)
    {
        let rs = if let Some(r) = receiver {
            rust_expr(ctx, r)
        } else {
            ctx.this_override
                .as_deref()
                .unwrap_or("_this.clone()")
                .to_owned()
        };
        let mut all_args = vec!["_r.clone()".to_owned()];
        all_args.extend(cargs);
        format!(
            "{{ let _r = ({rs}).clone(); DafnyFn::<{sig}>(Rc::new(move |{}| {}::{fname}{targs}({}))) }}",
            pbinds.join(", "),
            ctx.ty_name(oid),
            all_args.join(", ")
        )
    } else if !f.is_static
        && let Some(recv) = receiver
    {
        if matches!(recv.kind, TypedExprKind::This) {
            format!(
                "DafnyFn::<{sig}>(Rc::new(move |{}| self.{fname}{targs}({})))",
                pbinds.join(", "),
                cargs.join(", ")
            )
        } else if matches!(ctx.cp.unwrap_ty(&recv.ty), Ty::Datatype { .. }) {
            let rs = rust_expr(ctx, recv);
            format!(
                "{{ let _r = ({rs}).clone(); DafnyFn::<{sig}>(Rc::new(move |{}| _r.{fname}{targs}({}))) }}",
                pbinds.join(", "),
                cargs.join(", ")
            )
        } else {
            let rs = rust_expr(ctx, recv);
            format!(
                "{{ let _r = ({rs}).clone(); DafnyFn::<{sig}>(Rc::new(move |{}| _r.borrow().{fname}{targs}({}))) }}",
                pbinds.join(", "),
                cargs.join(", ")
            )
        }
    } else if !f.is_static && f.enclosing_datatype.is_some() {
        format!(
            "DafnyFn::<{sig}>(Rc::new(move |{}| self.{fname}{targs}({})))",
            pbinds.join(", "),
            cargs.join(", ")
        )
    } else if let Some(oid) = f.enclosing_datatype {
        format!(
            "DafnyFn::<{sig}>(Rc::new(move |{}| {}::{fname}{targs}({})))",
            pbinds.join(", "),
            ctx.ty_name(oid),
            cargs.join(", ")
        )
    } else {
        format!(
            "DafnyFn::<{sig}>(Rc::new(move |{}| {fname}{targs}({})))",
            pbinds.join(", "),
            cargs.join(", ")
        )
    }
}

fn parse_rust_int_u128(s: &str) -> std::option::Option<u128> {
    let clean: String = s.chars().filter(|&c| c != '_').collect();
    clean
        .strip_prefix("0x")
        .or_else(|| clean.strip_prefix("0X"))
        .map_or_else(
            || clean.parse::<u128>().ok(),
            |hex| u128::from_str_radix(hex, 16).ok(),
        )
}

fn format_method_call_expr(
    ctx: &mut RustCtx<'_>,
    mname: &str,
    targs: &str,
    is_static: bool,
    owner_id: std::option::Option<DefId>,
    receiver: Option<&TypedExpr>,
    compiled_args: Vec<String>,
) -> String {
    if let Some(oid) = owner_id
        && !is_static
        && ctx.cp.newtypes.contains_key(&oid)
    {
        let oname = ctx.ty_name(oid);
        let recv_s = if let Some(r) = receiver {
            rust_expr(ctx, r)
        } else {
            ctx.this_override
                .as_deref()
                .unwrap_or("_this.clone()")
                .to_owned()
        };
        let mut all_args = vec![recv_s];
        all_args.extend(compiled_args);
        format!("{oname}::{mname}{targs}({})", all_args.join(", "))
    } else if !is_static && let Some(recv) = receiver {
        if matches!(recv.kind, TypedExprKind::This) {
            format!("self.{mname}{targs}({})", compiled_args.join(", "))
        } else {
            let call_id = ctx.loop_label_counter;
            ctx.loop_label_counter += 1;
            let recv_var = format!("_recv_{call_id}");
            let r_s = rust_expr(ctx, recv);
            let is_dt_val = matches!(ctx.cp.unwrap_ty(&recv.ty), Ty::Datatype { .. });
            if is_dt_val {
                ctx.line(&format!("let mut {recv_var} = {r_s};"));
            } else {
                ctx.line(&format!("let {recv_var} = {r_s};"));
            }
            let mut arg_vars = Vec::with_capacity(compiled_args.len());
            for (i, a_s) in compiled_args.iter().enumerate() {
                let av = format!("_arg_{call_id}_{i}");
                ctx.line(&format!("let {av} = {a_s};"));
                arg_vars.push(av);
            }
            if is_dt_val {
                format!("{recv_var}.{mname}{targs}({})", arg_vars.join(", "))
            } else {
                format!(
                    "{recv_var}.borrow_mut().{mname}{targs}({})",
                    arg_vars.join(", ")
                )
            }
        }
    } else if !is_static && owner_id.is_some() {
        format!("self.{mname}{targs}({})", compiled_args.join(", "))
    } else if let Some(oid) = owner_id {
        let oname = ctx.ty_name(oid);
        format!("{oname}::{mname}{targs}({})", compiled_args.join(", "))
    } else {
        format!("{mname}{targs}({})", compiled_args.join(", "))
    }
}

fn rust_int_lit(s: &str) -> String {
    if let std::option::Option::Some(v) = parse_rust_int_u128(s)
        && v > i128::MAX as u128
    {
        return format!("({v}_u128 as i128)");
    }
    format!("{s}_i128")
}

fn wrap_rust_rem_guard(rem: &[String], stmt_s: &str) -> String {
    if rem.is_empty() {
        stmt_s.to_owned()
    } else {
        format!("if {} {{ {stmt_s} }}", rem.join(" && "))
    }
}

fn emit_rust_forall(
    ctx: &mut RustCtx<'_>,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &[TypedStmt],
    ret_vars: &[&VarDeclHir],
) {
    let binder_info: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, ctx.local_name(b), b.ty.clone()))
        .collect();
    let mut conjs = Vec::new();
    if let Some(r) = range {
        collect_conjuncts(r, &mut conjs);
    }
    if let Some((lhs, rhs)) = unwrap_single_assign(body)
        && lhs.len() == 1
        && rhs.len() == 1
        && let TypedAssignRhs::Expr(rhs_e) = &rhs[0]
    {
        match &lhs[0] {
            TypedAssignLhs::Field {
                receiver, field, ..
            } if !matches!(receiver.kind, TypedExprKind::This) => {
                let fa = format!("_fa_{}", ctx.loop_label_counter);
                ctx.loop_label_counter += 1;
                if let Some(loops) =
                    emit_rust_domain_loops(ctx, &binder_info, conjs, false, &mut |ctx, rem| {
                        let rs = rust_expr(ctx, receiver);
                        let vs = rust_expr(ctx, rhs_e);
                        let push = format!("{fa}.push((({rs}).clone(), {vs}));");
                        wrap_rust_rem_guard(rem, &push)
                    })
                {
                    let f_ident = sanitize_ident(field, RUST_RESERVED);
                    ctx.line(&format!("let mut {fa} = Vec::new();"));
                    ctx.line(&loops);
                    ctx.line(&format!(
                        "for (_r, _v) in {fa} {{ _r.borrow_mut().{f_ident} = _v; }}"
                    ));
                }
                return;
            }
            TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                let fa = format!("_fa_{}", ctx.loop_label_counter);
                ctx.loop_label_counter += 1;
                if let Some(loops) =
                    emit_rust_domain_loops(ctx, &binder_info, conjs, false, &mut |ctx, rem| {
                        let rs = rust_expr(ctx, receiver);
                        let i0 = indices.first().map_or_else(
                            || "0_usize".to_owned(),
                            |i| {
                                format!(
                                    "usize::try_from({}).expect(\"array index\")",
                                    rust_expr(ctx, i)
                                )
                            },
                        );
                        let vs = rust_expr(ctx, rhs_e);
                        let push = format!("{fa}.push((({rs}).clone(), {i0}, {vs}));");
                        wrap_rust_rem_guard(rem, &push)
                    })
                {
                    ctx.line(&format!("let mut {fa} = Vec::new();"));
                    ctx.line(&loops);
                    ctx.line(&format!(
                        "for (_r, _i, _v) in {fa} {{ _r.borrow_mut()[_i] = _v; }}"
                    ));
                }
                return;
            }
            _ => {}
        }
    }
    if let Some(loops) = emit_rust_domain_loops(ctx, &binder_info, conjs, false, &mut |ctx, rem| {
        let saved = std::mem::take(&mut ctx.out);
        emit_method_stmt_seq(ctx, body, ret_vars, false);
        let body_s = std::mem::replace(&mut ctx.out, saved);
        wrap_rust_rem_guard(rem, body_s.trim())
    }) {
        ctx.line(&loops);
    }
}
