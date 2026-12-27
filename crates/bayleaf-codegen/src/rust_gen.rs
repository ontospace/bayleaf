use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use bayleaf_core::Span;
use bayleaf_resolve::hir::{
    ClassHir, ConstHir, DatatypeCtorHir, DatatypeFieldHir, DatatypeHir, FunctionHir, MapMemberKind,
    MethodHir, NewtypeHir, TraitHir, TypeParamHir, TypedAssignLhs, TypedAssignRhs, TypedExpr,
    TypedExprKind, TypedMatchCaseExpr, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
    TypedWitness, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::{ArrowKind, BinOp, CompKind, ForDir, QuantKind, UnOp};

use crate::CodegenOptions;
use crate::common::{
    CodeWriter, CodegenCtx, LoopFrame, NamingConfig, RUST_RESERVED, chain_lefts,
    compute_abstract_bodyless_callers, decimal_digits, exec_call_args, exec_ctor_args,
    exec_let_bindings, exec_pattern_ctor_args, exec_return_values, exec_var_decl_inits,
    is_ghost_stmt_in, is_stable_expr,
};
use crate::compile_errors::{Pass, Refusal, keyword};
use crate::dast::{
    BinderDomain, CompiledProgram, SearchLimit, SearchSyntax, arrow_depth,
    binders_type_constraints, choose_grounding_ctor, collect_conjuncts, collect_free_locals,
    collect_ghost_locals, collect_inherited_consts, collect_transitive_traits,
    compiled_tuple_indices, dt_ctor_display_name, empty_collection_quantifier,
    enclosing_takes_tp_args, escape_char_lit, escape_string_lit, expr_has_tail_fn_call,
    expr_uses_this, extract_binder_domain, func_is_callable, infer_enclosing_type_args,
    is_compiled_noop, is_ghost_lhs, is_instance_ref_const, order_emitted_top_consts,
    owner_type_params, quantifier_domain_parts, sanitize_ident, search_needs_limit,
    split_binder_guards, split_type_guards, stmts_have_tail_self_call, tail_call_rewrite_args,
    tail_fn_assign_call, unwrap_single_assign,
};
use crate::forall_order::forall_assignment;
use crate::rust_refusals::is_ghost_witness;
use crate::target_limits::{feature_error, index_bracket, object_without_constructor, origin_of};
use crate::test_main::{TestSyntax, TestTarget, emit_tests};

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
pub(crate) enum ImplKind {
    None,
    Class,
    Datatype,
    Newtype,
}

#[derive(Clone)]
struct RustTailTarget {
    id: DefId,
    ret_ids: Vec<LocalId>,
    ret_ty: Option<Ty>,
    param_names: Vec<String>,
    has_this: bool,
}

pub(crate) struct RustGen<'a> {
    pub(crate) ctx: CodegenCtx<'a>,
    pub(crate) unicode_char: bool,
    pub(crate) impl_kind: ImplKind,
    pub(crate) owner_def_id: Option<DefId>,
    pub(crate) ghost_locals: HashSet<LocalId>,
    pub(crate) hoisted_locals: HashMap<LocalId, String>,
    pub(crate) abstract_dead: HashSet<DefId>,
    pub(crate) type_param_defaults: HashMap<u32, String>,
    pub(crate) in_scope_type_params: HashSet<String>,
    /// The expression for `this`.
    pub(crate) this_override: Option<String>,
    /// Values of a type parameter change to and from `DafnyObject`, not only by name.
    pub(crate) erases_type_params: bool,
    tail_target: Option<RustTailTarget>,
}

impl RustGen<'_> {
    /// Tells if `this` is the trait object in the copy of a trait member for a type.
    fn this_is_trait(&self) -> bool {
        self.this_override.as_deref() == Some("_trait_this.clone()")
    }
}

const RUST_PRELUDE: &str = r#"#![allow(unused, non_snake_case, non_camel_case_types, dead_code, unreachable_code, clippy::all)]
use std::any::Any;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::ops::{Add, Div, Mul, Sub};
use std::rc::Rc;

trait DafnyPrint {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result;
    fn fmt_dafny_raw(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.fmt_dafny(f)
    }
    fn dafny_is_char() -> bool where Self: Sized { false }
    fn dafny_as_char(&self) -> std::option::Option<char> { std::option::Option::None }
}

impl DafnyPrint for bool {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{self}") }
}
impl DafnyPrint for DafnyInt {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self, self.wide()) {
            (Self::B(b), _) => f.write_str(&b.to_dec()),
            (_, v) => write!(f, "{}", v.unwrap_or(0)),
        }
    }
}
impl DafnyPrint for usize {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{self}") }
}
fn write_dafny_char_escaped(ch: char, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match ch {
        '\0' => f.write_str("\\0"),
        '\t' => f.write_str("\\t"),
        '\n' => f.write_str("\\n"),
        '\r' => f.write_str("\\r"),
        '\\' => f.write_str("\\\\"),
        '"' => f.write_str("\\\""),
        '\'' => f.write_str("\\'"),
        _ => write!(f, "{ch}"),
    }
}
impl DafnyPrint for char {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("'")?;
        write_dafny_char_escaped(*self, f)?;
        f.write_str("'")
    }
    fn fmt_dafny_raw(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if DAFNY_UNICODE_CHAR {
            self.fmt_dafny(f)
        } else {
            write!(f, "{self}")
        }
    }
    fn dafny_is_char() -> bool { true }
    fn dafny_as_char(&self) -> std::option::Option<char> { std::option::Option::Some(*self) }
}
fn dafny_default_val<T: Clone + Default + DafnyPrint + 'static>() -> T {
    if T::dafny_is_char() {
        let d: &dyn Any = &'D';
        if let std::option::Option::Some(v) = d.downcast_ref::<T>() {
            return v.clone();
        }
    }
    T::default()
}
enum DafnyCoState<T> {
    Pending(Rc<dyn Fn() -> T>),
    Forced(T),
}
struct DafnyCo<T>(Rc<RefCell<DafnyCoState<T>>>);
impl<T> Clone for DafnyCo<T> {
    fn clone(&self) -> Self { Self(self.0.clone()) }
}
impl<T: Clone + 'static> DafnyCo<T> {
    fn eager(v: T) -> Self { Self(Rc::new(RefCell::new(DafnyCoState::Forced(v)))) }
    fn lazy(f: Rc<dyn Fn() -> T>) -> Self { Self(Rc::new(RefCell::new(DafnyCoState::Pending(f)))) }
    fn force(&self) -> T {
        let f = match &*self.0.borrow() {
            DafnyCoState::Forced(v) => return v.clone(),
            DafnyCoState::Pending(f) => f.clone(),
        };
        let v = f();
        *self.0.borrow_mut() = DafnyCoState::Forced(v.clone());
        v
    }
}
impl<T: Clone + fmt::Debug + 'static> fmt::Debug for DafnyCo<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { self.force().fmt(f) }
}
impl<T: Clone + PartialEq + 'static> PartialEq for DafnyCo<T> {
    fn eq(&self, other: &Self) -> bool { Rc::ptr_eq(&self.0, &other.0) || self.force() == other.force() }
}
impl<T: Clone + Eq + 'static> Eq for DafnyCo<T> {}
impl<T: Clone + PartialOrd + 'static> PartialOrd for DafnyCo<T> {
    fn partial_cmp(&self, other: &Self) -> std::option::Option<Ordering> {
        if Rc::ptr_eq(&self.0, &other.0) { std::option::Option::Some(Ordering::Equal) } else { self.force().partial_cmp(&other.force()) }
    }
}
impl<T: Clone + Ord + 'static> Ord for DafnyCo<T> {
    fn cmp(&self, other: &Self) -> Ordering {
        if Rc::ptr_eq(&self.0, &other.0) { Ordering::Equal } else { self.force().cmp(&other.force()) }
    }
}
impl<T: Default> Default for DafnyCo<T> {
    fn default() -> Self { Self(Rc::new(RefCell::new(DafnyCoState::Forced(T::default())))) }
}
impl<T: Clone + DafnyPrint + 'static> DafnyPrint for DafnyCo<T> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { self.force().fmt_dafny(f) }
}
impl<T: DafnyPrint> DafnyPrint for Rc<T> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { (**self).fmt_dafny(f) }
}
impl<T: DafnyPrint> DafnyPrint for Vec<T> {
    // Dafny's Rust runtime prints a string without quotes also inside another value.
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if T::dafny_is_char() {
            for item in self {
                if let std::option::Option::Some(ch) = item.dafny_as_char() {
                    write!(f, "{ch}")?;
                }
            }
            return Ok(());
        }
        write!(f, "[")?;
        for (i, item) in self.iter().enumerate() {
            if i > 0 { write!(f, ", ")?; }
            item.fmt_dafny(f)?;
        }
        write!(f, "]")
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
        if DAFNY_OPTIMIZE_WRAPPERS {
            self.0.fmt_dafny(f)
        } else {
            write!(f, "(")?;
            self.0.fmt_dafny(f)?;
            write!(f, ")")
        }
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
struct DafnyFmtRaw<'a, T: DafnyPrint>(&'a T);
impl<'a, T: DafnyPrint> fmt::Display for DafnyFmtRaw<'a, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { self.0.fmt_dafny_raw(f) }
}

// Magnitude in base 2^32, least significant limb first, without leading zero limbs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct DafnyBigInt {
    neg: bool,
    d: Vec<u32>,
}
impl DafnyBigInt {
    fn is_zero(&self) -> bool { self.d.is_empty() }
    fn is_one(&self) -> bool { !self.neg && self.d == [1] }
    fn norm(mut self) -> Self {
        while self.d.last() == Some(&0) { self.d.pop(); }
        if self.d.is_empty() { self.neg = false; }
        self
    }
    fn abs(&self) -> Self { Self { neg: false, d: self.d.clone() } }
    fn neg(mut self) -> Self { if !self.d.is_empty() { self.neg = !self.neg; } self }
    fn from_i128(v: i128) -> Self {
        let mut a = v.unsigned_abs();
        let mut d = Vec::with_capacity(4);
        while a > 0 {
            d.push(a as u32);
            a >>= 32;
        }
        Self { neg: v < 0, d }
    }
    fn to_i128(&self) -> std::option::Option<i128> {
        if self.d.len() > 4 { return std::option::Option::None; }
        let a = self.d.iter().rev().fold(0_u128, |acc, &l| (acc << 32) | l as u128);
        if self.neg {
            if a <= 1_u128 << 127 { std::option::Option::Some((a as i128).wrapping_neg()) } else { std::option::Option::None }
        } else {
            i128::try_from(a).ok()
        }
    }
    fn mul_add_small(&mut self, m: u32, a: u32) {
        let mut carry = a as u64;
        for l in &mut self.d {
            let cur = *l as u64 * m as u64 + carry;
            *l = cur as u32;
            carry = cur >> 32;
        }
        if carry > 0 { self.d.push(carry as u32); }
    }
    fn from_dec(neg: bool, s: &str) -> Self {
        let mut out = Self::default();
        let digits: Vec<u32> = s.chars().filter_map(|c| c.to_digit(10)).collect();
        for chunk in digits.chunks(9) {
            let v = chunk.iter().fold(0_u32, |acc, &x| acc * 10 + x);
            out.mul_add_small(10_u32.pow(chunk.len() as u32), v);
        }
        out.neg = neg;
        out.norm()
    }
    fn from_hex(s: &str) -> Self {
        let mut out = Self::default();
        for x in s.chars().filter_map(|c| c.to_digit(16)) { out.mul_add_small(16, x); }
        out.norm()
    }
    fn abs_cmp(&self, o: &Self) -> Ordering {
        self.d.len().cmp(&o.d.len()).then_with(|| self.d.iter().rev().cmp(o.d.iter().rev()))
    }
    fn abs_add(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0_u64;
        for i in 0..n {
            let sum = carry + a.get(i).copied().unwrap_or(0) as u64 + b.get(i).copied().unwrap_or(0) as u64;
            out.push(sum as u32);
            carry = sum >> 32;
        }
        if carry > 0 { out.push(carry as u32); }
        out
    }
    fn abs_sub(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0_i64;
        for i in 0..a.len() {
            let mut diff = a[i] as i64 - b.get(i).copied().unwrap_or(0) as i64 - borrow;
            if diff < 0 { diff += 1 << 32; borrow = 1; } else { borrow = 0; }
            out.push(diff as u32);
        }
        out
    }
    fn add(&self, o: &Self) -> Self {
        if self.neg == o.neg {
            Self { neg: self.neg, d: Self::abs_add(&self.d, &o.d) }.norm()
        } else {
            match self.abs_cmp(o) {
                Ordering::Greater => Self { neg: self.neg, d: Self::abs_sub(&self.d, &o.d) }.norm(),
                Ordering::Less => Self { neg: o.neg, d: Self::abs_sub(&o.d, &self.d) }.norm(),
                Ordering::Equal => Self::default(),
            }
        }
    }
    fn sub(&self, o: &Self) -> Self { self.add(&o.clone().neg()) }
    fn mul(&self, o: &Self) -> Self {
        if self.is_zero() || o.is_zero() { return Self::default(); }
        let mut d = vec![0_u32; self.d.len() + o.d.len()];
        for (i, &a) in self.d.iter().enumerate() {
            let mut carry = 0_u64;
            for (j, &b) in o.d.iter().enumerate() {
                let cur = a as u64 * b as u64 + d[i + j] as u64 + carry;
                d[i + j] = cur as u32;
                carry = cur >> 32;
            }
            d[i + o.d.len()] = carry as u32;
        }
        Self { neg: self.neg != o.neg, d }.norm()
    }
    fn div_u32(&self, m: u32) -> (Self, u32) {
        let mut q = vec![0_u32; self.d.len()];
        let mut rem = 0_u64;
        for (i, &l) in self.d.iter().enumerate().rev() {
            let cur = (rem << 32) | l as u64;
            q[i] = (cur / m as u64) as u32;
            rem = cur % m as u64;
        }
        (Self { neg: self.neg, d: q }.norm(), rem as u32)
    }
    // Quotient and remainder of two numbers that are not negative (Knuth, algorithm D).
    fn div_rem_pos(a: &Self, b: &Self) -> (Self, Self) {
        assert!(!b.is_zero(), "attempt to divide by zero");
        if a.abs_cmp(b) == Ordering::Less { return (Self::default(), a.clone()); }
        if b.d.len() == 1 {
            let (q, r) = a.div_u32(b.d[0]);
            return (q, Self { neg: false, d: vec![r] }.norm());
        }
        let n = b.d.len();
        let sh = b.d[n - 1].leading_zeros();
        let v = b.shl(sh as usize).d;
        let mut u = a.shl(sh as usize).d;
        if u.len() == a.d.len() { u.push(0); }
        let m = u.len() - n - 1;
        let mut q = vec![0_u32; m + 1];
        for j in (0..=m).rev() {
            let num = ((u[j + n] as u64) << 32) | u[j + n - 1] as u64;
            let mut qhat = num / v[n - 1] as u64;
            let mut rhat = num % v[n - 1] as u64;
            while qhat >> 32 != 0 || qhat * v[n - 2] as u64 > ((rhat << 32) | u[j + n - 2] as u64) {
                qhat -= 1;
                rhat += v[n - 1] as u64;
                if rhat >> 32 != 0 { break; }
            }
            let mut borrow = 0_i64;
            let mut carry = 0_u64;
            for i in 0..n {
                let p = qhat * v[i] as u64 + carry;
                carry = p >> 32;
                let t = u[i + j] as i64 - borrow - (p as u32) as i64;
                u[i + j] = t as u32;
                borrow = i64::from(t < 0);
            }
            let t = u[j + n] as i64 - borrow - carry as i64;
            u[j + n] = t as u32;
            if t < 0 {
                qhat -= 1;
                let mut c = 0_u64;
                for i in 0..n {
                    let s = u[i + j] as u64 + v[i] as u64 + c;
                    u[i + j] = s as u32;
                    c = s >> 32;
                }
                u[j + n] = u[j + n].wrapping_add(c as u32);
            }
            q[j] = qhat as u32;
        }
        (Self { neg: false, d: q }.norm(), Self { neg: false, d: u }.norm().shr(sh as usize))
    }
    // Euclidean quotient and remainder: the remainder is never negative.
    fn div_rem_euclid(&self, o: &Self) -> (Self, Self) {
        let (q, r) = Self::div_rem_pos(&self.abs(), &o.abs());
        let q = if self.neg == o.neg { q } else { q.neg() };
        if !self.neg || r.is_zero() { return (q, r); }
        let one = Self::from_i128(1);
        let q = if o.neg { q.add(&one) } else { q.sub(&one) };
        (q, o.abs().sub(&r))
    }
    fn gcd(&self, o: &Self) -> Self {
        let (mut a, mut b) = (self.abs(), o.abs());
        while !b.is_zero() {
            let r = Self::div_rem_pos(&a, &b).1;
            a = b;
            b = r;
        }
        a
    }
    fn shl(&self, n: usize) -> Self {
        if self.is_zero() { return Self::default(); }
        let (limbs, bits) = (n / 32, n % 32);
        let mut d = vec![0_u32; limbs];
        let mut carry = 0_u32;
        for &l in &self.d {
            let cur = (l as u64) << bits;
            d.push(cur as u32 | carry);
            carry = (cur >> 32) as u32;
        }
        d.push(carry);
        Self { neg: self.neg, d }.norm()
    }
    // Shift of a number that is not negative.
    fn shr(&self, n: usize) -> Self {
        let (limbs, bits) = (n / 32, n % 32);
        let mut d = Vec::with_capacity(self.d.len());
        for i in limbs..self.d.len() {
            let hi = self.d.get(i + 1).copied().unwrap_or(0) as u64;
            d.push((((hi << 32) | self.d[i] as u64) >> bits) as u32);
        }
        Self { neg: false, d }.norm()
    }
    fn bitop(&self, o: &Self, f: fn(u32, u32) -> u32) -> Self {
        let n = self.d.len().max(o.d.len());
        let at = |v: &Self, i: usize| v.d.get(i).copied().unwrap_or(0);
        Self { neg: false, d: (0..n).map(|i| f(at(self, i), at(o, i))).collect() }.norm()
    }
    fn to_dec(&self) -> String {
        if self.is_zero() { return "0".to_owned(); }
        let mut parts = Vec::new();
        let mut cur = self.abs();
        while !cur.is_zero() {
            let (q, r) = cur.div_u32(1_000_000_000);
            parts.push(r);
            cur = q;
        }
        let mut s = if self.neg { "-".to_owned() } else { String::new() };
        for (idx, l) in parts.iter().rev().enumerate() {
            if idx == 0 { s.push_str(&l.to_string()); } else { s.push_str(&format!("{l:09}")); }
        }
        s
    }
}
impl PartialOrd for DafnyBigInt {
    fn partial_cmp(&self, o: &Self) -> std::option::Option<Ordering> { std::option::Option::Some(self.cmp(o)) }
}
impl Ord for DafnyBigInt {
    fn cmp(&self, o: &Self) -> Ordering {
        if self.neg != o.neg { return if self.neg { Ordering::Less } else { Ordering::Greater }; }
        if self.neg { o.abs_cmp(self) } else { self.abs_cmp(o) }
    }
}

// An integer of any size. `S` holds each value that fits in an `i64`, `M` each other value that
// fits in an `i128`, and `B` only the values that do not fit in an `i128`. The enum must stay
// small, because most values are in `S`.
#[derive(Debug)]
enum DafnyInt {
    S(i64),
    M(Box<i128>),
    B(Rc<DafnyBigInt>),
}
impl Clone for DafnyInt {
    #[inline(always)]
    fn clone(&self) -> Self { if let Self::S(v) = self { Self::S(*v) } else { self.clone_slow() } }
}
impl DafnyInt {
    #[cold]
    #[inline(never)]
    fn clone_slow(&self) -> Self {
        match self {
            Self::S(v) => Self::S(*v),
            Self::M(v) => Self::M(v.clone()),
            Self::B(v) => Self::B(v.clone()),
        }
    }
    #[cold]
    #[inline(never)]
    fn medium(v: i128) -> Self { Self::M(Box::new(v)) }
    #[inline(always)]
    fn from_i128(v: i128) -> Self {
        if v as i64 as i128 == v { Self::S(v as i64) } else { Self::medium(v) }
    }
    #[inline(always)]
    fn wide(&self) -> std::option::Option<i128> {
        match self {
            Self::S(v) => std::option::Option::Some(*v as i128),
            Self::M(v) => std::option::Option::Some(**v),
            Self::B(_) => std::option::Option::None,
        }
    }
    fn from_big(v: DafnyBigInt) -> Self {
        match v.to_i128() {
            std::option::Option::Some(s) => Self::from_i128(s),
            std::option::Option::None => Self::B(Rc::new(v)),
        }
    }
    fn dec(s: &str) -> Self { Self::from_big(DafnyBigInt::from_dec(false, s)) }
    fn hex(s: &str) -> Self { Self::from_big(DafnyBigInt::from_hex(s)) }
    #[inline(always)]
    fn len_of(n: usize) -> Self { Self::S(n as i64) }
    fn pow2(w: usize) -> Self {
        if w < 127 { Self::from_i128(1 << w) } else { Self::from_big(DafnyBigInt::from_i128(1).shl(w)) }
    }
    fn to_big(&self) -> DafnyBigInt {
        match (self, self.wide()) {
            (_, std::option::Option::Some(v)) => DafnyBigInt::from_i128(v),
            (Self::B(b), _) => (**b).clone(),
            _ => unreachable!(),
        }
    }
    fn from_f64_trunc(v: f64) -> Self {
        let bits = v.to_bits();
        let neg = (bits >> 63) != 0;
        let exp = (((bits >> 52) & 0x7ff) as i32) - 1023 - 52;
        let mant = (1u64 << 52) | (bits & ((1u64 << 52) - 1));
        if ((bits >> 52) & 0x7ff) == 0 || exp < -52 {
            return Self::S(0);
        }
        let m = DafnyBigInt::from_i128(if neg { -(mant as i128) } else { mant as i128 });
        if exp >= 0 {
            Self::from_big(m.shl(exp as usize))
        } else {
            Self::from_big(m.shr((-exp) as usize))
        }
    }
    fn to_f64_rne(&self) -> f64 {
        DafnyReal::rat_to_fp_rne(&self.to_big(), &DafnyBigInt::from_i128(1), 53, 1023, -1074)
    }
    fn to_f32_rne(&self) -> f32 {
        DafnyReal::rat_to_fp_rne(&self.to_big(), &DafnyBigInt::from_i128(1), 24, 127, -149) as f32
    }
    fn is_neg(&self) -> bool {
        match self {
            Self::S(v) => *v < 0,
            Self::M(v) => **v < 0,
            Self::B(b) => b.neg,
        }
    }
    #[inline(always)]
    fn div_euclid(self, o: Self) -> Self {
        if let (Self::S(a), Self::S(b)) = (&self, &o) {
            if *b > 0 { return Self::S(a.div_euclid(*b)); }
        }
        self.div_slow(o)
    }
    #[inline(always)]
    fn rem_euclid(self, o: Self) -> Self {
        if let (Self::S(a), Self::S(b)) = (&self, &o) {
            if *b > 0 { return Self::S(a.rem_euclid(*b)); }
        }
        self.rem_slow(o)
    }
    #[inline(never)]
    fn div_slow(self, o: Self) -> Self {
        if let (std::option::Option::Some(a), std::option::Option::Some(b)) = (self.wide(), o.wide()) {
            assert!(b != 0, "attempt to divide by zero");
            if let std::option::Option::Some(q) = a.checked_div_euclid(b) { return Self::from_i128(q); }
        }
        Self::from_big(self.to_big().div_rem_euclid(&o.to_big()).0)
    }
    #[inline(never)]
    fn rem_slow(self, o: Self) -> Self {
        if let (std::option::Option::Some(a), std::option::Option::Some(b)) = (self.wide(), o.wide()) {
            assert!(b != 0, "attempt to calculate the remainder with a divisor of zero");
            return Self::from_i128(a.checked_rem_euclid(b).unwrap_or(0));
        }
        Self::from_big(self.to_big().div_rem_euclid(&o.to_big()).1)
    }
    #[inline(never)]
    fn cmp_slow(&self, o: &Self) -> Ordering {
        match (self, o) {
            (Self::B(a), Self::B(b)) => a.cmp(b),
            (_, Self::B(b)) => if b.neg { Ordering::Greater } else { Ordering::Less },
            (Self::B(a), _) => if a.neg { Ordering::Less } else { Ordering::Greater },
            _ => self.wide().cmp(&o.wide()),
        }
    }
    // The value modulo 2^w.
    #[inline(always)]
    fn bv(self, w: usize) -> Self {
        if let (Self::S(v), true) = (&self, w < 63) { return Self::S(v & ((1 << w) - 1)); }
        self.bv_slow(w)
    }
    #[inline(never)]
    fn bv_slow(self, w: usize) -> Self {
        if let std::option::Option::Some(v) = self.wide() {
            if w < 127 { return Self::from_i128(v & ((1 << w) - 1)); }
            if v >= 0 { return self; }
        }
        self.rem_euclid(Self::pow2(w))
    }
    fn bv_not(self, w: usize) -> Self { Self::pow2(w) - Self::S(1) - self }
    fn bv_shl(self, n: Self, w: usize) -> Self {
        let n = usize::try_from(n).unwrap_or(w);
        if n >= w { return Self::S(0); }
        if let (std::option::Option::Some(v), true) = (self.wide(), w < 127) {
            return Self::from_i128((v << n) & ((1 << w) - 1));
        }
        Self::from_big(self.to_big().shl(n)).bv(w)
    }
    fn bv_shr(self, n: Self) -> Self {
        let n = usize::try_from(n).unwrap_or(usize::MAX);
        match (&self, self.wide()) {
            (_, std::option::Option::Some(v)) => Self::from_i128(if n < 128 { v >> n } else { 0 }),
            (Self::B(b), _) => Self::from_big(b.shr(n)),
            _ => unreachable!(),
        }
    }
}
#[inline(always)]
fn dafny_div(a: DafnyInt, b: DafnyInt) -> DafnyInt { a.div_euclid(b) }
#[inline(always)]
fn dafny_mod(a: DafnyInt, b: DafnyInt) -> DafnyInt { a.rem_euclid(b) }
impl Default for DafnyInt {
    #[inline(always)]
    fn default() -> Self { Self::S(0) }
}
impl PartialEq for DafnyInt {
    #[inline(always)]
    fn eq(&self, o: &Self) -> bool {
        if let (Self::S(a), Self::S(b)) = (self, o) { a == b } else { self.cmp_slow(o) == Ordering::Equal }
    }
}
impl Eq for DafnyInt {}
impl PartialOrd for DafnyInt {
    #[inline(always)]
    fn partial_cmp(&self, o: &Self) -> std::option::Option<Ordering> { std::option::Option::Some(self.cmp(o)) }
    #[inline(always)]
    fn lt(&self, o: &Self) -> bool {
        if let (Self::S(a), Self::S(b)) = (self, o) { a < b } else { self.cmp_slow(o).is_lt() }
    }
    #[inline(always)]
    fn le(&self, o: &Self) -> bool {
        if let (Self::S(a), Self::S(b)) = (self, o) { a <= b } else { self.cmp_slow(o).is_le() }
    }
    #[inline(always)]
    fn gt(&self, o: &Self) -> bool { o < self }
    #[inline(always)]
    fn ge(&self, o: &Self) -> bool { o <= self }
}
impl Ord for DafnyInt {
    #[inline(always)]
    fn cmp(&self, o: &Self) -> Ordering {
        if let (Self::S(a), Self::S(b)) = (self, o) { a.cmp(b) } else { self.cmp_slow(o) }
    }
}
macro_rules! impl_dafny_int_arith {
    ($($tr:ident, $f:ident, $checked:ident, $slow:ident);+) => {
        $(impl DafnyInt {
            #[inline(never)]
            fn $slow(self, o: Self) -> Self {
                if let (std::option::Option::Some(a), std::option::Option::Some(b)) = (self.wide(), o.wide()) {
                    if let std::option::Option::Some(r) = a.$checked(b) { return Self::from_i128(r); }
                }
                Self::from_big(DafnyBigInt::$f(&self.to_big(), &o.to_big()))
            }
        }
        impl std::ops::$tr for DafnyInt {
            type Output = Self;
            #[inline(always)]
            fn $f(self, o: Self) -> Self {
                if let (Self::S(a), Self::S(b)) = (&self, &o) {
                    if let std::option::Option::Some(r) = a.$checked(*b) { return Self::S(r); }
                }
                self.$slow(o)
            }
        })+
    };
}
impl_dafny_int_arith!(Add, add, checked_add, add_slow; Sub, sub, checked_sub, sub_slow; Mul, mul, checked_mul, mul_slow);
macro_rules! impl_dafny_int_bits {
    ($($tr:ident, $f:ident, $op:tt);+) => {
        $(impl std::ops::$tr for DafnyInt {
            type Output = Self;
            #[inline(always)]
            fn $f(self, o: Self) -> Self {
                if let (Self::S(a), Self::S(b)) = (&self, &o) { return Self::S(a $op b); }
                if let (std::option::Option::Some(a), std::option::Option::Some(b)) = (self.wide(), o.wide()) {
                    return Self::from_i128(a $op b);
                }
                Self::from_big(self.to_big().bitop(&o.to_big(), |a, b| a $op b))
            }
        })+
    };
}
impl_dafny_int_bits!(BitAnd, bitand, &; BitOr, bitor, |; BitXor, bitxor, ^);
impl std::ops::Neg for DafnyInt {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self { Self::S(0) - self }
}
impl std::ops::AddAssign for DafnyInt {
    #[inline(always)]
    fn add_assign(&mut self, o: Self) { *self = std::mem::take(self) + o; }
}
impl std::ops::SubAssign for DafnyInt {
    #[inline(always)]
    fn sub_assign(&mut self, o: Self) { *self = std::mem::take(self) - o; }
}
impl TryFrom<DafnyInt> for usize {
    type Error = ();
    #[inline(always)]
    fn try_from(v: DafnyInt) -> std::result::Result<Self, ()> {
        if let DafnyInt::S(s) = v { return Self::try_from(s).map_err(|_| ()); }
        v.wide().and_then(|w| Self::try_from(w).ok()).ok_or(())
    }
}
impl TryFrom<DafnyInt> for u32 {
    type Error = ();
    #[inline(always)]
    fn try_from(v: DafnyInt) -> std::result::Result<Self, ()> {
        if let DafnyInt::S(s) = v { Self::try_from(s).map_err(|_| ()) } else { std::result::Result::Err(()) }
    }
}

// A rational number in lowest terms with a positive denominator.
#[derive(Clone, Debug, PartialEq, Eq)]
struct DafnyReal { num: DafnyBigInt, den: DafnyBigInt }
impl Default for DafnyReal {
    fn default() -> Self { Self::from_int(DafnyInt::S(0)) }
}
impl DafnyReal {
    fn new(mut num: DafnyBigInt, mut den: DafnyBigInt) -> Self {
        assert!(!den.is_zero(), "attempt to divide by zero");
        if den.neg { num = num.neg(); den = den.neg(); }
        if den.is_one() { return Self { num, den }; }
        let g = num.gcd(&den);
        if g.is_one() { return Self { num, den }; }
        let q = DafnyBigInt::div_rem_pos(&num.abs(), &g).0;
        Self { num: if num.neg { q.neg() } else { q }, den: DafnyBigInt::div_rem_pos(&den, &g).0 }
    }
    fn from_int(v: DafnyInt) -> Self {
        Self { num: v.to_big(), den: DafnyBigInt::from_i128(1) }
    }
    fn pow10(n: usize) -> DafnyBigInt { DafnyBigInt::from_dec(false, &format!("1{}", "0".repeat(n))) }
    fn from_str(s: &str) -> Self {
        let clean: String = s.chars().filter(|&c| c != '_').collect();
        let (neg, rest) = clean.strip_prefix('-').map_or((false, clean.as_str()), |r| (true, r));
        let (ip, fp) = rest.split_once('.').unwrap_or((rest, ""));
        Self::new(DafnyBigInt::from_dec(neg, &format!("{ip}{fp}")), Self::pow10(fp.len()))
    }
    fn from_f64(v: f64) -> Self {
        let bits = v.to_bits();
        let neg = (bits >> 63) != 0;
        let exp_bits = ((bits >> 52) & 0x7ff) as i32;
        let frac = bits & ((1u64 << 52) - 1);
        let (mut mant, mut exp) = if exp_bits == 0 {
            (frac, -1074_i32)
        } else {
            ((1u64 << 52) | frac, exp_bits - 1023 - 52)
        };
        if mant == 0 {
            return Self { num: DafnyBigInt::from_i128(0), den: DafnyBigInt::from_i128(1) };
        }
        while (mant & 1) == 0 && exp < 0 {
            mant >>= 1;
            exp += 1;
        }
        let m = DafnyBigInt::from_i128(if neg { -(mant as i128) } else { mant as i128 });
        if exp >= 0 {
            Self { num: m.shl(exp as usize), den: DafnyBigInt::from_i128(1) }
        } else {
            Self { num: m, den: DafnyBigInt::from_i128(1).shl((-exp) as usize) }
        }
    }
    fn to_f64_rne(&self) -> f64 { Self::rat_to_fp_rne(&self.num, &self.den, 53, 1023, -1074) }
    fn to_f32_rne(&self) -> f32 { Self::rat_to_fp_rne(&self.num, &self.den, 24, 127, -149) as f32 }
    fn rat_to_fp_rne(num: &DafnyBigInt, den: &DafnyBigInt, prec: i32, emax: i32, min_sub: i32) -> f64 {
        if num.is_zero() { return 0.0; }
        let neg = num.neg;
        let a = num.abs();
        let b = den.abs();
        let bl = |x: &DafnyBigInt| -> i32 {
            match x.d.last() {
                std::option::Option::None => 0,
                std::option::Option::Some(&top) => ((x.d.len() - 1) * 32) as i32 + (32 - top.leading_zeros() as i32),
            }
        };
        let mut e = bl(&a) - bl(&b);
        let cmp_ok = if e >= 0 { a >= b.shl(e as usize) } else { a.shl((-e) as usize) >= b };
        if !cmp_ok { e -= 1; }
        if e > emax { return if neg { f64::NEG_INFINITY } else { f64::INFINITY }; }
        if e < min_sub - 1 { return if neg { -0.0 } else { 0.0 }; }
        let shift = (e - (prec - 1)).max(min_sub);
        let (q_big, rem) = if shift >= 0 {
            DafnyBigInt::div_rem_pos(&a, &b.shl(shift as usize))
        } else {
            DafnyBigInt::div_rem_pos(&a.shl((-shift) as usize), &b)
        };
        let mut q = q_big.to_i128().unwrap_or(0) as u64;
        let scaled_b = if shift >= 0 { b.shl(shift as usize) } else { b };
        let twice_rem = rem.shl(1);
        let cmp_half = twice_rem.cmp(&scaled_b);
        if cmp_half == Ordering::Greater || (cmp_half == Ordering::Equal && (q & 1) == 1) {
            q += 1;
        }
        let mag = if shift < -1022 {
            f64::from_bits(q)
        } else {
            (q as f64) * f64::from_bits(((shift + 1023) as u64) << 52)
        };
        if neg { -mag } else { mag }
    }
    fn is_integer(&self) -> bool { self.den.is_one() }
    fn floor(&self) -> DafnyInt { DafnyInt::from_big(self.num.div_rem_euclid(&self.den).0) }
}
impl PartialOrd for DafnyReal {
    fn partial_cmp(&self, other: &Self) -> std::option::Option<Ordering> { std::option::Option::Some(self.cmp(other)) }
}
impl Ord for DafnyReal {
    fn cmp(&self, other: &Self) -> Ordering { self.num.mul(&other.den).cmp(&other.num.mul(&self.den)) }
}
impl Add for DafnyReal {
    type Output = Self;
    fn add(self, r: Self) -> Self {
        Self::new(self.num.mul(&r.den).add(&r.num.mul(&self.den)), self.den.mul(&r.den))
    }
}
impl Sub for DafnyReal {
    type Output = Self;
    fn sub(self, r: Self) -> Self { self + -r }
}
impl Mul for DafnyReal {
    type Output = Self;
    fn mul(self, r: Self) -> Self { Self::new(self.num.mul(&r.num), self.den.mul(&r.den)) }
}
impl Div for DafnyReal {
    type Output = Self;
    fn div(self, r: Self) -> Self { Self::new(self.num.mul(&r.den), self.den.mul(&r.num)) }
}
impl std::ops::Neg for DafnyReal {
    type Output = Self;
    fn neg(self) -> Self { Self { num: self.num.neg(), den: self.den } }
}
impl DafnyPrint for DafnyReal {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() { return write!(f, "{}.0", self.num.to_dec()); }
        let mut d = self.den.clone();
        let mut strip = |p: u32| {
            let mut n = 0_usize;
            loop {
                let (q, r) = d.div_u32(p);
                if r != 0 { return n; }
                d = q;
                n += 1;
            }
        };
        let k = strip(2).max(strip(5));
        if !d.is_one() {
            return write!(f, "({}.0 / {}.0)", self.num.to_dec(), self.den.to_dec());
        }
        let scaled = DafnyBigInt::div_rem_pos(&self.num.abs().mul(&Self::pow10(k)), &self.den).0;
        let dec = format!("{:0>w$}", scaled.to_dec(), w = k + 1);
        let cut = dec.len() - k;
        let sign = if self.num.neg { "-" } else { "" };
        write!(f, "{sign}{}.{}", &dec[..cut], &dec[cut..])
    }
}

trait DafnyClassName {
    fn dafny_class_name() -> &'static str { "<object>" }
    fn dafny_type_tags() -> &'static [&'static str] { &[] }
}
impl<T: 'static> DafnyClassName for Vec<T> {
    fn dafny_class_name() -> &'static str { "<array>" }
    fn dafny_type_tags() -> &'static [&'static str] { &["array"] }
}
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct DafnyMdArray<T> {
    dims: Vec<DafnyInt>,
    data: Vec<T>,
}
impl<T> DafnyMdArray<T> {
    fn index(&self, idxs: &[DafnyInt]) -> usize {
        let mut off = 0_usize;
        for (i, d) in idxs.iter().zip(self.dims.iter()) {
            off = off * usize::try_from(d.clone()).unwrap_or(0)
                + usize::try_from(i.clone()).expect("array index");
        }
        off
    }
}
impl<T: 'static> DafnyClassName for DafnyMdArray<T> {
    fn dafny_class_name() -> &'static str { "<array>" }
    fn dafny_type_tags() -> &'static [&'static str] { &["array"] }
}
impl DafnyClassName for () {}

struct DafnyRef<T>(std::option::Option<Rc<RefCell<T>>>);
impl<T> Clone for DafnyRef<T> {
    fn clone(&self) -> Self { Self(self.0.clone()) }
}
impl<T> fmt::Debug for DafnyRef<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            std::option::Option::None => f.write_str("DafnyRef(null)"),
            std::option::Option::Some(r) => write!(f, "DafnyRef({:p})", Rc::as_ptr(r)),
        }
    }
}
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

struct DafnyFn<F: ?Sized>(std::option::Option<Rc<F>>);
impl<F: ?Sized> DafnyFn<F> {
    fn new(f: Rc<F>) -> Self { Self(std::option::Option::Some(f)) }
    fn null() -> Self { Self(std::option::Option::None) }
    fn is_null(&self) -> bool { self.0.is_none() }
    fn ptr_addr(&self) -> usize {
        self.0.as_ref().map_or(0, |r| Rc::as_ptr(r) as *const () as usize)
    }
}
impl<F: ?Sized> Clone for DafnyFn<F> {
    fn clone(&self) -> Self { Self(self.0.clone()) }
}
impl<F: ?Sized> std::ops::Deref for DafnyFn<F> {
    type Target = F;
    fn deref(&self) -> &Self::Target {
        self.0.as_ref().expect("null function dereference")
    }
}
impl<F: ?Sized> fmt::Debug for DafnyFn<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.0 {
            std::option::Option::None => f.write_str("DafnyFn(null)"),
            std::option::Option::Some(r) => write!(f, "DafnyFn({:p})", Rc::as_ptr(r) as *const ()),
        }
    }
}
impl<F: ?Sized> PartialEq for DafnyFn<F> {
    fn eq(&self, other: &Self) -> bool { self.ptr_addr() == other.ptr_addr() }
}
impl<F: ?Sized> Eq for DafnyFn<F> {}
impl<F: ?Sized> PartialOrd for DafnyFn<F> {
    fn partial_cmp(&self, other: &Self) -> std::option::Option<Ordering> {
        std::option::Option::Some(self.cmp(other))
    }
}
impl<F: ?Sized> Ord for DafnyFn<F> {
    fn cmp(&self, other: &Self) -> Ordering { self.ptr_addr().cmp(&other.ptr_addr()) }
}
impl<F: ?Sized> DafnyPrint for DafnyFn<F> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_none() { write!(f, "null") } else { write!(f, "<function>") }
    }
}
impl<F: ?Sized> Default for DafnyFn<F> {
    fn default() -> Self { Self::null() }
}

// The multiplicity of each element, which is always positive.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct DafnyMultiSet<T: Ord + Clone>(BTreeMap<T, DafnyInt>);
impl<T: Ord + Clone> DafnyMultiSet<T> {
    fn new() -> Self { Self(BTreeMap::new()) }
    fn from_vec(v: Vec<T>) -> Self {
        let mut m = BTreeMap::new();
        for x in v { *m.entry(x).or_insert(DafnyInt::S(0)) += DafnyInt::S(1); }
        Self(m)
    }
    fn from_set(s: BTreeSet<T>) -> Self { Self(s.into_iter().map(|x| (x, DafnyInt::S(1))).collect()) }
    fn len(&self) -> DafnyInt { self.0.values().cloned().fold(DafnyInt::S(0), |a, b| a + b) }
    fn contains(&self, k: &T) -> bool { self.0.contains_key(k) }
    fn count(&self, k: &T) -> DafnyInt { self.0.get(k).cloned().unwrap_or_default() }
    fn union(&self, other: &Self) -> Self {
        let mut m = self.0.clone();
        for (k, v) in &other.0 { *m.entry(k.clone()).or_default() += v.clone(); }
        Self(m)
    }
    fn inter(&self, other: &Self) -> Self {
        let common = self.0.iter().filter(|(k, _)| other.contains(k));
        Self(common.map(|(k, v)| (k.clone(), v.clone().min(other.count(k)))).collect())
    }
    fn diff(&self, other: &Self) -> Self {
        let rest = self.0.iter().map(|(k, v)| (k.clone(), v.clone() - other.count(k)));
        Self(rest.filter(|(_, n)| *n > DafnyInt::S(0)).collect())
    }
    fn is_disjoint(&self, other: &Self) -> bool { self.0.keys().all(|k| !other.contains(k)) }
    fn is_submultiset(&self, other: &Self) -> bool {
        self.0.iter().all(|(k, v)| *v <= other.count(k))
    }
    fn is_proper_submultiset(&self, other: &Self) -> bool {
        self.len() < other.len() && self.is_submultiset(other)
    }
    fn map_keys<U: Ord + Clone>(&self, f: impl Fn(&T) -> U) -> DafnyMultiSet<U> {
        let mut m = BTreeMap::new();
        for (k, cnt) in &self.0 { *m.entry(f(k)).or_insert(DafnyInt::S(0)) += cnt.clone(); }
        DafnyMultiSet(m)
    }
}
impl<T: Ord + Clone + DafnyPrint> DafnyPrint for DafnyMultiSet<T> {
    fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "multiset{{")?;
        let mut first = true;
        for (k, cnt) in &self.0 {
            let mut n = DafnyInt::S(0);
            while n < *cnt {
                if !first { write!(f, ", ")?; }
                first = false;
                k.fmt_dafny(f)?;
                n += DafnyInt::S(1);
            }
        }
        write!(f, "}}")
    }
}

fn dafny_seq_concat<T: Clone>(mut a: Vec<T>, b: Vec<T>) -> Vec<T> {
    a.extend(b);
    a
}
fn dafny_seq_slice<T: Clone>(v: &[T], start: DafnyInt, end: std::option::Option<DafnyInt>) -> Vec<T> {
    let s = usize::try_from(start).expect("slice start");
    let e = end.map_or(v.len(), |e| usize::try_from(e).expect("slice end"));
    v[s..e].to_vec()
}
fn dafny_seq_update<T: Clone>(mut v: Vec<T>, idx: DafnyInt, val: T) -> Vec<T> {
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
/// Returns an error if an unsupported target construct is encountered.
pub fn emit_rust(
    cp: &CompiledProgram<'_>,
    opts: &CodegenOptions,
    refusals: &mut Vec<Refusal>,
) -> Result<String, String> {
    let mut g = new_rust_gen(cp, opts);
    let generated = emit_program(&mut g, opts);
    refusals.append(&mut g.ctx.refusals.borrow_mut());
    // Dafny also compiles the parts of included files that the program does not use.
    let functions = cp
        .program
        .functions
        .iter()
        .filter(|f| f.is_included)
        .map(|f| f.id);
    let methods = cp
        .program
        .methods
        .iter()
        .filter(|m| m.is_included)
        .map(|m| m.id);
    let consts = cp
        .program
        .consts
        .iter()
        .filter(|c| c.is_included)
        .map(|c| c.id);
    let included: HashSet<DefId> = functions
        .chain(methods)
        .chain(consts)
        .filter(|id| !cp.uncompiled.contains(id))
        .collect();
    if generated.is_ok() && !included.is_subset(&g.ctx.reachable) {
        let mut all = new_rust_gen(cp, opts);
        all.ctx.reachable.extend(included);
        // This code is only for the search, so an error in it does not count.
        let _ = emit_program(&mut all, opts);
        *refusals = all.ctx.refusals.take();
    }
    generated
}

fn emit_program(g: &mut RustGen<'_>, opts: &CodegenOptions) -> Result<String, String> {
    let cp = g.ctx.cp;
    g.ctx.writer.push_str(RUST_PRELUDE);
    g.ctx.writer.push_str(crate::rust_poly::RUST_POLY_PRELUDE);
    g.ctx.blank();
    g.ctx.line(&format!(
        "const DAFNY_OPTIMIZE_WRAPPERS: bool = {};",
        opts.optimize_erasable_datatype_wrappers
    ));
    g.ctx.line(&format!(
        "const DAFNY_UNICODE_CHAR: bool = {};",
        opts.unicode_char
    ));

    for dt in (cp.program.datatypes.iter()).filter(|t| cp.has_types_of(&t.module_path)) {
        g.ctx.enter(dt.span);
        g.ctx.check_datatype_conversion(dt);
        emit_datatype(g, dt)?;
    }
    for tr in (cp.program.traits.iter()).filter(|t| cp.has_types_of(&t.module_path)) {
        g.ctx.enter(tr.span);
        emit_trait(g, tr)?;
    }
    for nt in (cp.program.newtypes.iter()).filter(|t| cp.has_types_of(&t.module_path)) {
        g.ctx.enter(nt.span);
        check_newtype(g, nt);
        emit_newtype(g, nt)?;
    }
    for cls in (cp.program.classes.iter()).filter(|t| cp.has_types_of(&t.module_path)) {
        g.ctx.enter(cls.span);
        emit_class(g, cls)?;
    }
    for c in order_emitted_top_consts(cp, &g.ctx.reachable) {
        if !g.abstract_dead.contains(&c.id) {
            emit_const(g, c)?;
        }
    }
    emit_module_members(g)?;
    emit_rust_entry(g, opts)?;
    Ok(std::mem::replace(&mut g.ctx.writer, CodeWriter::new("", 0)).finish())
}

/// Emits the functions and methods that are not members of a type. After an error, this continues,
/// because Dafny can refuse a later member. The result is the first error.
fn emit_module_members(g: &mut RustGen<'_>) -> Result<(), String> {
    let mut result = Ok(());
    for f in &g.ctx.cp.program.functions {
        if f.enclosing_datatype.is_none()
            && g.ctx.is_fn_emitted(f)
            && !g.abstract_dead.contains(&f.id)
        {
            let emitted = emit_function(g, f, ImplKind::None);
            result = result.and(emitted);
        }
    }
    for m in &g.ctx.cp.program.methods {
        if m.enclosing_datatype.is_none()
            && g.ctx.is_method_emitted(m)
            && !g.abstract_dead.contains(&m.id)
        {
            let emitted = emit_method(g, m, ImplKind::None);
            result = result.and(emitted);
        }
    }
    result
}

fn new_rust_gen<'a>(cp: &'a CompiledProgram<'a>, opts: &CodegenOptions) -> RustGen<'a> {
    RustGen {
        ctx: CodegenCtx::new(cp, RUST_CFG),
        unicode_char: opts.unicode_char,
        impl_kind: ImplKind::None,
        owner_def_id: None,
        ghost_locals: HashSet::new(),
        hoisted_locals: HashMap::new(),
        abstract_dead: compute_abstract_bodyless_callers(cp),
        type_param_defaults: HashMap::new(),
        in_scope_type_params: HashSet::new(),
        this_override: None,
        erases_type_params: false,
        tail_target: None,
    }
}

/// A new local named `name` with the type of `expr`.
fn expect_operand(g: &mut RustGen<'_>, name: &str, expr: &TypedExpr) -> TypedExpr {
    let id = LocalId(
        (g.ctx.cp.program.next_local_id)
            .saturating_add(u32::try_from(g.ctx.tmp_counter).unwrap_or(0))
            .saturating_add(1),
    );
    g.ctx.tmp_counter += 1;
    g.ctx.locals.insert(id, name.to_owned());
    TypedExpr {
        kind: TypedExprKind::Local(id, name.to_owned()),
        ty: expr.ty.clone(),
        span: expr.span,
    }
}

impl<'a> TestTarget<'a> for RustGen<'a> {
    const SYNTAX: TestSyntax = TestSyntax {
        begin: r"let mut _success = true;",
        try_open: r"{",
        catch: &[r"}"],
        if_open: (r"if ", r" {"),
        if_else: r"} else {",
        if_close: r"}",
        fail: r"_success = false;",
        finish: (r#"if !_success { panic!("Halt"); } // "#, r""),
    };

    fn ctx(&mut self) -> &mut CodegenCtx<'a> {
        &mut self.ctx
    }

    fn emit_stmts(&mut self, stmts: &[TypedStmt]) -> Result<(), String> {
        emit_method_stmt_seq(self, stmts, &[], false)
    }

    fn emit_expr(&mut self, e: &TypedExpr) -> Result<String, String> {
        rust_expr(self, e)
    }
}

fn emit_rust_entry(g: &mut RustGen<'_>, opts: &CodegenOptions) -> Result<(), String> {
    if opts.test_mode {
        g.ctx.line("fn dafny_entry() {");
        g.ctx.indent();
        emit_tests(g)?;
        g.ctx.dedent();
        g.ctx.line("}");
        emit_rust_start(g);
        return Ok(());
    }

    g.ctx.line("fn dafny_entry() {");
    g.ctx.indent();
    if let Some(main_m) = g.ctx.cp.main_method {
        let m_ident = g.ctx.method_name(main_m.id);
        let arg = if main_m.params.iter().any(|p| !p.is_ghost) {
            "std::env::args().map(|s| s.chars().collect::<Vec<char>>()).collect::<Vec<Vec<char>>>()"
        } else {
            ""
        };
        if let Some(oid) = main_m.enclosing_datatype {
            // After an error of the main method, Dafny has none.
            if (!main_m.is_static || !crate::dast::owner_type_params(g.ctx.cp, oid).is_empty())
                && opts.outline.main_errors(g.ctx.cp).is_empty()
            {
                // Dafny finds this after the body of the method.
                g.ctx.enter(Span::new(
                    main_m.span.file,
                    main_m.span.end,
                    main_m.span.end,
                ));
                let operation = "<i>create static main</i>";
                g.ctx.refuse_operation(Pass::First, operation);
            }
            let tname = g.ctx.ty_name(oid);
            if main_m.is_static {
                g.ctx.line(&format!("{tname}::{m_ident}({arg});"));
            } else if g.ctx.cp.datatypes.contains_key(&oid) {
                g.ctx.line(&format!("let _main_inst = {tname}::default();"));
                g.ctx.line(&format!("_main_inst.{m_ident}({arg});"));
            } else if g.ctx.cp.classes.contains_key(&oid) {
                g.ctx.line(&format!(
                    "let _main_inst = DafnyRef::new({tname}::default());"
                ));
                let call_args = if arg.is_empty() {
                    "_main_inst".to_owned()
                } else {
                    format!("_main_inst, {arg}")
                };
                g.ctx.line(&format!("{tname}::{m_ident}({call_args});"));
            }
        } else {
            g.ctx.line(&format!("{m_ident}({arg});"));
        }
    }
    g.ctx.dedent();
    g.ctx.line("}");
    emit_rust_start(g);
    Ok(())
}

/// Starts the program on a thread with a large stack: Dafny programs recurse deeply, and the main
/// thread has only a few megabytes. The system gives the memory only when the program uses it.
fn emit_rust_start(g: &mut RustGen<'_>) {
    g.ctx.line("fn main() {");
    g.ctx.indent();
    g.ctx.line("let entry = std::thread::Builder::new().name(\"main\".to_owned()).stack_size(1 << 30).spawn(dafny_entry);");
    g.ctx.line(
        "if entry.expect(\"start the main thread\").join().is_err() { std::process::exit(101); }",
    );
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
        Ty::Datatype { id, args, .. } => {
            if *id == target {
                return true;
            }
            if args
                .iter()
                .any(|a| ty_reaches_datatype(cp, a, target, visited))
            {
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
            .filter(|e| !matches!(e, Ty::Ghost(_)))
            .any(|e| ty_reaches_datatype(cp, e, target, visited)),
        _ => false,
    }
}

pub(crate) fn is_boxed_field(cp: &CompiledProgram<'_>, dt_id: DefId, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    ty_reaches_datatype(cp, ty, dt_id, &mut visited)
}

fn emit_datatype(g: &mut RustGen<'_>, dt: &DatatypeHir) -> Result<(), String> {
    let name = g.ctx.ty_name(dt.id);
    let enum_name = if dt.is_codatatype {
        format!("{name}Repr")
    } else {
        name.clone()
    };
    let tp_decl = fmt_type_params_decl(&dt.type_params, ": Clone + 'static");
    let tp_use = fmt_type_params_use(&dt.type_params);
    let unused_tp = has_unused_dt_type_param(g.ctx.cp, dt);
    g.ctx
        .line("#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]");
    g.ctx.line(&format!("enum {enum_name}{tp_decl} {{"));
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
                        format!("Rc<{fty}>")
                    } else {
                        fty
                    };
                    format!("{}: {wrapped}", sanitize_ident(&p.name, RUST_RESERVED))
                })
                .collect();
            g.ctx.line(&format!("{cname} {{ {} }},", fields.join(", ")));
        }
    }
    if unused_tp && let Some(pt) = phantom_tuple_ty(&dt.type_params) {
        g.ctx.line(&format!(
            "_Phantom(std::marker::PhantomData<fn() -> {pt}>),"
        ));
    }
    g.ctx.dedent();
    g.ctx.line("}");

    emit_datatype_print(g, dt, &enum_name, &tp_use, unused_tp);
    emit_datatype_default(g, dt, &enum_name, &tp_use)?;
    if dt.is_codatatype {
        emit_codatatype_wrapper(g, dt, &name, &enum_name, &tp_decl, &tp_use);
    }
    emit_datatype_impl(g, dt, &name, &tp_use)?;
    g.ctx.blank();
    Ok(())
}

fn emit_codatatype_wrapper(
    g: &mut RustGen<'_>,
    dt: &DatatypeHir,
    name: &str,
    enum_name: &str,
    tp_decl: &str,
    tp_use: &str,
) {
    let static_bounds = fmt_type_params_decl(&dt.type_params, ": Clone + 'static");
    let dbg_bounds = fmt_type_params_decl(&dt.type_params, ": Clone + fmt::Debug + 'static");
    let eq_bounds = fmt_type_params_decl(&dt.type_params, ": Clone + PartialEq + 'static");
    let ord_eq_bounds = fmt_type_params_decl(&dt.type_params, ": Clone + Eq + 'static");
    let pord_bounds = fmt_type_params_decl(&dt.type_params, ": Clone + PartialOrd + 'static");
    let ord_bounds = fmt_type_params_decl(&dt.type_params, ": Clone + Ord + 'static");
    let def_bounds =
        fmt_type_params_decl(&dt.type_params, ": Clone + Default + DafnyPrint + 'static");
    let prt_bounds = fmt_type_params_decl(&dt.type_params, ": Clone + DafnyPrint + 'static");
    g.ctx.line("#[derive(Clone)]");
    g.ctx.line(&format!(
        "struct {name}{tp_decl}(DafnyCo<{enum_name}{tp_use}>);"
    ));
    g.ctx
        .line(&format!("impl{static_bounds} {name}{tp_use} {{"));
    g.ctx.indent();
    g.ctx.line(&format!(
        "fn eager(r: {enum_name}{tp_use}) -> Self {{ Self(DafnyCo::eager(r)) }}"
    ));
    g.ctx.line(&format!(
        "fn lazy(f: Rc<dyn Fn() -> {enum_name}{tp_use}>) -> Self {{ Self(DafnyCo::lazy(f)) }}"
    ));
    g.ctx.line(&format!(
        "fn force(&self) -> {enum_name}{tp_use} {{ self.0.force() }}"
    ));
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.line(&format!(
        "impl{dbg_bounds} fmt::Debug for {name}{tp_use} {{ fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {{ self.0.fmt(f) }} }}"
    ));
    g.ctx.line(&format!(
        "impl{eq_bounds} PartialEq for {name}{tp_use} {{ fn eq(&self, other: &Self) -> bool {{ self.0 == other.0 }} }}"
    ));
    g.ctx
        .line(&format!("impl{ord_eq_bounds} Eq for {name}{tp_use} {{}}"));
    g.ctx.line(&format!(
        "impl{pord_bounds} PartialOrd for {name}{tp_use} {{ fn partial_cmp(&self, other: &Self) -> std::option::Option<Ordering> {{ self.0.partial_cmp(&other.0) }} }}"
    ));
    g.ctx.line(&format!(
        "impl{ord_bounds} Ord for {name}{tp_use} {{ fn cmp(&self, other: &Self) -> Ordering {{ self.0.cmp(&other.0) }} }}"
    ));
    g.ctx.line(&format!(
        "impl{def_bounds} Default for {name}{tp_use} {{ fn default() -> Self {{ Self::lazy(Rc::new(|| {enum_name}::default())) }} }}"
    ));
    g.ctx.line(&format!(
        "impl{prt_bounds} DafnyPrint for {name}{tp_use} {{ fn fmt_dafny(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {{ self.0.fmt_dafny(f) }} }}"
    ));
}

fn emit_datatype_print(
    g: &mut RustGen<'_>,
    dt: &DatatypeHir,
    name: &str,
    tp_use: &str,
    unused_tp: bool,
) {
    let impl_bounds = fmt_type_params_decl(&dt.type_params, ": Clone + DafnyPrint + 'static");
    g.ctx.line(&format!(
        "impl{impl_bounds} DafnyPrint for {name}{tp_use} {{"
    ));
    g.ctx.indent();
    g.ctx
        .line("fn fmt_dafny(&self, _dafny_fmt: &mut fmt::Formatter<'_>) -> fmt::Result {");
    g.ctx.indent();
    g.ctx.line("match self {");
    g.ctx.indent();
    for ctor in &dt.ctors {
        let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
        let non_ghost_params: Vec<_> = ctor.params.iter().filter(|p| !p.is_ghost).collect();
        let non_ghost: Vec<String> = non_ghost_params
            .iter()
            .map(|p| sanitize_ident(&p.name, RUST_RESERVED))
            .collect();
        let raw_cname = escape_string_lit(&dt_ctor_display_name(dt, ctor), true);
        if non_ghost.is_empty() {
            g.ctx.line(&format!(
                "Self::{cname} => _dafny_fmt.write_str(\"{raw_cname}\"),"
            ));
        } else if dt.is_codatatype {
            g.ctx.line(&format!(
                "Self::{cname} {{ .. }} => _dafny_fmt.write_str(\"{raw_cname}\"),"
            ));
        } else {
            let pat = non_ghost.join(", ");
            g.ctx.line(&format!("Self::{cname} {{ {pat} }} => {{"));
            g.ctx.indent();
            g.ctx
                .line(&format!("_dafny_fmt.write_str(\"{raw_cname}(\")?;"));
            for (idx, field) in non_ghost.iter().enumerate() {
                if idx > 0 {
                    g.ctx.line("_dafny_fmt.write_str(\", \")?;");
                }
                g.ctx.line(&format!("{field}.fmt_dafny(_dafny_fmt)?;"));
            }
            g.ctx.line("_dafny_fmt.write_str(\")\")");
            g.ctx.dedent();
            g.ctx.line("}");
        }
    }
    if unused_tp {
        g.ctx.line("Self::_Phantom(_) => Ok(()),");
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
}

/// The constructor of the default value of `dt`.
///
/// If Dafny uses a ghost constructor, no program reads the default value, but Rust still builds it
/// for each variable. The first constructor with a finite default value is correct then.
fn rust_default_ctor<'a>(
    cp: &CompiledProgram<'a>,
    dt: &'a DatatypeHir,
    active: &mut HashSet<DefId>,
) -> Option<&'a DatatypeCtorHir> {
    fn is_finite(cp: &CompiledProgram<'_>, ty: &Ty, active: &mut HashSet<DefId>) -> bool {
        match cp.unwrap_ty(ty) {
            Ty::Datatype { id, .. } => (cp.datatypes.get(id).copied())
                .is_none_or(|dt| rust_default_ctor(cp, dt, active).is_some()),
            Ty::Tuple(elems) => elems.iter().all(|e| is_finite(cp, e, active)),
            _ => true,
        }
    }
    if let Some(ctor) = choose_grounding_ctor(cp, dt) {
        return Some(ctor);
    }
    if !active.insert(dt.id) {
        return None;
    }
    let found = dt.ctors.iter().find(|c| {
        !c.is_ghost && (c.params.iter()).all(|p| p.is_ghost || is_finite(cp, &p.ty, active))
    });
    active.remove(&dt.id);
    found
}

fn emit_datatype_default(
    g: &mut RustGen<'_>,
    dt: &DatatypeHir,
    name: &str,
    tp_use: &str,
) -> Result<(), String> {
    let default_bounds =
        fmt_type_params_decl(&dt.type_params, ": Clone + Default + DafnyPrint + 'static");
    g.ctx.line(&format!(
        "impl{default_bounds} Default for {name}{tp_use} {{"
    ));
    g.ctx.indent();
    g.ctx.line("fn default() -> Self {");
    g.ctx.indent();
    let chosen = rust_default_ctor(g.ctx.cp, dt, &mut HashSet::new());
    if let Some(ctor) = chosen {
        let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
        let non_ghost: Vec<_> = ctor.params.iter().filter(|p| !p.is_ghost).collect();
        if non_ghost.is_empty() {
            g.ctx.line(&format!("Self::{cname}"));
        } else {
            let mut fields = Vec::with_capacity(non_ghost.len());
            for p in non_ghost {
                let fname = sanitize_ident(&p.name, RUST_RESERVED);
                let def = rust_default(g, &p.ty)?;
                let val = if is_boxed_field(g.ctx.cp, dt.id, &p.ty) {
                    format!("Rc::new({def})")
                } else {
                    def
                };
                fields.push(format!("{fname}: {val}"));
            }
            g.ctx
                .line(&format!("Self::{cname} {{ {} }}", fields.join(", ")));
        }
    } else {
        g.ctx
            .line("panic!(\"no finite default value for recursive datatype\")");
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

type InheritedFns<'a> = Vec<(&'a FunctionHir, HashMap<u32, Ty>)>;
type InheritedMethods<'a> = Vec<(&'a MethodHir, HashMap<u32, Ty>)>;

/// Own plus inherited instance members of a datatype or newtype.
fn collect_value_type_members<'a>(
    g: &RustGen<'a>,
    owner: DefId,
    fn_ids: &[DefId],
    method_ids: &[DefId],
) -> (InheritedFns<'a>, InheritedMethods<'a>) {
    let traits = collect_transitive_traits(g.ctx.cp, owner, &[]);
    let mut seen_fns = HashSet::new();
    let mut funcs: Vec<(&FunctionHir, HashMap<u32, Ty>)> = fn_ids
        .iter()
        .filter_map(|id| g.ctx.cp.functions.get(id).copied())
        .filter(|f| g.ctx.is_fn_emitted(f) && !g.abstract_dead.contains(&f.id))
        .inspect(|f| {
            seen_fns.insert(f.name.clone());
        })
        .map(|f| (f, HashMap::new()))
        .collect();
    for (tr, tr_args) in &traits {
        let subst = crate::rust_poly::trait_tp_subst_map(tr, tr_args);
        for fid in &tr.functions {
            if let Some(f) = g.ctx.cp.functions.get(fid).copied()
                && !f.is_static
                && g.ctx.is_fn_emitted(f)
                && !g.abstract_dead.contains(&f.id)
                && seen_fns.insert(f.name.clone())
            {
                funcs.push((f, subst.clone()));
            }
        }
    }
    let mut seen_ms = HashSet::new();
    let mut methods: Vec<(&MethodHir, HashMap<u32, Ty>)> = method_ids
        .iter()
        .filter_map(|id| g.ctx.cp.methods.get(id).copied())
        .filter(|m| g.ctx.is_method_emitted(m) && !g.abstract_dead.contains(&m.id))
        .inspect(|m| {
            seen_ms.insert(m.name.clone());
        })
        .map(|m| (m, HashMap::new()))
        .collect();
    for (tr, tr_args) in &traits {
        let subst = crate::rust_poly::trait_tp_subst_map(tr, tr_args);
        for mid in &tr.methods {
            if let Some(m) = g.ctx.cp.methods.get(mid).copied()
                && !m.is_static
                && g.ctx.is_method_emitted(m)
                && !g.abstract_dead.contains(&m.id)
                && seen_ms.insert(m.name.clone())
            {
                methods.push((m, subst.clone()));
            }
        }
    }
    (funcs, methods)
}

fn emit_datatype_impl(
    g: &mut RustGen<'_>,
    dt: &DatatypeHir,
    name: &str,
    tp_use: &str,
) -> Result<(), String> {
    crate::rust_poly::emit_datatype_convert(g, dt, name, tp_use);
    crate::rust_tables::emit_tables(g, dt.id, name);
    let inst_consts: Vec<&ConstHir> = g
        .ctx
        .cp
        .program
        .consts
        .iter()
        .filter(|c| {
            !c.is_ghost
                && !c.is_static
                && c.enclosing_type == Some(dt.id)
                && is_instance_ref_const(g.ctx.cp, c.id).is_some()
        })
        .collect();
    let trait_consts = collect_inherited_consts(g.ctx.cp, dt.id, &[]);
    let (funcs, methods) = collect_value_type_members(g, dt.id, &dt.functions, &dt.methods);
    if funcs.is_empty() && methods.is_empty() && inst_consts.is_empty() && trait_consts.is_empty() {
        return Ok(());
    }
    let prev_tps = g.in_scope_type_params.clone();
    let prev_owner = g.owner_def_id.replace(dt.id);
    for tp in &dt.type_params {
        g.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }
    let member_bounds = fmt_type_params_decl(
        &dt.type_params,
        ": Clone + Ord + Default + DafnyPrint + 'static",
    );
    g.ctx
        .line(&format!("impl{member_bounds} {name}{tp_use} {{"));
    g.ctx.indent();
    let res = (|| -> Result<(), String> {
        for c in inst_consts {
            let fname = sanitize_ident(&c.name, RUST_RESERVED);
            let cty = rust_ty(g.ctx.cp, &g.ctx, &c.ty);
            let prev_impl = g.impl_kind;
            let prev_this = g.this_override.take();
            g.impl_kind = ImplKind::Datatype;
            g.this_override = Some("self.clone()".to_owned());
            let val = match &c.init {
                Some(e) => rust_expr(g, e),
                None => rust_default(g, &c.ty),
            };
            g.impl_kind = prev_impl;
            g.this_override = prev_this;
            g.ctx
                .line(&format!("fn {fname}(&self) -> {cty} {{ {} }}", val?));
        }
        for (c, tr, tr_args) in trait_consts {
            let subst = crate::rust_poly::trait_tp_subst_map(tr, &tr_args);
            let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst);
            let prev_impl = std::mem::replace(&mut g.impl_kind, ImplKind::Datatype);
            let prev_this = g.this_override.replace("self.clone()".to_owned());
            let fname = sanitize_ident(&c.name, RUST_RESERVED);
            let cty = rust_ty(g.ctx.cp, &g.ctx, &c.ty);
            let val = match &c.init {
                Some(e) => rust_expr(g, e),
                None => rust_default(g, &c.ty),
            };
            g.ctx.tp_subst = prev_subst;
            g.impl_kind = prev_impl;
            g.this_override = prev_this;
            g.ctx
                .line(&format!("fn _get_{fname}(&self) -> {cty} {{ {} }}", val?));
        }
        for (f, subst) in funcs {
            let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst);
            let r = emit_function(g, f, ImplKind::Datatype);
            g.ctx.tp_subst = prev_subst;
            r?;
        }
        for (m, subst) in methods {
            let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst);
            let r = emit_method(g, m, ImplKind::Datatype);
            g.ctx.tp_subst = prev_subst;
            r?;
        }
        Ok(())
    })();
    g.ctx.dedent();
    g.ctx.line("}");
    g.in_scope_type_params = prev_tps;
    g.owner_def_id = prev_owner;
    res
}

fn emit_trait(g: &mut RustGen<'_>, tr: &TraitHir) -> Result<(), String> {
    crate::rust_poly::emit_trait_wrapper_and_impl(g, tr)
}

/// Dafny compiles the constraint and the witness of a newtype, even if the program does not use
/// them.
fn check_newtype(g: &mut RustGen<'_>, nt: &NewtypeHir) {
    if let TypedWitness::Expr(witness) = &nt.witness
        && !is_ghost_witness(g.ctx.cp, witness)
    {
        // This code is only for the search, so an error in it does not count.
        let _ = rust_expr(g, witness);
    }
    let known = g.ctx.refusals.borrow().len();
    let is_compiled = nt.constraint.as_ref().is_none_or(|constraint| {
        if let Some(binder) = &nt.binder {
            g.ctx.locals.insert(binder.id, binder.name.clone());
        }
        crate::dast::expr_is_compilable(g.ctx.cp, constraint) && rust_expr(g, constraint).is_ok()
    });
    let mut in_constraint = g.ctx.refusals.borrow_mut().split_off(known);
    if !is_compiled {
        in_constraint.clear();
    }
    g.ctx.check_newtype_base(nt, is_compiled);
    g.ctx.refusals.borrow_mut().append(&mut in_constraint);
}

fn emit_newtype(g: &mut RustGen<'_>, nt: &NewtypeHir) -> Result<(), String> {
    let name = g.ctx.ty_name(nt.id);
    let base_ty = rust_ty(g.ctx.cp, &g.ctx, &nt.base);
    let (funcs, methods) = collect_value_type_members(g, nt.id, &nt.functions, &nt.methods);
    g.ctx.line(&format!("struct {name};"));
    if !funcs.is_empty() || !methods.is_empty() {
        let prev_owner = g.owner_def_id.replace(nt.id);
        g.ctx.line(&format!("impl {name} {{"));
        g.ctx.indent();
        let res = (|| -> Result<(), String> {
            for (f, subst) in funcs {
                let nt_self = if f.is_static {
                    None
                } else {
                    Some(base_ty.as_str())
                };
                let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst);
                let r = emit_function_ex(g, f, ImplKind::None, nt_self);
                g.ctx.tp_subst = prev_subst;
                r?;
            }
            for (m, subst) in methods {
                let nt_self = if m.is_static {
                    None
                } else {
                    Some(base_ty.as_str())
                };
                let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst);
                let r = emit_method_ex(g, m, ImplKind::None, nt_self);
                g.ctx.tp_subst = prev_subst;
                r?;
            }
            Ok(())
        })();
        g.ctx.dedent();
        g.ctx.line("}");
        g.owner_def_id = prev_owner;
        res?;
    }
    g.ctx.blank();
    Ok(())
}

fn emit_class(g: &mut RustGen<'_>, cls: &ClassHir) -> Result<(), String> {
    let name = g.ctx.ty_name(cls.id);
    let tp_unbounded = fmt_type_params_decl(&cls.type_params, ": Clone + 'static");
    let tp_use = fmt_type_params_use(&cls.type_params);
    let traits = collect_transitive_traits(g.ctx.cp, cls.id, &[]);
    let mut seen_fields = HashSet::new();
    let mut fields: Vec<(String, Ty)> = Vec::new();
    for fld in &cls.fields {
        if !fld.is_ghost {
            let fname = sanitize_ident(&fld.name, RUST_RESERVED);
            if seen_fields.insert(fname.clone()) {
                fields.push((fname, fld.ty.clone()));
            }
        }
    }
    for (tr, tr_args) in &traits {
        let subst = crate::rust_poly::trait_tp_subst_map(tr, tr_args);
        for fld in &tr.fields {
            if !fld.is_ghost {
                let fname = sanitize_ident(&fld.name, RUST_RESERVED);
                if seen_fields.insert(fname.clone()) {
                    fields.push((fname, crate::dast::subst_ty_params(&fld.ty, &subst)));
                }
            }
        }
    }
    let mut inst_consts: Vec<(&ConstHir, HashMap<u32, Ty>)> = Vec::new();
    for c in &g.ctx.cp.program.consts {
        if !c.is_ghost && !c.is_static && c.init.is_none() && c.enclosing_type == Some(cls.id) {
            let fname = sanitize_ident(&c.name, RUST_RESERVED);
            if seen_fields.insert(fname) {
                inst_consts.push((c, HashMap::new()));
            }
        }
    }
    for (tr, tr_args) in &traits {
        let subst = crate::rust_poly::trait_tp_subst_map(tr, tr_args);
        for c in &g.ctx.cp.program.consts {
            if !c.is_ghost && !c.is_static && c.init.is_none() && c.enclosing_type == Some(tr.id) {
                let fname = sanitize_ident(&c.name, RUST_RESERVED);
                if seen_fields.insert(fname) {
                    inst_consts.push((c, subst.clone()));
                }
            }
        }
    }
    g.ctx.line("#[derive(Clone, Debug)]");
    g.ctx.line(&format!("struct {name}{tp_unbounded} {{"));
    g.ctx.indent();
    for (fname, raw_ty) in &fields {
        let fty = rust_ty(g.ctx.cp, &g.ctx, raw_ty);
        g.ctx.line(&format!("pub {fname}: {fty},"));
    }
    for (c, subst) in &inst_consts {
        let fname = sanitize_ident(&c.name, RUST_RESERVED);
        let cty_sub = crate::dast::subst_ty_params(&c.ty, subst);
        let fty = rust_ty(g.ctx.cp, &g.ctx, &cty_sub);
        g.ctx.line(&format!("pub {fname}: {fty},"));
    }
    if let Some(pt) = phantom_tuple_ty(&cls.type_params) {
        g.ctx.line(&format!(
            "pub _phantom: std::marker::PhantomData<fn() -> {pt}>,"
        ));
    }
    g.ctx.dedent();
    g.ctx.line("}");
    emit_class_default(g, cls, &fields, &inst_consts, &name, &tp_use)?;
    let display_cls = if cls.module_path.is_empty() {
        format!("_module.{}", cls.name)
    } else {
        format!("{}.{}", cls.module_path.join("."), cls.name)
    };
    let tags_lit = crate::rust_poly::format_tags_slice_lit(&crate::rust_poly::type_tags_for_def(
        g.ctx.cp, cls.id,
    ));
    let display_esc = escape_string_lit(&display_cls, true);
    g.ctx.line(&format!(
        "impl{tp_unbounded} DafnyClassName for {name}{tp_use} {{ fn dafny_class_name() -> &'static str {{ \"{display_esc}\" }} fn dafny_type_tags() -> &'static [&'static str] {{ {tags_lit} }} }}"
    ));
    emit_class_impl(g, cls, &[], &name, &tp_use)?;
    crate::rust_tables::emit_tables(g, cls.id, &name);
    g.ctx.blank();
    Ok(())
}

fn emit_class_default(
    g: &mut RustGen<'_>,
    cls: &ClassHir,
    fields: &[(String, Ty)],
    inst_consts: &[(&ConstHir, HashMap<u32, Ty>)],
    name: &str,
    tp_use: &str,
) -> Result<(), String> {
    let def_bounds =
        fmt_type_params_decl(&cls.type_params, ": Clone + Default + DafnyPrint + 'static");
    g.ctx
        .line(&format!("impl{def_bounds} Default for {name}{tp_use} {{"));
    g.ctx.indent();
    g.ctx.line("fn default() -> Self {");
    g.ctx.indent();
    g.ctx.line("Self {");
    g.ctx.indent();
    let res = (|| -> Result<(), String> {
        for (fname, fty) in fields {
            let fdef = rust_default(g, fty)?;
            g.ctx.line(&format!("{fname}: {fdef},"));
        }
        for (c, subst) in inst_consts {
            let fname = sanitize_ident(&c.name, RUST_RESERVED);
            let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst.clone());
            let fdef = rust_default(g, &c.ty);
            g.ctx.tp_subst = prev_subst;
            g.ctx.line(&format!("{fname}: {},", fdef?));
        }
        Ok(())
    })();
    if res.is_err() {
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.dedent();
        g.ctx.line("}");
        return res;
    }
    if !cls.type_params.is_empty() {
        g.ctx.line("_phantom: std::marker::PhantomData,");
    }
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn collect_class_computed_consts<'a>(
    g: &RustGen<'a>,
    cls: &ClassHir,
    traits: &[(&TraitHir, Vec<Ty>)],
) -> Vec<(&'a ConstHir, HashMap<u32, Ty>)> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for c in &g.ctx.cp.program.consts {
        if !c.is_ghost && !c.is_static && c.init.is_some() && c.enclosing_type == Some(cls.id) {
            let fname = sanitize_ident(&c.name, RUST_RESERVED);
            if seen.insert(fname) {
                out.push((c, HashMap::new()));
            }
        }
    }
    for (tr, tr_args) in traits {
        let subst = crate::rust_poly::trait_tp_subst_map(tr, tr_args);
        for c in &g.ctx.cp.program.consts {
            if !c.is_ghost && !c.is_static && c.init.is_some() && c.enclosing_type == Some(tr.id) {
                let fname = sanitize_ident(&c.name, RUST_RESERVED);
                if seen.insert(fname) {
                    out.push((c, subst.clone()));
                }
            }
        }
    }
    out
}

fn emit_class_computed_const(
    g: &mut RustGen<'_>,
    c: &ConstHir,
    subst: HashMap<u32, Ty>,
) -> Result<(), String> {
    let Some(init) = &c.init else {
        return Ok(());
    };
    let fname = sanitize_ident(&c.name, RUST_RESERVED);
    let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst);
    let cty = rust_ty(g.ctx.cp, &g.ctx, &c.ty);
    let prev_impl = g.impl_kind;
    let prev_this = g.this_override.take();
    g.impl_kind = ImplKind::Class;
    g.this_override = Some("_dafny_this.clone()".to_owned());
    g.ctx.line(&format!(
        "fn _get_{fname}(_dafny_this: DafnyRef<Self>) -> {cty} {{"
    ));
    g.ctx.indent();
    crate::rust_poly::emit_inherited_trait_this_binding(g, c.enclosing_type, false);
    let val = (|| -> Result<String, String> {
        let raw = rust_expr(g, init)?;
        crate::rust_poly::rust_coerce(g, &raw, &init.ty, &c.ty)
    })();
    g.impl_kind = prev_impl;
    g.this_override = prev_this;
    g.ctx.tp_subst = prev_subst;
    g.ctx.line(&val?);
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_class_impl(
    g: &mut RustGen<'_>,
    cls: &ClassHir,
    _traits: &[&TraitHir],
    name: &str,
    tp_use: &str,
) -> Result<(), String> {
    let traits = collect_transitive_traits(g.ctx.cp, cls.id, &[]);
    let mut seen_fns = HashSet::new();
    let mut funcs: Vec<(&FunctionHir, HashMap<u32, Ty>)> = Vec::new();
    for fid in &cls.functions {
        if let Some(f) = g.ctx.cp.functions.get(fid).copied()
            && g.ctx.is_fn_emitted(f)
            && !g.abstract_dead.contains(&f.id)
        {
            seen_fns.insert(f.name.clone());
            funcs.push((f, HashMap::new()));
        }
    }
    for (tr, tr_args) in &traits {
        let subst = crate::rust_poly::trait_tp_subst_map(tr, tr_args);
        for fid in &tr.functions {
            if let Some(f) = g.ctx.cp.functions.get(fid).copied()
                && !f.is_static
                && g.ctx.is_fn_emitted(f)
                && !g.abstract_dead.contains(&f.id)
                && seen_fns.insert(f.name.clone())
            {
                funcs.push((f, subst.clone()));
            }
        }
    }
    let mut seen_methods = HashSet::new();
    let mut methods: Vec<(&MethodHir, HashMap<u32, Ty>)> = Vec::new();
    for mid in &cls.methods {
        if let Some(m) = g.ctx.cp.methods.get(mid).copied()
            && g.ctx.is_method_emitted(m)
            && !g.abstract_dead.contains(&m.id)
        {
            seen_methods.insert(m.name.clone());
            methods.push((m, HashMap::new()));
        }
    }
    for (tr, tr_args) in &traits {
        let subst = crate::rust_poly::trait_tp_subst_map(tr, tr_args);
        for mid in &tr.methods {
            if let Some(m) = g.ctx.cp.methods.get(mid).copied()
                && !m.is_static
                && g.ctx.is_method_emitted(m)
                && !g.abstract_dead.contains(&m.id)
                && seen_methods.insert(m.name.clone())
            {
                methods.push((m, subst.clone()));
            }
        }
    }
    let computed_consts = collect_class_computed_consts(g, cls, &traits);
    if funcs.is_empty() && methods.is_empty() && computed_consts.is_empty() {
        return Ok(());
    }
    let prev_tps = g.in_scope_type_params.clone();
    let prev_owner = g.owner_def_id.replace(cls.id);
    for tp in &cls.type_params {
        g.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }
    let impl_bounds = fmt_type_params_decl(
        &cls.type_params,
        ": Clone + Ord + Default + DafnyPrint + 'static",
    );
    g.ctx.line(&format!("impl{impl_bounds} {name}{tp_use} {{"));
    g.ctx.indent();
    let res = (|| -> Result<(), String> {
        for (c, subst) in computed_consts {
            emit_class_computed_const(g, c, subst)?;
        }
        for (f, subst) in funcs {
            let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst);
            let r = emit_function(g, f, ImplKind::Class);
            g.ctx.tp_subst = prev_subst;
            r?;
        }
        for (m, subst) in methods {
            let prev_subst = std::mem::replace(&mut g.ctx.tp_subst, subst);
            let r = emit_method(g, m, ImplKind::Class);
            g.ctx.tp_subst = prev_subst;
            r?;
        }
        Ok(())
    })();
    g.ctx.dedent();
    g.ctx.line("}");
    g.in_scope_type_params = prev_tps;
    g.owner_def_id = prev_owner;
    res
}

fn emit_const(g: &mut RustGen<'_>, c: &ConstHir) -> Result<(), String> {
    g.ctx.enter(c.span);
    let name = g.ctx.const_name(c.id);
    if c.is_static
        && let Some(eid) = c.enclosing_type
        && enclosing_takes_tp_args(g.ctx.cp, eid, true)
    {
        let otps = owner_type_params(g.ctx.cp, eid);
        let prev_tps = g.in_scope_type_params.clone();
        let prev_td = std::mem::take(&mut g.type_param_defaults);
        let mut params = Vec::new();
        for tp in otps {
            g.in_scope_type_params
                .insert(sanitize_ident(&tp.name, RUST_RESERVED));
            if tp.is_auto_init {
                let td = format!("_td_{}", tp.id);
                let tp_ty = sanitize_ident(&tp.name, RUST_RESERVED);
                g.type_param_defaults.insert(tp.id, format!("{td}.clone()"));
                params.push(format!("{td}: {tp_ty}"));
            }
        }
        let tp_decl = fmt_type_params_decl(otps, ": Clone + Ord + Default + DafnyPrint + 'static");
        let ty = rust_ty(g.ctx.cp, &g.ctx, &c.ty);
        let expr_s = match &c.init {
            Some(init) => rust_expr(g, init)?,
            None => rust_default(g, &c.ty)?,
        };
        g.in_scope_type_params = prev_tps;
        g.type_param_defaults = prev_td;
        g.ctx.line(&format!(
            "fn {name}{tp_decl}({}) -> {ty} {{ {expr_s} }}",
            params.join(", ")
        ));
        return Ok(());
    }
    let ty = rust_ty(g.ctx.cp, &g.ctx, &c.ty);
    let expr_s = match &c.init {
        Some(init) => rust_expr(g, init)?,
        None => rust_default(g, &c.ty)?,
    };
    g.ctx.line(&format!("fn {name}() -> {ty} {{ {expr_s} }}"));
    Ok(())
}

fn collect_proxy_ids(ctx: &CodegenCtx<'_>, ty: &Ty, out: &mut Vec<u32>) {
    match ctx.cp.unwrap_ty(ty) {
        Ty::TypeParam { id, .. } => {
            if let Some(sub) = ctx.tp_subst.get(id) {
                collect_proxy_ids(ctx, sub, out);
            }
        }
        Ty::Proxy(id) => {
            if !out.contains(id) {
                out.push(*id);
            }
        }
        Ty::Ghost(i)
        | Ty::Seq(i)
        | Ty::Set(i)
        | Ty::ISet(i)
        | Ty::MultiSet(i)
        | Ty::Array { elem: i, .. } => collect_proxy_ids(ctx, i, out),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            collect_proxy_ids(ctx, k, out);
            collect_proxy_ids(ctx, v, out);
        }
        Ty::Tuple(ts) => {
            for t in ts {
                if !matches!(t, Ty::Ghost(_)) {
                    collect_proxy_ids(ctx, t, out);
                }
            }
        }
        Ty::Datatype { args, .. } | Ty::Class { args, .. } | Ty::Trait { args, .. } => {
            for a in args {
                collect_proxy_ids(ctx, a, out);
            }
        }
        Ty::Arrow { params, ret, .. } => {
            for p in params {
                if !matches!(p, Ty::Ghost(_)) {
                    collect_proxy_ids(ctx, p, out);
                }
            }
            collect_proxy_ids(ctx, ret, out);
        }
        _ => {}
    }
}

pub(crate) fn setup_proxy_type_params(
    ctx: &mut CodegenCtx<'_>,
    explicit_tps: &[TypeParamHir],
    sig_tys: &[&Ty],
) -> (HashMap<u32, String>, String) {
    let mut ids = Vec::new();
    for ty in sig_tys {
        collect_proxy_ids(ctx, ty, &mut ids);
    }
    let mut map = HashMap::new();
    let mut parts: Vec<String> = explicit_tps
        .iter()
        .map(|tp| {
            format!(
                "{}: Clone + Ord + Default + DafnyPrint + 'static",
                sanitize_ident(&tp.name, RUST_RESERVED)
            )
        })
        .collect();
    for (idx, id) in ids.into_iter().enumerate() {
        let name = format!("_P{idx}");
        map.insert(id, name.clone());
        parts.push(format!(
            "{name}: Clone + Ord + Default + DafnyPrint + 'static"
        ));
    }
    let prev = std::mem::replace(&mut ctx.proxy_type_params, map);
    let decl = if parts.is_empty() {
        String::new()
    } else {
        format!("<{}>", parts.join(", "))
    };
    (prev, decl)
}

fn push_receiver_param(
    g: &mut RustGen<'_>,
    newtype_base_ty: Option<&str>,
    params: &mut Vec<String>,
) {
    if let Some(base_ty) = newtype_base_ty {
        params.push(format!("_this: {base_ty}"));
        g.this_override = Some("_this.clone()".to_owned());
    } else {
        match g.impl_kind {
            ImplKind::Datatype => {
                params.push("&self".to_owned());
                g.this_override = Some("self.clone()".to_owned());
            }
            ImplKind::Class => {
                params.push("_dafny_this: DafnyRef<Self>".to_owned());
                g.this_override = Some("_dafny_this.clone()".to_owned());
            }
            ImplKind::None | ImplKind::Newtype => {}
        }
    }
}

/// Declares one `_td_*` default-value parameter per auto-init type parameter
/// and returns each as a `(name, type)` pair.
pub(crate) fn push_type_default_params(
    g: &mut RustGen<'_>,
    type_params: &[TypeParamHir],
    params: &mut Vec<String>,
) -> Vec<(String, String)> {
    let mut added = Vec::new();
    for tp in type_params.iter().filter(|tp| tp.is_auto_init) {
        let td = format!("_td_{}", tp.id);
        let tp_ty = sanitize_ident(&tp.name, RUST_RESERVED);
        g.type_param_defaults.insert(tp.id, format!("{td}.clone()"));
        params.push(format!("{td}: {tp_ty}"));
        added.push((td, tp_ty));
    }
    added
}

fn emit_function(g: &mut RustGen<'_>, f: &FunctionHir, owner_kind: ImplKind) -> Result<(), String> {
    emit_function_ex(g, f, owner_kind, None)
}

pub(crate) fn emit_function_ex(
    g: &mut RustGen<'_>,
    f: &FunctionHir,
    owner_kind: ImplKind,
    newtype_base_ty: Option<&str>,
) -> Result<(), String> {
    g.ctx.enter(f.span);
    let result = f.return_var.iter();
    for p in f.params.iter().filter(|p| !p.is_ghost).chain(result) {
        g.ctx.at.set(p.span);
        g.ctx.check_rust_type(g.ctx.cp.unwrap_ty(&p.ty));
    }
    g.ctx.at.set(f.span);
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let prev_impl = g.impl_kind;
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let prev_this = g.this_override.take();
    let prev_tail = g.tail_target.take();
    let new_ghost = f.by_method.as_deref().map_or_else(HashSet::new, |stmts| {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        collect_ghost_locals(&f.params, &rets, stmts)
    });
    let prev_ghost = std::mem::replace(&mut g.ghost_locals, new_ghost);
    let prev_tps = g.in_scope_type_params.clone();
    for tp in &f.type_params {
        g.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }

    g.impl_kind = if newtype_base_ty.is_some() {
        ImplKind::Newtype
    } else if f.is_static {
        ImplKind::None
    } else {
        owner_kind
    };

    let fn_name = g.ctx.fn_name(f.id);
    let mut sig_tys: Vec<&Ty> = f
        .params
        .iter()
        .filter(|p| !p.is_ghost)
        .map(|p| &p.ty)
        .collect();
    sig_tys.push(&f.return_ty);
    let (prev_proxies, tp_decl) = setup_proxy_type_params(&mut g.ctx, &f.type_params, &sig_tys);
    let mut params = Vec::new();
    push_receiver_param(g, newtype_base_ty, &mut params);
    push_type_default_params(g, &f.type_params, &mut params);
    let mut param_names = Vec::new();
    for p in &f.params {
        if !p.is_ghost {
            let pname = g.ctx.local_name(p);
            let pty = rust_ty(g.ctx.cp, &g.ctx, &p.ty);
            param_names.push(pname.clone());
            params.push(format!("{pname}: {pty}"));
        }
    }
    let ret_ty = rust_ty(g.ctx.cp, &g.ctx, &f.return_ty);
    g.ctx.line(&format!(
        "fn {fn_name}{tp_decl}({}) -> {ret_ty} {{",
        params.join(", ")
    ));
    g.ctx.indent();
    crate::rust_poly::emit_inherited_trait_this_binding(g, f.enclosing_datatype, f.is_static);
    let res = emit_function_body(g, f, &param_names, &ret_ty);
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.blank();
    g.impl_kind = prev_impl;
    g.in_scope_type_params = prev_tps;
    g.ctx.proxy_type_params = prev_proxies;
    g.ghost_locals = prev_ghost;
    g.type_param_defaults = prev_td;
    g.this_override = prev_this;
    g.tail_target = prev_tail;
    res
}

/// Rebinds the parameters as mutable and opens the loop that tail calls `continue`.
fn open_rust_tail_loop(g: &mut RustGen<'_>, param_names: &[String]) {
    if g.impl_kind == ImplKind::Class {
        g.ctx.line("let mut _dafny_this = _dafny_this;");
    }
    for pn in param_names {
        g.ctx.line(&format!("let mut {pn} = {pn};"));
    }
    g.ctx.line("'tail_loop: loop {");
    g.ctx.indent();
}

fn emit_function_body(
    g: &mut RustGen<'_>,
    f: &FunctionHir,
    param_names: &[String],
    ret_ty: &str,
) -> Result<(), String> {
    if let Some(stmts) = &f.by_method {
        let rets: Vec<VarDeclHir> = f.return_var.iter().cloned().collect();
        let ret_ids: Vec<LocalId> = rets.iter().map(|r| r.id).collect();
        for rv in &rets {
            let rname = g.ctx.local_name(rv);
            let def = rust_default(g, &rv.ty)?;
            g.ctx.line(&format!("let mut {rname}: {ret_ty} = {def};"));
        }
        let is_tail = matches!(g.impl_kind, ImplKind::None | ImplKind::Class)
            && stmts_have_tail_self_call(g.ctx.cp, &g.ghost_locals, f.id, &ret_ids, stmts);
        if is_tail {
            g.tail_target = Some(RustTailTarget {
                id: f.id,
                ret_ids,
                ret_ty: Some(f.return_ty.clone()),
                param_names: param_names.to_vec(),
                has_this: g.impl_kind == ImplKind::Class,
            });
            open_rust_tail_loop(g, param_names);
        }
        emit_method_stmt_seq(g, stmts, &rets, is_tail)?;
        if is_tail {
            if let Some(rv) = &f.return_var {
                let rname = g.ctx.local_name(rv);
                g.ctx.line(&format!("return {rname};"));
            }
            g.ctx.dedent();
            g.ctx.line("}");
        } else if let Some(rv) = &f.return_var {
            let rname = g.ctx.local_name(rv);
            g.ctx.line(&rname);
        }
    } else if let Some(body) = &f.body {
        if matches!(g.impl_kind, ImplKind::None | ImplKind::Class)
            && expr_has_tail_fn_call(body, f.id)
        {
            let tail = RustTailTarget {
                id: f.id,
                ret_ids: Vec::new(),
                ret_ty: Some(f.return_ty.clone()),
                param_names: param_names.to_vec(),
                has_this: g.impl_kind == ImplKind::Class,
            };
            open_rust_tail_loop(g, param_names);
            emit_rust_tail_fn_expr(g, body, &tail)?;
            g.ctx.dedent();
            g.ctx.line("}");
        } else {
            let b = rust_expr(g, body)?;
            let b = crate::rust_poly::rust_coerce(g, &b, &body.ty, &f.return_ty)?;
            g.ctx.line(&b);
        }
    } else {
        let def = rust_default(g, &f.return_ty)?;
        g.ctx.line(&def);
    }
    Ok(())
}

fn emit_method(g: &mut RustGen<'_>, m: &MethodHir, owner_kind: ImplKind) -> Result<(), String> {
    emit_method_ex(g, m, owner_kind, None)
}

pub(crate) fn emit_method_ex(
    g: &mut RustGen<'_>,
    m: &MethodHir,
    owner_kind: ImplKind,
    newtype_base_ty: Option<&str>,
) -> Result<(), String> {
    g.ctx.enter(m.span);
    for p in m.params.iter().chain(&m.returns).filter(|p| !p.is_ghost) {
        g.ctx.at.set(p.span);
        g.ctx.check_rust_type(g.ctx.cp.unwrap_ty(&p.ty));
    }
    g.ctx.at.set(m.span);
    g.ctx.locals.clear();
    g.ctx.local_aliases.clear();
    let prev_impl = g.impl_kind;
    let prev_td = std::mem::take(&mut g.type_param_defaults);
    let prev_this = g.this_override.take();
    let prev_tail = g.tail_target.take();
    let new_ghost = collect_ghost_locals(&m.params, &m.returns, m.body.as_deref().unwrap_or(&[]));
    let prev_ghost = std::mem::replace(&mut g.ghost_locals, new_ghost);
    let prev_tps = g.in_scope_type_params.clone();
    for tp in &m.type_params {
        g.in_scope_type_params
            .insert(sanitize_ident(&tp.name, RUST_RESERVED));
    }

    g.impl_kind = if newtype_base_ty.is_some() {
        ImplKind::Newtype
    } else if m.is_static {
        ImplKind::None
    } else {
        owner_kind
    };

    let mname = g.ctx.method_name(m.id);
    let sig_tys: Vec<&Ty> = m
        .params
        .iter()
        .chain(m.returns.iter())
        .filter(|p| !p.is_ghost)
        .map(|p| &p.ty)
        .collect();
    let (prev_proxies, tp_decl) = setup_proxy_type_params(&mut g.ctx, &m.type_params, &sig_tys);
    let mut params = Vec::new();
    push_receiver_param(g, newtype_base_ty, &mut params);
    push_type_default_params(g, &m.type_params, &mut params);
    let mut param_names = Vec::new();
    for p in &m.params {
        if !p.is_ghost {
            let pname = g.ctx.local_name(p);
            let pty = rust_ty(g.ctx.cp, &g.ctx, &p.ty);
            param_names.push(pname.clone());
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
    crate::rust_poly::emit_inherited_trait_this_binding(g, m.enclosing_datatype, m.is_static);
    let res = emit_method_body(g, m, &param_names, &non_ghost_rets);
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.blank();
    g.impl_kind = prev_impl;
    g.in_scope_type_params = prev_tps;
    g.ctx.proxy_type_params = prev_proxies;
    g.ghost_locals = prev_ghost;
    g.type_param_defaults = prev_td;
    g.this_override = prev_this;
    g.tail_target = prev_tail;
    res
}

fn emit_method_body(
    g: &mut RustGen<'_>,
    m: &MethodHir,
    param_names: &[String],
    non_ghost_rets: &[&VarDeclHir],
) -> Result<(), String> {
    let ret_ids: Vec<LocalId> = non_ghost_rets.iter().map(|r| r.id).collect();
    for r in non_ghost_rets {
        let rname = g.ctx.local_name(r);
        let rty = rust_ty(g.ctx.cp, &g.ctx, &r.ty);
        let rdef = rust_default(g, &r.ty)?;
        g.ctx.line(&format!("let mut {rname}: {rty} = {rdef};"));
    }
    let body = m.body.as_deref().unwrap_or(&[]);
    let is_tail = matches!(g.impl_kind, ImplKind::None | ImplKind::Class)
        && stmts_have_tail_self_call(g.ctx.cp, &g.ghost_locals, m.id, &ret_ids, body);
    if is_tail {
        g.tail_target = Some(RustTailTarget {
            id: m.id,
            ret_ids,
            ret_ty: None,
            param_names: param_names.to_vec(),
            has_this: g.impl_kind == ImplKind::Class,
        });
        open_rust_tail_loop(g, param_names);
    }
    emit_method_stmt_seq(g, body, &m.returns, is_tail)?;
    let names: Vec<String> = non_ghost_rets.iter().map(|r| g.ctx.local_name(r)).collect();
    let ret_expr = match names.as_slice() {
        [] => None,
        [name] => Some(name.clone()),
        _ => Some(format!("({})", names.join(", "))),
    };
    if is_tail {
        let ret_stmt = ret_expr.map_or_else(|| "return;".to_owned(), |r| format!("return {r};"));
        g.ctx.line(&ret_stmt);
        g.ctx.dedent();
        g.ctx.line("}");
    } else if let Some(r) = ret_expr {
        g.ctx.line(&r);
    }
    Ok(())
}

pub(crate) fn emit_method_stmt_seq(
    g: &mut RustGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    let last_exec = if in_tail {
        stmts
            .iter()
            .rposition(|s| !is_compiled_noop(g.ctx.cp, &g.ghost_locals, s))
    } else {
        None
    };
    for (idx, s) in stmts.iter().enumerate() {
        emit_stmt_impl(g, s, all_returns, last_exec == Some(idx), None)?;
    }
    Ok(())
}

pub(crate) fn emit_method_stmt(
    g: &mut RustGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    emit_stmt_impl(g, stmt, all_returns, false, None)
}

fn emit_stmt_impl(
    g: &mut RustGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
    in_tail: bool,
    dafny_label: Option<String>,
) -> Result<(), String> {
    if is_ghost_stmt_in(g.ctx.cp, stmt) || is_compiled_noop(g.ctx.cp, &g.ghost_locals, stmt) {
        return Ok(());
    }
    g.ctx.at.set(stmt.span);
    if let Some(outer_lbl) = dafny_label.as_ref()
        && !matches!(
            stmt.kind,
            TypedStmtKind::Block(_) | TypedStmtKind::While { .. } | TypedStmtKind::For { .. }
        )
    {
        let rust_lbl = g.ctx.fresh_tmp("'_blk");
        g.ctx.loop_stack.push(LoopFrame {
            dafny_label: Some(outer_lbl.clone()),
            break_label: rust_lbl.clone(),
            continue_label: String::new(),
            is_loop: false,
            is_rust_for_step: false,
            is_targeted: false,
        });
        g.ctx.line(&format!("{rust_lbl}: {{"));
        g.ctx.indent();
        let res = emit_stmt_impl(g, stmt, all_returns, in_tail, None);
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.loop_stack.pop();
        return res;
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => emit_block_stmt(g, stmts, all_returns, in_tail, dafny_label),
        TypedStmtKind::VarDecl { vars, init } => emit_var_decl(g, vars, init.as_ref()),
        TypedStmtKind::Assign { lhs, rhs } => emit_assign(g, lhs, rhs, in_tail),
        TypedStmtKind::MethodCall {
            method,
            type_args,
            receiver,
            args,
            outs,
            ..
        } => emit_method_call(
            g,
            *method,
            type_args,
            receiver.as_ref(),
            args,
            outs,
            in_tail,
        ),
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
            in_tail,
        ),
        TypedStmtKind::IfCase { cases } => emit_if_case_stmt(g, cases, all_returns, in_tail),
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
            emit_match_stmt(g, scrutinee, cases, all_returns, in_tail)
        }
        _ => emit_stmt_tail(g, stmt, all_returns, in_tail),
    }
}

fn emit_stmt_tail(
    g: &mut RustGen<'_>,
    stmt: &TypedStmt,
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    match &stmt.kind {
        TypedStmtKind::Expect { expr, msg } => {
            // Dafny's Rust code ignores the message and prints the operands of an equality.
            let _ = msg;
            if let TypedExprKind::Binary {
                op: BinOp::Eq,
                left,
                right,
            } = &expr.kind
            {
                let ls = rust_expr(g, left)?;
                let rs = rust_expr(g, right)?;
                let (e0, e1) = (g.ctx.fresh_tmp("_e0"), g.ctx.fresh_tmp("_e1"));
                let as_locals = TypedExpr {
                    kind: TypedExprKind::Binary {
                        op: BinOp::Eq,
                        left: Box::new(expect_operand(g, &e0, left)),
                        right: Box::new(expect_operand(g, &e1, right)),
                    },
                    ty: expr.ty.clone(),
                    span: expr.span,
                };
                let es = rust_expr(g, &as_locals)?;
                g.ctx.line(&format!("let {e0} = {ls}; let {e1} = {rs};"));
                g.ctx.line(&format!("if !({es}) {{ print!(\"\\nLeft:\\n{{}}\\nRight:\\n{{}}\", DafnyFmtRaw(&({e0})), DafnyFmtRaw(&({e1}))); panic!(\"Halt\"); }}"));
            } else {
                let es = rust_expr(g, expr)?;
                g.ctx.line(&format!("if !({es}) {{ panic!(\"Halt\"); }}"));
            }
            Ok(())
        }
        TypedStmtKind::Return { values } => emit_return_stmt(g, values, all_returns),
        TypedStmtKind::Break { label, count } => emit_break_stmt(g, label.as_deref(), *count),
        TypedStmtKind::Continue { label, count } => emit_continue_stmt(g, label.as_deref(), *count),
        TypedStmtKind::Label { label, stmt } => {
            emit_stmt_impl(g, stmt, all_returns, in_tail, Some(label.clone()))
        }
        TypedStmtKind::Print(args) => {
            for arg in args {
                let as_s = rust_expr(g, arg)?;
                let fmt_macro = if matches!(
                    g.ctx.cp.unwrap_ty(&arg.ty),
                    Ty::Seq(elem) if matches!(g.ctx.cp.unwrap_ty(elem), Ty::TypeParam { .. })
                ) {
                    "DafnyFmt"
                } else {
                    "DafnyFmtRaw"
                };
                g.ctx
                    .line(&format!("print!(\"{{}}\", {fmt_macro}(&({as_s})));"));
            }
            Ok(())
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            let mut target_vars = Vec::new();
            let mut has_non_local = false;
            for l in lhs {
                if is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l) {
                    continue;
                }
                if let TypedAssignLhs::Local(id, name, ty, _) = l {
                    target_vars.push((*id, g.ctx.lookup_local(*id, name), ty.clone()));
                } else {
                    has_non_local = true;
                }
            }
            if has_non_local {
                return Err(
                    "assign-such-that (`:|`) to non-local LHS is not supported in Rust codegen"
                        .to_owned(),
                );
            }
            if !target_vars.is_empty() {
                emit_rust_such_that_multi(g, &target_vars, predicate)?;
            }
            Ok(())
        }
        TypedStmtKind::Forall {
            binders,
            range,
            body: Some(stmts),
            ..
        } if !stmts
            .iter()
            .all(|s| is_compiled_noop(g.ctx.cp, &g.ghost_locals, s)) =>
        {
            // For larger arrays, `compile_errors` has the error.
            if let Some(assignment) = forall_assignment(binders, range.as_ref(), stmts)
                && assignment.array_with_dims_over(6).is_none()
                && !assignment.is_sequential(g.ctx.cp)
            {
                g.ctx.refuse_forall(g.ctx.at.get());
            }
            emit_rust_forall(g, binders, range.as_ref(), stmts, all_returns)
        }
        _ => Ok(()),
    }
}

fn emit_block_stmt(
    g: &mut RustGen<'_>,
    stmts: &[TypedStmt],
    all_returns: &[VarDeclHir],
    in_tail: bool,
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
            is_targeted: false,
        });
        g.ctx.line(&format!("{rust_lbl}: {{"));
        g.ctx.indent();
        let res = emit_method_stmt_seq(g, stmts, all_returns, in_tail);
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.loop_stack.pop();
        res
    } else {
        emit_method_stmt_seq(g, stmts, all_returns, in_tail)
    }
}

/// Condition of an `if` or `while` guard. Dafny compiles `while *` to a loop that never runs, and
/// `if *` to its `then` branch only when there is an `else` branch, so `*` has the value `star`.
fn rust_guard(g: &mut RustGen<'_>, cond: Option<&TypedExpr>, star: bool) -> Result<String, String> {
    cond.map_or_else(|| Ok(star.to_string()), |c| rust_expr(g, c))
}

fn emit_if_stmt(
    g: &mut RustGen<'_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    let cs = rust_guard(g, cond, else_branch.is_some())?;
    g.ctx.line(&format!("if {cs} {{"));
    g.ctx.indent();
    emit_method_stmt_seq(g, then_branch, all_returns, in_tail)?;
    g.ctx.dedent();
    if let Some(el) = else_branch {
        g.ctx.line("} else {");
        g.ctx.indent();
        emit_stmt_impl(g, el, all_returns, in_tail, None)?;
        g.ctx.dedent();
    }
    g.ctx.line("}");
    Ok(())
}

fn emit_if_case_stmt<S>(
    g: &mut RustGen<'_>,
    cases: &[(TypedExpr, Vec<TypedStmt>, S)],
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    for (idx, (guard, body, _)) in cases.iter().enumerate() {
        let gs = rust_expr(g, guard)?;
        let kw = if idx == 0 { "if" } else { "} else if" };
        g.ctx.line(&format!("{kw} {gs} {{"));
        g.ctx.indent();
        emit_method_stmt_seq(g, body, all_returns, in_tail)?;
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
    let cs = rust_guard(g, cond, false)?;
    let loop_lbl = g.ctx.fresh_tmp("'_loop");
    g.ctx.loop_stack.push(LoopFrame {
        dafny_label,
        break_label: loop_lbl.clone(),
        continue_label: loop_lbl.clone(),
        is_loop: true,
        is_rust_for_step: false,
        is_targeted: false,
    });
    g.ctx.line(&format!("{loop_lbl}: while {cs} {{"));
    g.ctx.indent();
    let res = body.map_or(Ok(()), |b| emit_method_stmt_seq(g, b, all_returns, false));
    g.ctx.dedent();
    g.ctx.line("}");
    g.ctx.loop_stack.pop();
    res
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
    let vname = g.ctx.local_name(spec.var);
    let ss = rust_expr(g, spec.start)?;
    let loop_lbl = g.ctx.fresh_tmp("'_for");
    let step_lbl = g.ctx.fresh_tmp("'_step");
    g.ctx.line(&format!("let mut {vname}: DafnyInt = {ss};"));
    let limit_var = match spec.end {
        Some(end_e) => {
            let es = rust_expr(g, end_e)?;
            let lv = g.ctx.fresh_tmp("_for_end");
            g.ctx.line(&format!("let {lv}: DafnyInt = {es};"));
            Some(lv)
        }
        None => None,
    };
    if spec.dir == ForDir::To {
        g.ctx.loop_stack.push(LoopFrame {
            dafny_label: spec.dafny_label.clone(),
            break_label: loop_lbl.clone(),
            continue_label: step_lbl.clone(),
            is_loop: true,
            is_rust_for_step: true,
            is_targeted: false,
        });
        if let Some(lv) = &limit_var {
            g.ctx.line(&format!("{loop_lbl}: while {vname} < {lv} {{"));
        } else {
            g.ctx.line(&format!("{loop_lbl}: loop {{"));
        }
        g.ctx.indent();
        g.ctx.line(&format!("{step_lbl}: {{"));
        g.ctx.indent();
        let res = spec
            .body
            .map_or(Ok(()), |b| emit_method_stmt_seq(g, b, all_returns, false));
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.line(&format!("{vname} += DafnyInt::S(1);"));
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.loop_stack.pop();
        res
    } else {
        g.ctx.loop_stack.push(LoopFrame {
            dafny_label: spec.dafny_label.clone(),
            break_label: loop_lbl.clone(),
            continue_label: loop_lbl.clone(),
            is_loop: true,
            is_rust_for_step: false,
            is_targeted: false,
        });
        if let Some(lv) = &limit_var {
            g.ctx.line(&format!("{loop_lbl}: while {vname} > {lv} {{"));
        } else {
            g.ctx.line(&format!("{loop_lbl}: loop {{"));
        }
        g.ctx.indent();
        g.ctx.line(&format!("{vname} -= DafnyInt::S(1);"));
        let res = spec
            .body
            .map_or(Ok(()), |b| emit_method_stmt_seq(g, b, all_returns, false));
        g.ctx.dedent();
        g.ctx.line("}");
        g.ctx.loop_stack.pop();
        res
    }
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
    let exec_rets: Vec<&VarDeclHir> = all_returns.iter().filter(|r| !r.is_ghost).collect();
    if exec_vals.is_empty() {
        g.ctx.line("return;");
    } else if exec_vals.len() == 1 {
        let mut v = rust_expr(g, exec_vals[0])?;
        if let Some(rt) = exec_rets.first() {
            v = crate::rust_poly::rust_coerce(g, &v, &exec_vals[0].ty, &rt.ty)?;
        }
        g.ctx.line(&format!("return {v};"));
    } else {
        let mut vs = Vec::with_capacity(exec_vals.len());
        for (idx, v) in exec_vals.iter().enumerate() {
            let mut expr_s = rust_expr(g, v)?;
            if let Some(rt) = exec_rets.get(idx) {
                expr_s = crate::rust_poly::rust_coerce(g, &expr_s, &v.ty, &rt.ty)?;
            }
            vs.push(expr_s);
        }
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

fn emit_continue_stmt(
    g: &mut RustGen<'_>,
    label: Option<&str>,
    count: usize,
) -> Result<(), String> {
    if let Some(frame) = g.ctx.resolve_continue_target(label, count) {
        let lbl = frame.continue_label.clone();
        if frame.is_rust_for_step {
            g.ctx.line(&format!("break {lbl};"));
        } else {
            g.ctx.line(&format!("continue {lbl};"));
        }
    } else if label.is_none() && count <= 1 {
        g.ctx.line("continue;");
    } else {
        return Err("unresolved `continue` target in Rust codegen".to_owned());
    }
    Ok(())
}

fn rust_match_scrutinee(cp: &CompiledProgram<'_>, scrutinee_ty: &Ty, sc: String) -> String {
    let is_co = matches!(
        cp.unwrap_ty(scrutinee_ty),
        Ty::Datatype { id, .. } if cp.datatypes.get(id).is_some_and(|d| d.is_codatatype)
    );
    if is_co { format!("({sc}).force()") } else { sc }
}

const fn is_catch_all(pattern: &TypedPattern) -> bool {
    matches!(pattern, TypedPattern::Wildcard(_, _) | TypedPattern::Var(_))
}

/// Whether a Rust `match` cannot express `pat`: it tests a literal, or looks into a box or a lazy value.
fn pattern_needs_guards(cp: &CompiledProgram<'_>, pat: &TypedPattern) -> bool {
    match pat {
        TypedPattern::Wildcard(_, _) | TypedPattern::Var(_) => false,
        TypedPattern::Lit(_) => true,
        TypedPattern::Tuple { elems, .. } => elems.iter().any(|e| pattern_needs_guards(cp, e)),
        TypedPattern::Or { left, right, .. } => {
            pattern_needs_guards(cp, left) || pattern_needs_guards(cp, right)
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
            if dt.is_codatatype
                && args
                    .iter()
                    .any(|a| !matches!(a, TypedPattern::Wildcard(_, _) | TypedPattern::Var(_)))
            {
                return true;
            }
            let Some(ctor) = dt.ctors.get(*ctor_idx) else {
                return false;
            };
            exec_pattern_ctor_args(ctor, args)
                .into_iter()
                .any(|(f, p)| {
                    (!matches!(p, TypedPattern::Wildcard(_, _))
                        && is_boxed_field(cp, *datatype, &f.ty))
                        || pattern_needs_guards(cp, p)
                })
        }
    }
}

fn emit_match_stmt(
    g: &mut RustGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseStmt],
    all_returns: &[VarDeclHir],
    in_tail: bool,
) -> Result<(), String> {
    let sc = rust_expr(g, scrutinee)?;
    let needs_guards = cases
        .iter()
        .any(|c| pattern_needs_guards(g.ctx.cp, &c.pattern));
    if !needs_guards {
        let sc_match = rust_match_scrutinee(g.ctx.cp, &scrutinee.ty, sc);
        g.ctx.line(&format!("match {sc_match} {{"));
        g.ctx.indent();
        let mut has_wildcard = false;
        for c in cases {
            has_wildcard |= is_catch_all(&c.pattern);
            g.ctx.register_pattern_aliases(&c.pattern);
            let pat = rust_pattern(g, &c.pattern)?;
            g.ctx.line(&format!("{pat} => {{"));
            g.ctx.indent();
            emit_method_stmt_seq(g, &c.body, all_returns, in_tail)?;
            g.ctx.dedent();
            g.ctx.line("}");
        }
        if !has_wildcard {
            g.ctx.line("_ => unreachable!(),");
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
        emit_rust_pattern_guard(g, &sc_var, &c.pattern, &mut |g_inner| {
            emit_method_stmt_seq(g_inner, &c.body, all_returns, in_tail)?;
            g_inner.ctx.line(&format!("break {done_lbl};"));
            Ok(())
        })?;
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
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
        TypedPattern::Tuple { elems, ty, .. } => {
            emit_rust_tuple_pattern_guard(g, scrut, elems, ty, on_match)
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
            let (match_dt, scrut_val) = if dt.is_codatatype {
                (format!("{dt_name}Repr"), format!("({scrut}).force()"))
            } else {
                (dt_name, scrut.to_owned())
            };
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            let non_ghost_empty = ctor.params.iter().all(|p| p.is_ghost);
            if non_ghost_empty {
                g.ctx
                    .line(&format!("if let {match_dt}::{cname} = &{scrut_val} {{"));
                g.ctx.indent();
                on_match(g)?;
                g.ctx.dedent();
                g.ctx.line("}");
                return Ok(());
            }
            if args.is_empty() {
                g.ctx.line(&format!(
                    "if let {match_dt}::{cname} {{ .. }} = &{scrut_val} {{"
                ));
                g.ctx.indent();
                on_match(g)?;
                g.ctx.dedent();
                g.ctx.line("}");
                return Ok(());
            }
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
                    let access = if boxed {
                        format!("(**{tmp})")
                    } else {
                        format!("(*{tmp})")
                    };
                    sub_checks.push((access, subpat));
                }
            }
            g.ctx.line(&format!(
                "if let {match_dt}::{cname} {{ {} }} = &{scrut_val} {{",
                field_binds.join(", ")
            ));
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
    ty: &Ty,
    on_match: &mut dyn FnMut(&mut RustGen<'_>) -> Result<(), String>,
) -> Result<(), String> {
    let checks: Vec<(String, &TypedPattern)> = compiled_tuple_indices(g.ctx.cp, ty).map_or_else(
        || {
            elems
                .iter()
                .enumerate()
                .filter(|(_, p)| !matches!(p, TypedPattern::Wildcard(_, _)))
                .map(|(i, p)| (format!("{scrut}.{i}"), p))
                .collect()
        },
        |ids| {
            ids.into_iter()
                .enumerate()
                .filter_map(|(ci, oi)| elems.get(oi).map(|p| (ci, p)))
                .filter(|(_, p)| !matches!(p, TypedPattern::Wildcard(_, _)))
                .map(|(ci, p)| (format!("{scrut}.{ci}"), p))
                .collect()
        },
    );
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

fn emit_var_binding(g: &mut RustGen<'_>, v: &VarDeclHir, value: &str) {
    if let Some(hfield) = g.hoisted_locals.get(&v.id).cloned() {
        g.ctx
            .line(&format!("_dafny_this.borrow_mut().{hfield} = {value};"));
    } else {
        let vname = g.ctx.local_name(v);
        let vty = rust_ty(g.ctx.cp, &g.ctx, &v.ty);
        g.ctx.line(&format!("let mut {vname}: {vty} = {value};"));
    }
}

fn emit_default_var_decls(g: &mut RustGen<'_>, vars: &[&VarDeclHir]) -> Result<(), String> {
    for v in vars {
        let def = rust_default(g, &v.ty)?;
        emit_var_binding(g, v, &def);
    }
    Ok(())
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
    for v in &exec_vars {
        g.ctx.at.set(v.span);
        g.ctx.check_rust_type(g.ctx.cp.unwrap_ty(&v.ty));
    }
    match init {
        Some(TypedVarInit::Assign(rhss)) => {
            if let Some(pairs) = exec_var_decl_inits(vars, rhss) {
                for (v, r) in pairs {
                    let r_s = crate::rust_poly::rust_var_init_coerced(g, r, &v.ty)?;
                    emit_var_binding(g, v, &r_s);
                }
            } else {
                emit_default_var_decls(g, &exec_vars)?;
            }
        }
        Some(TypedVarInit::SuchThat { predicate, .. }) => {
            let mut target_vars = Vec::with_capacity(exec_vars.len());
            for v in &exec_vars {
                let vname = g.ctx.local_name(v);
                let vty = rust_ty(g.ctx.cp, &g.ctx, &v.ty);
                let def = rust_default(g, &v.ty)?;
                g.ctx.line(&format!("let mut {vname}: {vty} = {def};"));
                target_vars.push((v.id, vname, v.ty.clone()));
            }
            emit_rust_such_that_multi(g, &target_vars, predicate)?;
            for (vid, vname, _) in &target_vars {
                if let Some(hfield) = g.hoisted_locals.get(vid).cloned() {
                    g.ctx
                        .line(&format!("_dafny_this.borrow_mut().{hfield} = {vname};"));
                }
            }
        }
        None => emit_default_var_decls(g, &exec_vars)?,
    }
    Ok(())
}

fn emit_assign(
    g: &mut RustGen<'_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
    in_tail: bool,
) -> Result<(), String> {
    if in_tail
        && let Some(tt) = g.tail_target.clone()
        && let Some((recv, fn_args)) =
            tail_fn_assign_call(g.ctx.cp, &g.ghost_locals, tt.id, &tt.ret_ids, lhs, rhs)
    {
        let f_hir = g.ctx.cp.functions.get(&tt.id).copied();
        let new_vals: Vec<String> = exec_call_args(f_hir.map(|f| f.params.as_slice()), fn_args)
            .into_iter()
            .map(|a| rust_expr(g, a))
            .collect::<Result<_, _>>()?;
        emit_rust_tail_continue(g, &tt, recv, &new_vals)?;
        return Ok(());
    }
    let pairs: Vec<(&TypedAssignLhs, &TypedAssignRhs)> = lhs
        .iter()
        .zip(rhs.iter())
        .filter(|(l, _)| !is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l))
        .collect();
    // A constructor on the right side can change the heap that a receiver reads: see
    // `emit_method_call_outs`.
    let mut targets = Vec::with_capacity(pairs.len());
    if let ([TypedAssignLhs::Field { receiver, .. }], [(l, _)]) = (lhs, pairs.as_slice())
        && !is_stable_expr(receiver)
    {
        targets.push(prepare_rust_lhs_target(g, l)?);
    }
    let mut vals = Vec::with_capacity(pairs.len());
    for (idx, (l, r)) in pairs.iter().enumerate() {
        let tmp = g.ctx.fresh_tmp(&format!("_rhs_{idx}"));
        let rs = crate::rust_poly::rust_assign_rhs_coerced(g, l, r)?;
        g.ctx.line(&format!("let {tmp} = {rs};"));
        vals.push(tmp);
    }
    if targets.is_empty() {
        for (l, _) in &pairs {
            targets.push(prepare_rust_lhs_target(g, l)?);
        }
    }
    for (target, val) in targets.into_iter().zip(vals.iter()) {
        write_rust_lhs_target(g, target, val);
    }
    Ok(())
}

enum PreparedRustLhs {
    Local(String),
    Field {
        recv: String,
        field: String,
    },
    Index {
        arr: String,
        idx: String,
        is_md: bool,
    },
}

fn prepare_rust_lhs_target(
    g: &mut RustGen<'_>,
    lhs: &TypedAssignLhs,
) -> Result<PreparedRustLhs, String> {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            if let Some(hfield) = g.hoisted_locals.get(id).cloned() {
                Ok(PreparedRustLhs::Field {
                    recv: "_dafny_this".to_owned(),
                    field: hfield,
                })
            } else {
                Ok(PreparedRustLhs::Local(g.ctx.lookup_local(*id, name)))
            }
        }
        TypedAssignLhs::Field {
            receiver, field, ..
        } => {
            let fname = sanitize_ident(field, RUST_RESERVED);
            let recv =
                if matches!(receiver.kind, TypedExprKind::This) && g.impl_kind == ImplKind::Class {
                    "_dafny_this".to_owned()
                } else {
                    let rs = rust_expr(g, receiver)?;
                    let r_tmp = g.ctx.fresh_tmp("_lhs_r");
                    g.ctx.line(&format!("let {r_tmp} = {rs};"));
                    r_tmp
                };
            Ok(PreparedRustLhs::Field { recv, field: fname })
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            let is_md = indices.len() >= 2
                || matches!(
                    g.ctx.cp.unwrap_ty(&receiver.ty),
                    Ty::Array { dims, .. } if *dims >= 2
                );
            if let Ty::Array { dims, .. } = g.ctx.cp.unwrap_ty(&receiver.ty) {
                let at = index_bracket(g.ctx.cp, receiver, g.ctx.at.get());
                g.ctx.check_array_assignment(*dims, at);
            }
            let rs = rust_expr(g, receiver)?;
            let arr_tmp = g.ctx.fresh_tmp("_arr");
            g.ctx.line(&format!("let {arr_tmp} = {rs};"));
            let idx_tmp = g.ctx.fresh_tmp("_idx");
            if is_md {
                let mut idxs_s = Vec::with_capacity(indices.len());
                for ix in indices {
                    idxs_s.push(rust_expr(g, ix)?);
                }
                g.ctx.line(&format!(
                    "let {idx_tmp} = {arr_tmp}.borrow().index(&[{}]);",
                    idxs_s.join(", ")
                ));
            } else {
                let idx_s = match indices.first() {
                    None => "0_usize".to_owned(),
                    Some(i) => format!(
                        "usize::try_from({}).expect(\"array index\")",
                        rust_expr(g, i)?
                    ),
                };
                g.ctx.line(&format!("let {idx_tmp} = {idx_s};"));
            }
            Ok(PreparedRustLhs::Index {
                arr: arr_tmp,
                idx: idx_tmp,
                is_md,
            })
        }
    }
}

fn write_rust_lhs_target(g: &mut RustGen<'_>, target: PreparedRustLhs, val: &str) {
    match target {
        PreparedRustLhs::Local(lname) => {
            g.ctx.line(&format!("{lname} = {val};"));
        }
        PreparedRustLhs::Field { recv, field } => {
            let tmp = g.ctx.fresh_tmp("_lhs_v");
            g.ctx.line(&format!("let {tmp} = {val};"));
            g.ctx.line(&format!("{recv}.borrow_mut().{field} = {tmp};"));
        }
        PreparedRustLhs::Index { arr, idx, is_md } => {
            let tmp = g.ctx.fresh_tmp("_lhs_v");
            g.ctx.line(&format!("let {tmp} = {val};"));
            if is_md {
                g.ctx
                    .line(&format!("{arr}.borrow_mut().data[{idx}] = {tmp};"));
            } else {
                g.ctx.line(&format!("{arr}.borrow_mut()[{idx}] = {tmp};"));
            }
        }
    }
}

fn emit_method_call_outs(
    g: &mut RustGen<'_>,
    m_hir: Option<&MethodHir>,
    call_expr: &str,
    outs: &[TypedAssignLhs],
    tp_map: &HashMap<u32, Ty>,
) -> Result<(), String> {
    let total_ret_slots = m_hir.map_or(outs.len(), |m| {
        m.returns.iter().filter(|r| !r.is_ghost).count()
    });
    let mut assigns = Vec::new();
    let mut slot = 0_usize;
    for (idx, l) in outs.iter().enumerate() {
        if m_hir.is_some_and(|m| m.returns.get(idx).is_some_and(|r| r.is_ghost)) {
            continue;
        }
        if !is_ghost_lhs(g.ctx.cp, &g.ghost_locals, l) {
            // The call can change the heap that a receiver reads. Dafny's Rust backend saves the
            // object of a field before the call, but it reads an array and its indices after the
            // call, unlike the other backends.
            let target = match l {
                TypedAssignLhs::Field { receiver, .. } if !is_stable_expr(receiver) => {
                    Some(prepare_rust_lhs_target(g, l)?)
                }
                _ => None,
            };
            assigns.push((slot, l, target));
        }
        slot += 1;
    }
    let exec_m_rets: Vec<&VarDeclHir> =
        m_hir.map_or_default(|m| m.returns.iter().filter(|r| !r.is_ghost).collect());
    if total_ret_slots == 0 || assigns.is_empty() {
        g.ctx.line(&format!("{call_expr};"));
    } else {
        let tmp = g.ctx.fresh_tmp("_call");
        g.ctx.line(&format!("let {tmp} = {call_expr};"));
        for (s_idx, l, target) in assigns {
            let elem = if total_ret_slots == 1 {
                tmp.clone()
            } else {
                format!("{tmp}.{s_idx}")
            };
            let val_s = if let Some(rt) = exec_m_rets.get(s_idx) {
                let from_t = crate::dast::subst_ty_params(&rt.ty, tp_map);
                crate::rust_poly::rust_coerce(g, &elem, &from_t, l.ty())?
            } else {
                elem
            };
            let target = match target {
                Some(target) => target,
                None => prepare_rust_lhs_target(g, l)?,
            };
            write_rust_lhs_target(g, target, &val_s);
        }
    }
    Ok(())
}

fn emit_method_call(
    g: &mut RustGen<'_>,
    method: DefId,
    type_args: &[Ty],
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
    in_tail: bool,
) -> Result<(), String> {
    let mname = g.ctx.method_name(method);
    let m_hir = g.ctx.cp.methods.get(&method).copied();
    if m_hir.is_some_and(|m| m.is_ghost) {
        return Ok(());
    }
    let resolved_targs = infer_method_call_type_args(g.ctx.cp, m_hir, type_args, args, outs);
    let exec_m_params: Vec<&VarDeclHir> =
        m_hir.map_or_default(|m| m.params.iter().filter(|p| !p.is_ghost).collect());
    let exec_m_args = exec_call_args(m_hir.map(|m| m.params.as_slice()), args);
    let exec_m_rets: Vec<&VarDeclHir> =
        m_hir.map_or_default(|m| m.returns.iter().filter(|r| !r.is_ghost).collect());
    let mut m_pat_pairs: Vec<(&Ty, &Ty)> = exec_m_rets
        .iter()
        .zip(outs.iter())
        .map(|(r, o)| (&r.ty, o.ty()))
        .collect();
    m_pat_pairs.extend(
        exec_m_params
            .iter()
            .zip(exec_m_args.iter())
            .map(|(p, a)| (&p.ty, &a.ty)),
    );
    let tp_map = crate::rust_poly::build_tp_subst_map(
        g.ctx.cp,
        m_hir.and_then(|m| m.enclosing_datatype),
        receiver,
        m_hir.map_or(&[][..], |m| m.type_params.as_slice()),
        &resolved_targs,
        &m_pat_pairs,
    );
    let mut val_args = Vec::with_capacity(exec_m_args.len());
    for (idx, a) in exec_m_args.into_iter().enumerate() {
        let mut a_s = rust_expr(g, a)?;
        if let Some(mp) = exec_m_params.get(idx) {
            a_s = crate::rust_poly::coerce_subst(g, &a_s, &a.ty, &mp.ty, &tp_map)?;
        }
        val_args.push(a_s);
    }
    if in_tail
        && let Some(tt) = g.tail_target.clone()
        && tail_call_rewrite_args(
            g.ctx.cp,
            &g.ghost_locals,
            tt.id,
            &tt.ret_ids,
            outs,
            method,
            &[],
        )
    {
        emit_rust_tail_continue(g, &tt, receiver, &val_args)?;
        return Ok(());
    }
    let mut compiled_args = rust_tp_default_args(
        g,
        m_hir.map_or(&[][..], |m| m.type_params.as_slice()),
        &resolved_targs,
    )?;
    compiled_args.extend(val_args);
    let targs = turbofish_suffix(g, m_hir.map_or(0, |m| m.type_params.len()), &resolved_targs);
    let call_target = MethodCallTarget {
        mname: &mname,
        targs: &targs,
        is_static: m_hir.is_none_or(|m| m.is_static),
        owner_id: m_hir.and_then(|m| m.enclosing_datatype),
        receiver,
        pat_pairs: &m_pat_pairs,
    };
    let call_expr = format_method_call_expr(g, &call_target, compiled_args)?;
    emit_method_call_outs(g, m_hir, &call_expr, outs, &tp_map)
}

pub(crate) fn rust_ty(cp: &CompiledProgram<'_>, ctx: &CodegenCtx<'_>, ty: &Ty) -> String {
    ctx.check_rust_type(cp.unwrap_ty(ty));
    match cp.unwrap_ty(ty) {
        Ty::Bool => "bool".to_owned(),
        Ty::Real => "DafnyReal".to_owned(),
        Ty::Fp32 => "f32".to_owned(),
        Ty::Fp64 => "f64".to_owned(),
        Ty::Char => "char".to_owned(),
        Ty::Seq(inner) => format!("Vec<{}>", rust_ty(cp, ctx, inner)),
        Ty::Set(inner) | Ty::ISet(inner) => format!("BTreeSet<{}>", rust_ty(cp, ctx, inner)),
        Ty::MultiSet(inner) => format!("DafnyMultiSet<{}>", rust_ty(cp, ctx, inner)),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            format!("BTreeMap<{}, {}>", rust_ty(cp, ctx, k), rust_ty(cp, ctx, v))
        }
        Ty::Tuple(elems) => {
            let ps: Vec<String> = elems
                .iter()
                .filter(|e| !matches!(e, Ty::Ghost(_)))
                .map(|e| rust_ty(cp, ctx, e))
                .collect();
            match ps.len() {
                0 => "()".to_owned(),
                1 => format!("({},)", ps[0]),
                _ => format!("({})", ps.join(", ")),
            }
        }
        Ty::Datatype { id, args, .. } | Ty::Trait { id, args, .. } => {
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
        Ty::Array { dims, elem, .. } => {
            let ety = rust_ty(cp, ctx, elem);
            if *dims <= 1 {
                format!("DafnyRef<Vec<{ety}>>")
            } else {
                format!("DafnyRef<DafnyMdArray<{ety}>>")
            }
        }
        Ty::Object { .. } => "DafnyObject".to_owned(),
        Ty::Arrow { params, ret, .. } => {
            let ps: Vec<String> = params
                .iter()
                .filter(|p| !matches!(p, Ty::Ghost(_)))
                .map(|p| rust_ty(cp, ctx, p))
                .collect();
            format!(
                "DafnyFn<dyn Fn({}) -> {}>",
                ps.join(", "),
                rust_ty(cp, ctx, ret)
            )
        }
        Ty::TypeParam { id, name } => ctx.tp_subst.get(id).map_or_else(
            || sanitize_ident(name, RUST_RESERVED),
            |sub| rust_ty(cp, ctx, sub),
        ),
        Ty::Proxy(id) => ctx
            .proxy_type_params
            .get(id)
            .cloned()
            .unwrap_or_else(|| "DafnyInt".to_owned()),
        _ => "DafnyInt".to_owned(),
    }
}

pub(crate) fn rust_default(g: &mut RustGen<'_>, ty: &Ty) -> Result<String, String> {
    let cp = g.ctx.cp;
    let ty_sub;
    let eff_ty: &Ty = if g.ctx.tp_subst.is_empty() {
        ty
    } else {
        ty_sub = crate::dast::subst_ty_params(ty, &g.ctx.tp_subst);
        &ty_sub
    };
    match eff_ty {
        Ty::Subset { id, .. } => {
            if let Some(sub) = cp.subsets.get(id).copied()
                && let TypedWitness::Expr(w) = &sub.witness
            {
                return rust_expr(g, w);
            }
        }
        Ty::Newtype { id, .. } => {
            if let Some(nt) = cp.newtypes.get(id).copied()
                && let TypedWitness::Expr(w) = &nt.witness
            {
                return rust_expr(g, w);
            }
        }
        Ty::Ghost(inner) => return rust_default(g, inner),
        _ => {}
    }
    match cp.unwrap_ty(eff_ty) {
        Ty::Bool => Ok("false".to_owned()),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal => Ok("DafnyInt::S(0)".to_owned()),
        Ty::Real => Ok("DafnyReal::default()".to_owned()),
        Ty::Fp32 => Ok("0.0_f32".to_owned()),
        Ty::Fp64 => Ok("0.0_f64".to_owned()),
        Ty::Char => Ok("'D'".to_owned()),
        Ty::TypeParam { id, .. } => Ok(g
            .type_param_defaults
            .get(id)
            .cloned()
            .unwrap_or_else(|| "dafny_default_val()".to_owned())),
        Ty::Datatype { id, args, .. } => {
            Ok(rust_default_datatype(g, *id, args)?
                .unwrap_or_else(|| "Default::default()".to_owned()))
        }
        Ty::Seq(inner) => Ok(format!("Vec::<{}>::new()", rust_ty(cp, &g.ctx, inner))),
        Ty::Set(inner) | Ty::ISet(inner) => {
            Ok(format!("BTreeSet::<{}>::new()", rust_ty(cp, &g.ctx, inner)))
        }
        Ty::MultiSet(inner) => Ok(format!(
            "DafnyMultiSet::<{}>::new()",
            rust_ty(cp, &g.ctx, inner)
        )),
        Ty::Map(k, v) | Ty::IMap(k, v) => Ok(format!(
            "BTreeMap::<{}, {}>::new()",
            rust_ty(cp, &g.ctx, k),
            rust_ty(cp, &g.ctx, v)
        )),
        Ty::Class { .. } => Ok("DafnyRef::null()".to_owned()),
        Ty::Array {
            dims,
            elem,
            nullable,
        } => Ok(rust_default_array(cp, &g.ctx, *dims, elem, *nullable)),
        Ty::Tuple(elems) => {
            let mut ds = Vec::new();
            for e in elems {
                if !matches!(e, Ty::Ghost(_)) {
                    ds.push(rust_default(g, e)?);
                }
            }
            match ds.len() {
                0 => Ok("()".to_owned()),
                1 => Ok(format!("({},)", ds[0])),
                _ => Ok(format!("({})", ds.join(", "))),
            }
        }
        Ty::Arrow { kind, params, ret } => {
            if !matches!(kind, ArrowKind::Pure) {
                return Ok("DafnyFn::null()".to_owned());
            }
            let compiled: Vec<&Ty> = params
                .iter()
                .filter(|p| !matches!(p, Ty::Ghost(_)))
                .collect();
            let ptys: Vec<String> = compiled.iter().map(|p| rust_ty(cp, &g.ctx, p)).collect();
            let pbinds: Vec<String> = compiled
                .iter()
                .map(|p| format!("_: {}", rust_ty(cp, &g.ctx, p)))
                .collect();
            let rty = rust_ty(cp, &g.ctx, ret);
            let def_ret = rust_default(g, ret)?;
            Ok(format!(
                "DafnyFn::<dyn Fn({}) -> {rty}>::new(Rc::new(move |{}| {def_ret}))",
                ptys.join(", "),
                pbinds.join(", ")
            ))
        }
        _ => Ok("Default::default()".to_owned()),
    }
}

fn rust_default_datatype(
    g: &mut RustGen<'_>,
    id: DefId,
    args: &[Ty],
) -> Result<Option<String>, String> {
    let cp = g.ctx.cp;
    let Some(dt) = cp.datatypes.get(&id).copied() else {
        return Ok(None);
    };
    if dt.is_codatatype || args.is_empty() || dt.type_params.is_empty() {
        return Ok(None);
    }
    let Some(ctor) = rust_default_ctor(cp, dt, &mut HashSet::new()) else {
        return Ok(None);
    };
    let dt_name = g.ctx.ty_name(id);
    let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
    let dt_map: HashMap<u32, Ty> = dt
        .type_params
        .iter()
        .zip(args.iter())
        .map(|(tp, a)| (tp.id, a.clone()))
        .collect();
    let non_ghost: Vec<_> = ctor.params.iter().filter(|p| !p.is_ghost).collect();
    if non_ghost.is_empty() {
        return Ok(Some(format!("{dt_name}::{cname}")));
    }
    let mut fields = Vec::with_capacity(non_ghost.len());
    for p in non_ghost {
        let fname = sanitize_ident(&p.name, RUST_RESERVED);
        let fty = crate::dast::subst_ty_params(&p.ty, &dt_map);
        let def = rust_default(g, &fty)?;
        let val = if is_boxed_field(cp, dt.id, &p.ty) {
            format!("Rc::new({def})")
        } else {
            def
        };
        fields.push(format!("{fname}: {val}"));
    }
    Ok(Some(format!(
        "{dt_name}::{cname} {{ {} }}",
        fields.join(", ")
    )))
}

fn rust_default_array(
    cp: &CompiledProgram<'_>,
    ctx: &CodegenCtx<'_>,
    dims: usize,
    elem: &Ty,
    nullable: bool,
) -> String {
    if nullable {
        return "DafnyRef::null()".to_owned();
    }
    let ety = rust_ty(cp, ctx, elem);
    if dims <= 1 {
        format!("DafnyRef::new(Vec::<{ety}>::new())")
    } else {
        format!(
            "DafnyRef::new(DafnyMdArray::<{ety}> {{ dims: vec![DafnyInt::S(0); {dims}], data: Vec::new() }})"
        )
    }
}

fn rust_pattern(g: &mut RustGen<'_>, pat: &TypedPattern) -> Result<String, String> {
    match pat {
        TypedPattern::Wildcard(_, _) => Ok("_".to_owned()),
        TypedPattern::Var(v) => Ok(g.ctx.local_name(v)),
        TypedPattern::Lit(_) => Err("a literal pattern needs a guard in Rust codegen".to_owned()),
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
            let match_dt = if dt.is_codatatype {
                format!("{dt_name}Repr")
            } else {
                dt_name
            };
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            if ctor.params.iter().all(|p| p.is_ghost) {
                Ok(format!("{match_dt}::{cname}"))
            } else if args.is_empty() {
                Ok(format!("{match_dt}::{cname} {{ .. }}"))
            } else {
                let zipped = exec_pattern_ctor_args(ctor, args);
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
                Ok(format!("{match_dt}::{cname} {{ {} }}", binds.join(", ")))
            }
        }
        TypedPattern::Tuple { elems, ty, .. } => {
            let ps: Vec<String> = if let Some(ids) = compiled_tuple_indices(g.ctx.cp, ty) {
                ids.into_iter()
                    .filter_map(|i| elems.get(i))
                    .map(|e| rust_pattern(g, e))
                    .collect::<Result<_, _>>()?
            } else {
                elems
                    .iter()
                    .map(|e| rust_pattern(g, e))
                    .collect::<Result<_, _>>()?
            };
            match ps.len() {
                0 => Ok("()".to_owned()),
                1 => Ok(format!("({},)", ps[0])),
                _ => Ok(format!("({})", ps.join(", "))),
            }
        }
        TypedPattern::Or { left, right, .. } => Ok(format!(
            "{} | {}",
            rust_pattern(g, left)?,
            rust_pattern(g, right)?
        )),
    }
}

fn rust_tuple_expr(g: &mut RustGen<'_>, elems: &[TypedExpr], ty: &Ty) -> Result<String, String> {
    let es: Vec<String> = if let Some(ids) = compiled_tuple_indices(g.ctx.cp, ty) {
        ids.into_iter()
            .filter_map(|i| elems.get(i))
            .map(|e| rust_expr(g, e))
            .collect::<Result<_, _>>()?
    } else {
        elems
            .iter()
            .map(|e| rust_expr(g, e))
            .collect::<Result<_, _>>()?
    };
    match es.len() {
        0 => Ok("()".to_owned()),
        1 => Ok(format!("({},)", es[0])),
        _ => Ok(format!("({})", es.join(", "))),
    }
}

fn rust_borrow_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Local(id, name) if !g.hoisted_locals.contains_key(id) => {
            Ok(g.ctx.lookup_local(*id, name))
        }
        _ => rust_expr(g, expr),
    }
}

#[allow(clippy::too_many_lines)]
pub(crate) fn rust_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Assigned(_) => Ok("true".to_owned()),
        TypedExprKind::BoolLit(b) => Ok(b.to_string()),
        TypedExprKind::IntLit(s) => Ok(rust_int_lit(s)),
        TypedExprKind::RealLit(s) => match g.ctx.cp.unwrap_ty(&expr.ty) {
            Ty::Fp32 => Ok(format!(
                "f32::from_bits(0x{:08x}_u32)",
                crate::common::fp_lit_bits32(s, false)
            )),
            Ty::Fp64 => Ok(format!(
                "f64::from_bits(0x{:016x}_u64)",
                crate::common::fp_lit_bits64(s, false)
            )),
            _ => Ok(format!("DafnyReal::from_str(\"{}\")", decimal_digits(s))),
        },
        TypedExprKind::ApproxLit { text, is_neg } => match g.ctx.cp.unwrap_ty(&expr.ty) {
            Ty::Fp32 => Ok(format!(
                "f32::from_bits(0x{:08x}_u32)",
                crate::common::fp_lit_bits32(text, *is_neg)
            )),
            _ => Ok(format!(
                "f64::from_bits(0x{:016x}_u64)",
                crate::common::fp_lit_bits64(text, *is_neg)
            )),
        },
        TypedExprKind::FpConst(kind, c) => Ok(match kind {
            bayleaf_resolve::FpKind::Fp32 => format!(
                "f32::from_bits(0x{:08x}_u32)",
                crate::common::fp_const_bits32(*c)
            ),
            bayleaf_resolve::FpKind::Fp64 => format!(
                "f64::from_bits(0x{:016x}_u64)",
                crate::common::fp_const_bits64(*c)
            ),
        }),
        TypedExprKind::FpBuiltin(_, op, args) => {
            use bayleaf_resolve::FpOp;
            let es: Vec<String> = args
                .iter()
                .map(|a| rust_expr(g, a))
                .collect::<Result<_, _>>()?;
            let a0 = es.first().map_or("0.0", String::as_str);
            let a1 = es.get(1).map_or("0.0", String::as_str);
            Ok(match op {
                FpOp::IsNaN => format!("({a0}).is_nan()"),
                FpOp::IsFinite => format!("({a0}).is_finite()"),
                FpOp::IsInfinite => format!("({a0}).is_infinite()"),
                FpOp::IsNormal => format!("({a0}).is_normal()"),
                FpOp::IsSubnormal => format!("({a0}).is_subnormal()"),
                FpOp::IsZero => format!("(({a0}) == 0.0)"),
                FpOp::IsNegative => format!("(!({a0}).is_nan() && ({a0}).is_sign_negative())"),
                FpOp::IsPositive => format!("(!({a0}).is_nan() && ({a0}).is_sign_positive())"),
                FpOp::Equal => format!("(({a0}) == ({a1}))"),
                FpOp::Less => format!("(({a0}) < ({a1}))"),
                FpOp::LessOrEqual => format!("(({a0}) <= ({a1}))"),
                FpOp::Greater => format!("(({a0}) > ({a1}))"),
                FpOp::GreaterOrEqual => format!("(({a0}) >= ({a1}))"),
                FpOp::Add => format!("(({a0}) + ({a1}))"),
                FpOp::Sub => format!("(({a0}) - ({a1}))"),
                FpOp::Mul => format!("(({a0}) * ({a1}))"),
                FpOp::Div => format!("(({a0}) / ({a1}))"),
                FpOp::Min => format!("({a0}).min({a1})"),
                FpOp::Max => format!("({a0}).max({a1})"),
                FpOp::Neg => format!("(-({a0}))"),
                FpOp::Abs => format!("({a0}).abs()"),
                FpOp::Sqrt => format!("({a0}).sqrt()"),
                FpOp::Floor => format!("({a0}).floor()"),
                FpOp::Ceiling => format!("({a0}).ceil()"),
                FpOp::Round => format!("({a0}).round_ties_even()"),
                FpOp::Truncate => format!("({a0}).trunc()"),
                FpOp::ToInt => format!("DafnyInt::from_f64_trunc(({a0}) as f64)"),
            })
        }
        TypedExprKind::CharLit(s, _) => Ok(format!("'{}'", escape_char_lit(s, true))),
        TypedExprKind::StringLit(s, _) => Ok(format!(
            "\"{}\".chars().collect::<Vec<char>>()",
            escape_string_lit(s, true)
        )),
        TypedExprKind::Local(id, name) => {
            if let Some(hfield) = g.hoisted_locals.get(id) {
                Ok(format!("_dafny_this.borrow().{hfield}.clone()"))
            } else {
                Ok(format!("{}.clone()", g.ctx.lookup_local(*id, name)))
            }
        }
        TypedExprKind::ConstRef(id, _, receiver, _) => {
            rust_const_ref_expr(g, *id, receiver.as_deref(), &expr.ty)
        }
        TypedExprKind::This => g
            .this_override
            .clone()
            .ok_or_else(|| "`this` outside class, datatype, or newtype method".to_owned()),
        TypedExprKind::Null => match g.ctx.cp.unwrap_ty(&expr.ty) {
            Ty::Object { .. } | Ty::Proxy(_) | Ty::Error => Ok("DafnyObject::null()".to_owned()),
            Ty::Trait { .. } => rust_default(g, &expr.ty),
            Ty::Arrow { .. } => Ok("DafnyFn::null()".to_owned()),
            _ => Ok("DafnyRef::null()".to_owned()),
        },
        TypedExprKind::Tuple(elems) => rust_tuple_expr(g, elems, &expr.ty),
        TypedExprKind::TupleIndex { receiver, index } => {
            let mapped = compiled_tuple_indices(g.ctx.cp, &receiver.ty)
                .and_then(|ids| ids.iter().position(|&i| i == *index))
                .unwrap_or(*index);
            Ok(format!("({}).{mapped}.clone()", rust_expr(g, receiver)?))
        }
        TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::MultiSetFrom(_)
        | TypedExprKind::MapDisplay { .. } => rust_collection_expr(g, expr),
        TypedExprKind::Cardinality(inner) => {
            let ins = rust_borrow_expr(g, inner)?;
            match g.ctx.cp.unwrap_ty(&inner.ty) {
                Ty::MultiSet(_) => Ok(format!("{ins}.len()")),
                _ => Ok(format!("DafnyInt::len_of({ins}.len())")),
            }
        }
        TypedExprKind::Unary { op, expr: inner } => rust_unary_expr(g, *op, inner, &expr.ty),
        TypedExprKind::Binary {
            op: BinOp::BvRotateLeft | BinOp::BvRotateRight,
            left,
            ..
        } => {
            let name = "Bitvector RotateLeft/RotateRight functions";
            // Dafny refuses the outer rotation of `b.RotateLeft(1).RotateRight(2)` first.
            let at = origin_of(g.ctx.cp, left);
            let mut first = &**left;
            while let TypedExprKind::Binary { left, .. } = &first.kind {
                first = left;
            }
            let message = feature_error(g.ctx.cp, crate::Target::Rs, Some(at), name);
            g.ctx.refuse(Pass::First, first.span, message);
            Ok(String::new())
        }
        TypedExprKind::Binary { op, left, right } => {
            rust_binary_expr(g, *op, left, right, &expr.ty)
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
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::SetComprehension { .. } => rust_control_expr(g, expr),
        _ => rust_unsupported_expr(g, &expr.kind),
    }
}

fn rust_const_ref_expr(
    g: &mut RustGen<'_>,
    id: DefId,
    receiver: Option<&TypedExpr>,
    expr_ty: &Ty,
) -> Result<String, String> {
    if let Some(c) = is_instance_ref_const(g.ctx.cp, id) {
        let fname = sanitize_ident(&c.name, RUST_RESERVED);
        let is_dt = c
            .enclosing_type
            .is_some_and(|eid| g.ctx.cp.datatypes.contains_key(&eid));
        if is_dt {
            match receiver {
                None => Ok(format!("{}.{fname}()", g.self_name())),
                Some(rec) => Ok(format!("({}).{fname}()", rust_expr(g, rec)?)),
            }
        } else if let Some(rec) = receiver {
            let is_this_cls = matches!(rec.kind, TypedExprKind::This)
                && g.impl_kind == ImplKind::Class
                && !g.this_is_trait();
            if !is_this_cls
                && matches!(
                    g.ctx.cp.unwrap_ty(&rec.ty),
                    Ty::Trait { .. } | Ty::Datatype { .. }
                )
            {
                let raw = format!("({})._get_{fname}()", rust_expr(g, rec)?);
                let tp_map = crate::rust_poly::build_tp_subst_map(
                    g.ctx.cp,
                    c.enclosing_type,
                    Some(rec),
                    &[],
                    &[],
                    &[(&c.ty, expr_ty)],
                );
                let from_t = crate::dast::subst_ty_params(&c.ty, &tp_map);
                crate::rust_poly::rust_coerce(g, &raw, &from_t, expr_ty)
            } else if c.init.is_some() {
                if is_this_cls {
                    let this_ref = g.this_override.as_deref().unwrap_or("_dafny_this.clone()");
                    Ok(format!("Self::_get_{fname}({this_ref})"))
                } else if let Ty::Class { id: cls_id, .. } = g.ctx.cp.unwrap_ty(&rec.ty) {
                    let cname = g.ctx.ty_name(*cls_id);
                    Ok(format!("{cname}::_get_{fname}({})", rust_expr(g, rec)?))
                } else {
                    Ok(format!("({}).borrow().{fname}.clone()", rust_expr(g, rec)?))
                }
            } else if is_this_cls {
                let this_ref = g.this_override.as_deref().unwrap_or("_dafny_this.clone()");
                Ok(format!("({this_ref}).borrow().{fname}.clone()"))
            } else {
                Ok(format!("({}).borrow().{fname}.clone()", rust_expr(g, rec)?))
            }
        } else if g.this_is_trait() {
            Ok(format!("_trait_this._get_{fname}()"))
        } else if g.impl_kind == ImplKind::Class {
            let this_ref = g.this_override.as_deref().unwrap_or("_dafny_this.clone()");
            if c.init.is_some() {
                Ok(format!("Self::_get_{fname}({this_ref})"))
            } else {
                Ok(format!("({this_ref}).borrow().{fname}.clone()"))
            }
        } else if g.impl_kind == ImplKind::Datatype
            && c.enclosing_type
                .is_some_and(|eid| g.ctx.cp.traits.contains_key(&eid))
        {
            Ok(format!("{}._get_{fname}()", g.self_name()))
        } else {
            Err("instance constant reference outside class".to_owned())
        }
    } else if let Some(c) = g.ctx.cp.consts.get(&id).copied()
        && c.is_static
        && let Some(eid) = c.enclosing_type
        && enclosing_takes_tp_args(g.ctx.cp, eid, true)
    {
        let otps = owner_type_params(g.ctx.cp, eid);
        let enc_args: Vec<Ty> =
            infer_enclosing_type_args(g.ctx.cp, eid, receiver, &[(&c.ty, expr_ty)])
                .into_iter()
                .map(|t| match t {
                    Ty::Proxy(_) | Ty::Error => Ty::Int,
                    Ty::TypeParam { ref name, .. }
                        if !g
                            .in_scope_type_params
                            .contains(&sanitize_ident(name, RUST_RESERVED)) =>
                    {
                        Ty::Int
                    }
                    other => other,
                })
                .collect();
        let cargs = rust_tp_default_args(g, otps, &enc_args)?;
        let targs = turbofish_suffix_force(g, otps.len(), &enc_args);
        Ok(format!(
            "{}{targs}({})",
            g.ctx.const_name(id),
            cargs.join(", ")
        ))
    } else {
        Ok(format!("{}()", g.ctx.const_name(id)))
    }
}

fn rust_unary_expr(
    g: &mut RustGen<'_>,
    op: UnOp,
    inner: &TypedExpr,
    expr_ty: &Ty,
) -> Result<String, String> {
    let inner_ty = g.ctx.cp.unwrap_ty(&inner.ty);
    let s = rust_expr(g, inner)?;
    match op {
        UnOp::Neg if matches!(inner_ty, Ty::BitVec(_)) => {
            Ok(rust_mask_bv(&format!("-({s})"), expr_ty, g.ctx.cp))
        }
        UnOp::Neg => Ok(format!("-({s})")),
        UnOp::Not | UnOp::BitNot => match inner_ty {
            Ty::BitVec(w) => Ok(format!("({s}).bv_not({w})")),
            _ => Ok(format!("!({s})")),
        },
    }
}

fn rust_unsupported_expr(g: &mut RustGen<'_>, kind: &TypedExprKind) -> Result<String, String> {
    match kind {
        TypedExprKind::IsType {
            expr: inner,
            target,
        } => {
            g.ctx.check_type_test(inner, target);
            let ins = rust_expr(g, inner)?;
            crate::rust_poly::rust_is_type_expr(g, &ins, &inner.ty, target)
        }
        other => Err(format!(
            "ghost or invalid expression encountered in executable Rust codegen: {other:?}"
        )),
    }
}

fn rust_if_expr(
    g: &mut RustGen<'_>,
    cond: &TypedExpr,
    then_branch: &TypedExpr,
    else_branch: &TypedExpr,
    out_ty: &Ty,
) -> Result<String, String> {
    let cs = rust_expr(g, cond)?;
    let ts = rust_expr(g, then_branch)?;
    let ts = crate::rust_poly::rust_coerce(g, &ts, &then_branch.ty, out_ty)?;
    let es = rust_expr(g, else_branch)?;
    let es = crate::rust_poly::rust_coerce(g, &es, &else_branch.ty, out_ty)?;
    Ok(format!("if {cs} {{ {ts} }} else {{ {es} }}"))
}

fn rust_lambda_expr(
    g: &mut RustGen<'_>,
    params: &[VarDeclHir],
    body: &TypedExpr,
    ty: &Ty,
) -> Result<String, String> {
    let non_ghost: Vec<&VarDeclHir> = params.iter().filter(|p| !p.is_ghost).collect();
    let ptys: Vec<String> = non_ghost
        .iter()
        .map(|p| rust_ty(g.ctx.cp, &g.ctx, &p.ty))
        .collect();
    let ps: Vec<String> = non_ghost
        .iter()
        .map(|p| {
            format!(
                "{}: {}",
                g.ctx.local_name(p),
                rust_ty(g.ctx.cp, &g.ctx, &p.ty)
            )
        })
        .collect();
    let rty = match g.ctx.cp.unwrap_ty(ty) {
        Ty::Arrow { ret, .. } => rust_ty(g.ctx.cp, &g.ctx, ret),
        _ => rust_ty(g.ctx.cp, &g.ctx, &body.ty),
    };
    let mut bound_ids: HashSet<LocalId> = params.iter().map(|p| p.id).collect();
    bound_ids.extend(g.ghost_locals.iter().copied());
    let mut clones = Vec::new();
    let captured = if expr_uses_this(body) {
        g.capture_this()
    } else {
        None
    };
    clones.extend(captured.iter().map(|(stmt, _)| stmt.clone()));
    for (fid, fname) in collect_free_locals(body, &bound_ids) {
        let lname = g.ctx.lookup_local(fid, &fname);
        clones.push(format!("let {lname} = {lname}.clone();"));
    }
    let b = rust_expr(g, body);
    if let Some((_, prev)) = captured {
        g.this_override = prev;
    }
    let b = b?;
    let fn_expr = format!(
        "DafnyFn::<dyn Fn({}) -> {rty}>::new(Rc::new(move |{}| {b}))",
        ptys.join(", "),
        ps.join(", ")
    );
    if clones.is_empty() {
        Ok(fn_expr)
    } else {
        Ok(format!("{{ {} {fn_expr} }}", clones.join(" ")))
    }
}

fn rust_control_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => rust_if_expr(g, cond, then_branch, else_branch, &expr.ty),
        TypedExprKind::Let {
            is_such_that,
            vars,
            rhs,
            body,
            ..
        } => rust_let_expr(g, *is_such_that, vars, rhs, body),
        TypedExprKind::Match { scrutinee, cases } => rust_match_expr(g, scrutinee, cases, &expr.ty),
        TypedExprKind::Lambda { params, body, .. } => rust_lambda_expr(g, params, body, &expr.ty),
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            if is_ghost_stmt_in(g.ctx.cp, stmt) {
                let s = rust_expr(g, inner)?;
                return crate::rust_poly::rust_coerce(g, &s, &inner.ty, &expr.ty);
            }
            let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("    ", 256));
            let res = (|| -> Result<String, String> {
                emit_method_stmt(g, stmt, &[])?;
                let inner_raw = rust_expr(g, inner)?;
                crate::rust_poly::rust_coerce(g, &inner_raw, &inner.ty, &expr.ty)
            })();
            let body_writer = std::mem::replace(&mut g.ctx.writer, saved);
            let inner_s = res?;
            let stmt_s = body_writer.finish();
            Ok(format!("{{ {stmt_s} {inner_s} }}"))
        }
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            ..
        } => rust_quantifier(g, expr.span, (*kind, binders), range.as_deref(), body),
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            ..
        } => rust_comprehension(
            g,
            expr.span,
            *kind,
            binders,
            range.as_deref(),
            term.as_deref(),
            map_val.as_deref(),
        ),
        _ => Err("internal error in rust_control_expr".to_owned()),
    }
}

fn rust_set_display(
    g: &mut RustGen<'_>,
    is_iset: bool,
    elems: &[TypedExpr],
    ty: &Ty,
) -> Result<String, String> {
    if is_iset {
        return Err("infinite set (`iset`) is not supported in Rust codegen".to_owned());
    }
    if elems.is_empty() {
        let unresolved = matches!(
            g.ctx.cp.unwrap_ty(ty),
            Ty::Set(inner) | Ty::ISet(inner)
                if matches!(g.ctx.cp.unwrap_ty(inner), Ty::Proxy(_) | Ty::Error)
        );
        if unresolved {
            return Ok("BTreeSet::new()".to_owned());
        }
        let elem_ty = match g.ctx.cp.unwrap_ty(ty) {
            Ty::Set(inner) | Ty::ISet(inner) => rust_ty(g.ctx.cp, &g.ctx, inner),
            _ => "DafnyInt".to_owned(),
        };
        Ok(format!("BTreeSet::<{elem_ty}>::new()"))
    } else {
        let mut es = Vec::with_capacity(elems.len());
        for e in elems {
            let raw = rust_expr(g, e)?;
            es.push(crate::rust_poly::coerce_collection_elem(
                g, &raw, &e.ty, ty,
            )?);
        }
        Ok(format!("BTreeSet::from([{}])", es.join(", ")))
    }
}

fn rust_collection_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::SeqDisplay(elems) => {
            if elems.is_empty() {
                let elem_ty = match g.ctx.cp.unwrap_ty(&expr.ty) {
                    Ty::Seq(inner) => rust_ty(g.ctx.cp, &g.ctx, inner),
                    _ => "DafnyInt".to_owned(),
                };
                Ok(format!("Vec::<{elem_ty}>::new()"))
            } else {
                let mut es = Vec::with_capacity(elems.len());
                for e in elems {
                    let raw = rust_expr(g, e)?;
                    es.push(crate::rust_poly::coerce_collection_elem(
                        g, &raw, &e.ty, &expr.ty,
                    )?);
                }
                Ok(format!("vec![{}]", es.join(", ")))
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let ls = rust_expr(g, len)?;
            let is = rust_expr(g, init)?;
            Ok(format!(
                "{{ let _n = usize::try_from({ls}).unwrap_or(0); let _f = {is}; (0.._n).map(|_i| _f(DafnyInt::len_of(_i))).collect::<Vec<_>>() }}"
            ))
        }
        TypedExprKind::SetDisplay { is_iset, elems } => {
            rust_set_display(g, *is_iset, elems, &expr.ty)
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            if elems.is_empty() {
                let unresolved = matches!(
                    g.ctx.cp.unwrap_ty(&expr.ty),
                    Ty::MultiSet(inner)
                        if matches!(g.ctx.cp.unwrap_ty(inner), Ty::Proxy(_) | Ty::Error)
                );
                if unresolved {
                    Ok("DafnyMultiSet::new()".to_owned())
                } else {
                    let elem_ty = match g.ctx.cp.unwrap_ty(&expr.ty) {
                        Ty::MultiSet(inner) => rust_ty(g.ctx.cp, &g.ctx, inner),
                        _ => "DafnyInt".to_owned(),
                    };
                    Ok(format!("DafnyMultiSet::<{elem_ty}>::new()"))
                }
            } else {
                let mut es = Vec::with_capacity(elems.len());
                for e in elems {
                    let raw = rust_expr(g, e)?;
                    es.push(crate::rust_poly::coerce_collection_elem(
                        g, &raw, &e.ty, &expr.ty,
                    )?);
                }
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
                    _ => ("DafnyInt".to_owned(), "DafnyInt".to_owned()),
                };
                Ok(format!("BTreeMap::<{kt}, {vt}>::new()"))
            } else {
                let (kt, vt) = match g.ctx.cp.unwrap_ty(&expr.ty) {
                    Ty::Map(k, v) | Ty::IMap(k, v) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let mut es = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    let mut ks = rust_expr(g, k)?;
                    let mut vs = rust_expr(g, v)?;
                    if let Some(target_k) = kt {
                        ks = crate::rust_poly::rust_coerce(g, &ks, &k.ty, target_k)?;
                    }
                    if let Some(target_v) = vt {
                        vs = crate::rust_poly::rust_coerce(g, &vs, &v.ty, target_v)?;
                    }
                    es.push(format!("({ks}, {vs})"));
                }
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
        let (ls, lty, rs, rty) = crate::rust_poly::coerce_binary_operands(
            g,
            ops[0].0,
            &ls,
            &first.ty,
            &rs,
            &ops[0].1.ty,
        )?;
        return rust_binary_parts(g.ctx.cp, ops[0].0, &ls, &lty, &rs, &rty);
    }
    // Nested blocks evaluate each operand once, and only after the comparisons before it succeed.
    let first_tmp = g.ctx.fresh_tmp("_cr");
    let first_s = rust_expr(g, first)?;
    let mut head = format!("{{ let {first_tmp} = {first_s}; ");
    let mut tail = " }".to_owned();
    let mut operands = vec![(first_tmp, &first.ty)];
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        let is_last = idx + 1 == ops.len();
        let lefts = chain_lefts(*op, idx);
        let mut operand = rust_expr(g, rhs)?;
        let is_bound = !is_last || lefts.len() > 1;
        if is_bound {
            let tmp = g.ctx.fresh_tmp("_cr");
            if idx > 0 {
                head.push_str("{ ");
                tail.push_str(" }");
            }
            let _ = write!(head, "let {tmp} = {operand}; ");
            operand = tmp;
        }
        for left in lefts {
            let (ls, lty) = &operands[left];
            let rs = if is_bound {
                format!("{operand}.clone()")
            } else {
                operand.clone()
            };
            let (ls_c, lty_c, rs_c, rty_c) = crate::rust_poly::coerce_binary_operands(
                g,
                *op,
                &format!("{ls}.clone()"),
                lty,
                &rs,
                &rhs.ty,
            )?;
            let cmp = rust_binary_parts(g.ctx.cp, *op, &ls_c, &lty_c, &rs_c, &rty_c)?;
            let and = if is_last && left == idx { "" } else { " && " };
            let _ = write!(head, "({cmp}){and}");
        }
        operands.push((operand, &rhs.ty));
    }
    Ok(head + &tail)
}

fn rust_cast_expr(g: &mut RustGen<'_>, inner: &TypedExpr, to: &Ty) -> Result<String, String> {
    let ins = rust_expr(g, inner)?;
    g.ctx.check_cast(&inner.ty, to);
    rust_cast_str(g, &ins, &inner.ty, to)
}

pub(crate) fn rust_cast_str(
    g: &mut RustGen<'_>,
    ins: &str,
    from_ty: &Ty,
    to: &Ty,
) -> Result<String, String> {
    let to_u = g.ctx.cp.unwrap_ty(to);
    match (g.ctx.cp.unwrap_ty(from_ty), to_u) {
        (Ty::Char, Ty::BitVec(_)) => Ok(rust_mask_bv(
            &format!("DafnyInt::S(({ins}) as u32 as i64)"),
            to,
            g.ctx.cp,
        )),
        (Ty::Char, Ty::Int | Ty::Nat) => Ok(format!("DafnyInt::S(({ins}) as u32 as i64)")),
        (Ty::Int | Ty::Nat | Ty::BitVec(_), Ty::Char) => Ok(format!(
            "char::from_u32(u32::try_from({ins}).unwrap_or(0)).unwrap_or('\\0')"
        )),
        (Ty::Char, Ty::Real) => Ok(format!(
            "DafnyReal::from_int(DafnyInt::S(({ins}) as u32 as i64))"
        )),
        (Ty::Real, Ty::Real) => Ok(ins.to_owned()),
        (Ty::Real, Ty::Char) => Ok(format!(
            "char::from_u32(u32::try_from(({ins}).floor()).unwrap_or(0)).unwrap_or('\\0')"
        )),
        (Ty::Fp32 | Ty::Fp64, Ty::Real) => Ok(format!("DafnyReal::from_f64(({ins}) as f64)")),
        (_, Ty::Real) => Ok(format!("DafnyReal::from_int({ins})")),
        (Ty::Real, Ty::BitVec(_)) => Ok(rust_mask_bv(&format!("({ins}).floor()"), to, g.ctx.cp)),
        (Ty::Real, Ty::Int | Ty::Nat | Ty::Ordinal) => Ok(format!("({ins}).floor()")),
        (Ty::Fp32, Ty::Fp64) => Ok(format!("(({ins}) as f64)")),
        (Ty::Fp64, Ty::Fp32) => Ok(format!("(({ins}) as f32)")),
        (Ty::Fp32 | Ty::Fp64, Ty::Int | Ty::Nat | Ty::Ordinal) => {
            Ok(format!("DafnyInt::from_f64_trunc(({ins}) as f64)"))
        }
        (_, Ty::Fp32) => Ok(format!("({ins}).to_f32_rne()")),
        (_, Ty::Fp64) => Ok(format!("({ins}).to_f64_rne()")),
        (_, Ty::BitVec(_)) => Ok(rust_mask_bv(ins, to, g.ctx.cp)),
        _ => crate::rust_poly::rust_coerce(g, ins, from_ty, to),
    }
}

fn rust_ctor_field_bind(
    g: &mut RustGen<'_>,
    datatype: DefId,
    field: &DatatypeFieldHir,
    arg: &TypedExpr,
    tp_map: &HashMap<u32, Ty>,
) -> Result<String, String> {
    let raw = rust_expr(g, arg)?;
    let val = crate::rust_poly::coerce_subst(g, &raw, &arg.ty, &field.ty, tp_map)?;
    let wrapped = if is_boxed_field(g.ctx.cp, datatype, &field.ty) {
        format!("Rc::new({val})")
    } else {
        val
    };
    Ok(format!(
        "{}: {wrapped}",
        sanitize_ident(&field.name, RUST_RESERVED)
    ))
}

fn rust_datatype_ctor(
    g: &mut RustGen<'_>,
    datatype: DefId,
    ctor_idx: usize,
    args: &[TypedExpr],
    expr_ty: &Ty,
) -> Result<String, String> {
    let dt_name = g.ctx.ty_name(datatype);
    let Some(dt) = g.ctx.cp.datatypes.get(&datatype) else {
        return Err("missing datatype in constructor expression".to_owned());
    };
    let Some(ctor) = dt.ctors.get(ctor_idx) else {
        return Err("missing constructor in datatype".to_owned());
    };
    let dt_args: &[Ty] = match g.ctx.cp.unwrap_ty(expr_ty) {
        Ty::Datatype { args, .. } => args,
        _ => &[],
    };
    let tp_map =
        crate::rust_poly::build_tp_subst_map(g.ctx.cp, None, None, &dt.type_params, dt_args, &[]);
    let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
    let zipped = exec_ctor_args(ctor, args);
    if zipped.is_empty() {
        return if dt.is_codatatype {
            Ok(format!("{dt_name}::eager({dt_name}Repr::{cname})"))
        } else {
            Ok(format!("{dt_name}::{cname}"))
        };
    }
    if !dt.is_codatatype {
        let binds: Vec<String> = zipped
            .into_iter()
            .map(|(p, a)| rust_ctor_field_bind(g, datatype, p, a, &tp_map))
            .collect::<Result<_, _>>()?;
        return Ok(format!("{dt_name}::{cname} {{ {} }}", binds.join(", ")));
    }
    let mut clones = Vec::new();
    let mut seen_locals = HashSet::new();
    let captured = if zipped.iter().any(|(_, a)| expr_uses_this(a)) {
        g.capture_this()
    } else {
        None
    };
    clones.extend(captured.iter().map(|(stmt, _)| stmt.clone()));
    for (_, a) in &zipped {
        for (fid, fname) in collect_free_locals(a, &g.ghost_locals) {
            if seen_locals.insert(fid) {
                let lname = g.ctx.lookup_local(fid, &fname);
                clones.push(format!("let {lname} = {lname}.clone();"));
            }
        }
    }
    let binds_res: Result<Vec<String>, String> = zipped
        .into_iter()
        .map(|(p, a)| rust_ctor_field_bind(g, datatype, p, a, &tp_map))
        .collect();
    if let Some((_, prev)) = captured {
        g.this_override = prev;
    }
    let binds = binds_res?;
    Ok(format!(
        "{{ {} {dt_name}::lazy(Rc::new(move || {dt_name}Repr::{cname} {{ {} }})) }}",
        clones.join(" "),
        binds.join(", ")
    ))
}

fn rust_datatype_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => rust_datatype_ctor(g, *datatype, *ctor_idx, args, &expr.ty),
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
            let (match_dt, r_expr) = if dt.is_codatatype {
                (
                    format!("{dt_name}Repr"),
                    format!("({}).force()", rust_expr(g, receiver)?),
                )
            } else {
                (dt_name, rust_expr(g, receiver)?)
            };
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            let has_fields = ctor.params.iter().any(|p| !p.is_ghost);
            if has_fields {
                Ok(format!("matches!({r_expr}, {match_dt}::{cname} {{ .. }})"))
            } else {
                Ok(format!("matches!({r_expr}, {match_dt}::{cname})"))
            }
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => rust_datatype_destructor(g, receiver, *datatype, field_name),
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => rust_datatype_update(g, receiver, *datatype, updates),
        _ => Err("internal error in rust_datatype_expr".to_owned()),
    }
}

fn rust_datatype_destructor(
    g: &mut RustGen<'_>,
    receiver: &TypedExpr,
    datatype: DefId,
    field_name: &str,
) -> Result<String, String> {
    let dt_name = g.ctx.ty_name(datatype);
    let r_s = rust_expr(g, receiver)?;
    let f_ident = sanitize_ident(field_name, RUST_RESERVED);
    let Some(dt) = g.ctx.cp.datatypes.get(&datatype) else {
        return Err("missing datatype in destructor".to_owned());
    };
    let (match_dt, sc_expr) = if dt.is_codatatype {
        (format!("{dt_name}Repr"), format!("({r_s}).force()"))
    } else {
        (dt_name, r_s)
    };
    let mut arms = Vec::new();
    for ctor in &dt.ctors {
        if let Some(fld) = ctor
            .params
            .iter()
            .find(|p| !p.is_ghost && p.name == field_name)
        {
            let cname = sanitize_ident(&ctor.name, RUST_RESERVED);
            let ret_expr = if is_boxed_field(g.ctx.cp, datatype, &fld.ty) {
                format!("std::rc::Rc::unwrap_or_clone({f_ident})")
            } else {
                f_ident.clone()
            };
            arms.push(format!(
                "{match_dt}::{cname} {{ {f_ident}, .. }} => {ret_expr}"
            ));
        }
    }
    if arms.is_empty() {
        return Err(format!("destructor `{field_name}` has no non-ghost fields"));
    }
    arms.push("_ => unreachable!(\"invalid destructor\")".to_owned());
    Ok(format!("match ({sc_expr}) {{ {} }}", arms.join(", ")))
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
    let dt_args: &[Ty] = match g.ctx.cp.unwrap_ty(&receiver.ty) {
        Ty::Datatype { args, .. } => args,
        _ => &[],
    };
    let tp_map =
        crate::rust_poly::build_tp_subst_map(g.ctx.cp, None, None, &dt.type_params, dt_args, &[]);
    let mut non_ghost_upd_types: HashMap<&str, &Ty> = HashMap::new();
    for ctor in &dt.ctors {
        for p in &ctor.params {
            if !p.is_ghost {
                non_ghost_upd_types.entry(p.name.as_str()).or_insert(&p.ty);
            }
        }
    }
    let mut upd_map: HashMap<String, String> = HashMap::new();
    for (k, v) in updates {
        if let Some(target_ty) = non_ghost_upd_types.get(k.as_str()) {
            let raw = rust_expr(g, v)?;
            let coerced = crate::rust_poly::coerce_subst(g, &raw, &v.ty, target_ty, &tp_map)?;
            upd_map.insert(sanitize_ident(k, RUST_RESERVED), coerced);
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
                            format!("{f}: Rc::new({val})")
                        } else {
                            format!("{f}: {val}")
                        }
                    },
                )
            })
            .collect();
        if dt.is_codatatype {
            arms.push(format!(
                "{dt_name}Repr::{cname} {{ {pat} }} => {dt_name}::eager({dt_name}Repr::{cname} {{ {} }})",
                ctor_args.join(", ")
            ));
        } else {
            arms.push(format!(
                "{dt_name}::{cname} {{ {pat} }} => {dt_name}::{cname} {{ {} }}",
                ctor_args.join(", ")
            ));
        }
    }
    if arms.is_empty() {
        return Err("datatype update matches no constructors".to_owned());
    }
    arms.push("_ => unreachable!(\"invalid datatype update\")".to_owned());
    let sc_expr = if dt.is_codatatype {
        format!("({r_s}).force()")
    } else {
        r_s
    };
    Ok(format!("match ({sc_expr}) {{ {} }}", arms.join(", ")))
}

fn rust_field_read_expr(
    g: &mut RustGen<'_>,
    receiver: &TypedExpr,
    owner: Option<DefId>,
    field: &str,
    expr_ty: &Ty,
) -> Result<String, String> {
    if matches!(g.ctx.cp.unwrap_ty(&receiver.ty), Ty::Ordinal) {
        let rs = rust_expr(g, receiver)?;
        match field {
            "IsNat" => Ok("true".to_owned()),
            "IsLimit" => Ok(format!("(({rs}) == DafnyInt::S(0))")),
            "IsSucc" => Ok(format!("(({rs}) > DafnyInt::S(0))")),
            "Offset" => Ok(format!("({rs})")),
            _ => Err(format!("unknown ORDINAL member `{field}` in Rust codegen")),
        }
    } else if matches!(receiver.kind, TypedExprKind::This)
        && g.impl_kind == ImplKind::Class
        && !g.this_is_trait()
    {
        let fname = sanitize_ident(field, RUST_RESERVED);
        let this_ref = g.this_override.as_deref().unwrap_or("_dafny_this.clone()");
        if g.owner_def_id
            .is_some_and(|oid| crate::rust_poly::cls_has_computed_const(g.ctx.cp, oid, field))
        {
            Ok(format!("Self::_get_{fname}({this_ref})"))
        } else {
            Ok(format!("({this_ref}).borrow().{fname}.clone()"))
        }
    } else if matches!(g.ctx.cp.unwrap_ty(&receiver.ty), Ty::Trait { .. }) {
        let fname = sanitize_ident(field, RUST_RESERVED);
        let raw = format!("({})._get_{fname}()", rust_expr(g, receiver)?);
        if let Some(oid) = owner
            && let Some(tr) = g.ctx.cp.traits.get(&oid).copied()
            && let Some(fld) = tr.fields.iter().find(|f| f.name == field)
        {
            let tp_map = crate::rust_poly::build_tp_subst_map(
                g.ctx.cp,
                Some(oid),
                Some(receiver),
                &[],
                &[],
                &[(&fld.ty, expr_ty)],
            );
            let from_t = crate::dast::subst_ty_params(&fld.ty, &tp_map);
            crate::rust_poly::rust_coerce(g, &raw, &from_t, expr_ty)
        } else {
            Ok(raw)
        }
    } else {
        let fname = sanitize_ident(field, RUST_RESERVED);
        if matches!(receiver.kind, TypedExprKind::This) && g.impl_kind == ImplKind::Datatype {
            Ok(format!("{}._get_{fname}()", g.self_name()))
        } else if let Ty::Class { id: cls_id, .. } = g.ctx.cp.unwrap_ty(&receiver.ty)
            && crate::rust_poly::cls_has_computed_const(g.ctx.cp, *cls_id, field)
        {
            let cname = g.ctx.ty_name(*cls_id);
            Ok(format!(
                "{cname}::_get_{fname}({})",
                rust_expr(g, receiver)?
            ))
        } else {
            Ok(format!(
                "{}.borrow().{fname}.clone()",
                rust_expr(g, receiver)?
            ))
        }
    }
}

fn rust_call_and_heap_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            args,
            ..
        } => rust_fn_call_expr(g, *func, type_args, receiver.as_deref(), args, &expr.ty),
        TypedExprKind::Apply { callee, args } => {
            let cs = rust_expr(g, callee)?;
            let arrow_ps: Vec<&Ty> = match g.ctx.cp.unwrap_ty(&callee.ty) {
                Ty::Arrow { params, .. } => params
                    .iter()
                    .filter(|p| !matches!(p, Ty::Ghost(_)))
                    .collect(),
                _ => Vec::new(),
            };
            let mut args_s = Vec::with_capacity(args.len());
            for (idx, a) in args.iter().enumerate() {
                let mut a_s = rust_expr(g, a)?;
                if let Some(pt) = arrow_ps.get(idx) {
                    a_s = crate::rust_poly::rust_coerce(g, &a_s, &a.ty, pt)?;
                }
                args_s.push(a_s);
            }
            Ok(format!("({cs})({})", args_s.join(", ")))
        }
        TypedExprKind::FieldRead {
            receiver,
            owner,
            field,
            ..
        } => rust_field_read_expr(g, receiver, *owner, field, &expr.ty),
        TypedExprKind::ArrayLength { receiver, dim } => {
            let rs = rust_expr(g, receiver)?;
            if let Ty::Array { dims, .. } = g.ctx.cp.unwrap_ty(&receiver.ty)
                && *dims >= 2
            {
                g.ctx.check_array_length(*dims);
                Ok(format!("({rs}.borrow().dims[{dim}].clone())"))
            } else {
                Ok(format!("DafnyInt::len_of({rs}.borrow().len())"))
            }
        }
        TypedExprKind::NewObject { .. } | TypedExprKind::NewArray { .. } => {
            rust_new_obj_or_array_expr(g, expr)
        }
        _ => Err("internal error in rust_call_and_heap_expr".to_owned()),
    }
}

/// Lowered call arguments with the type substitution used to coerce them.
struct CoercedCallArgs<'a> {
    lowered: Vec<String>,
    pat_pairs: Vec<(&'a Ty, &'a Ty)>,
    tp_map: HashMap<u32, Ty>,
}

/// Lowers the non-ghost arguments of a function call, coerced to the
/// instantiated parameter types.
fn rust_coerced_call_args<'a>(
    g: &mut RustGen<'_>,
    f_hir: Option<&'a FunctionHir>,
    receiver: Option<&TypedExpr>,
    args: &'a [TypedExpr],
    resolved_targs: &[Ty],
    expr_ty: &'a Ty,
) -> Result<CoercedCallArgs<'a>, String> {
    let exec_f_params: Vec<&VarDeclHir> =
        f_hir.map_or_default(|f| f.params.iter().filter(|p| !p.is_ghost).collect());
    let exec_args = exec_call_args(f_hir.map(|f| f.params.as_slice()), args);
    let mut pat_pairs: Vec<(&Ty, &Ty)> = f_hir.map_or_default(|f| vec![(&f.return_ty, expr_ty)]);
    pat_pairs.extend(
        exec_f_params
            .iter()
            .zip(exec_args.iter())
            .map(|(fp, a)| (&fp.ty, &a.ty)),
    );
    let tp_map = crate::rust_poly::build_tp_subst_map(
        g.ctx.cp,
        f_hir.and_then(|f| f.enclosing_datatype),
        receiver,
        f_hir.map_or(&[][..], |f| f.type_params.as_slice()),
        resolved_targs,
        &pat_pairs,
    );
    let mut lowered = Vec::with_capacity(exec_args.len());
    for (idx, a) in exec_args.into_iter().enumerate() {
        let mut a_s = rust_expr(g, a)?;
        if let Some(fp) = exec_f_params.get(idx) {
            a_s = crate::rust_poly::coerce_subst(g, &a_s, &a.ty, &fp.ty, &tp_map)?;
        }
        lowered.push(a_s);
    }
    Ok(CoercedCallArgs {
        lowered,
        pat_pairs,
        tp_map,
    })
}

fn rust_fn_call_expr(
    g: &mut RustGen<'_>,
    func: DefId,
    type_args: &[Ty],
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    expr_ty: &Ty,
) -> Result<String, String> {
    let fname = g.ctx.fn_name(func);
    let f_hir = g.ctx.cp.functions.get(&func).copied();
    if f_hir.is_some_and(|f| !func_is_callable(g.ctx.cp, f)) {
        return rust_default(g, expr_ty);
    }
    let resolved_targs = infer_fn_call_type_args(g.ctx.cp, f_hir, type_args, args, expr_ty);
    let mut cargs = rust_tp_default_args(
        g,
        f_hir.map_or(&[][..], |f| f.type_params.as_slice()),
        &resolved_targs,
    )?;
    if args.is_empty()
        && let Some(f) = f_hir
        && arrow_depth(g.ctx.cp, expr_ty) > arrow_depth(g.ctx.cp, &f.return_ty)
    {
        return rust_fn_value(g, f, expr_ty, receiver, &resolved_targs, cargs);
    }
    let CoercedCallArgs {
        lowered,
        pat_pairs,
        tp_map,
    } = rust_coerced_call_args(g, f_hir, receiver, args, &resolved_targs, expr_ty)?;
    cargs.extend(lowered);
    let targs = if cargs.is_empty() && f_hir.is_some_and(|f| !f.type_params.is_empty()) {
        turbofish_suffix_force(g, f_hir.map_or(0, |f| f.type_params.len()), &resolved_targs)
    } else {
        turbofish_suffix(g, f_hir.map_or(0, |f| f.type_params.len()), &resolved_targs)
    };
    let is_static = f_hir.is_none_or(|f| f.is_static);
    let owner_id = f_hir.and_then(|f| f.enclosing_datatype);
    if let Some(oid) = owner_id
        && !is_static
        && g.ctx.cp.newtypes.contains_key(&oid)
    {
        let recv_s = match receiver {
            Some(r) => rust_expr(g, r)?,
            None => g
                .this_override
                .clone()
                .unwrap_or_else(|| "_this.clone()".to_owned()),
        };
        let mut all_args = vec![recv_s];
        all_args.extend(cargs);
        Ok(format!(
            "{}::{fname}{targs}({})",
            g.ctx.ty_name(oid),
            all_args.join(", ")
        ))
    } else if !is_static && let Some(recv) = receiver {
        rust_instance_fn_call(g, &fname, &targs, owner_id, recv, &cargs)
    } else if !is_static && owner_id.is_some() {
        if g.impl_kind == ImplKind::Class {
            let mut full_args = vec!["_dafny_this.clone()".to_owned()];
            full_args.extend(cargs);
            Ok(format!("Self::{fname}{targs}({})", full_args.join(", ")))
        } else {
            Ok(format!(
                "{}.{fname}{targs}({})",
                g.self_name(),
                cargs.join(", ")
            ))
        }
    } else if let Some(oid) = owner_id {
        let enc_targs = crate::rust_poly::format_enclosing_turbofish(g, oid, receiver, &pat_pairs);
        let raw = format!(
            "{}{enc_targs}::{fname}{targs}({})",
            g.ctx.ty_name(oid),
            cargs.join(", ")
        );
        if let Some(f) = f_hir {
            let from_t = crate::dast::subst_ty_params(&f.return_ty, &tp_map);
            crate::rust_poly::rust_coerce(g, &raw, &from_t, expr_ty)
        } else {
            Ok(raw)
        }
    } else {
        let raw = format!("{fname}{targs}({})", cargs.join(", "));
        if let Some(f) = f_hir {
            let from_t = crate::dast::subst_ty_params(&f.return_ty, &tp_map);
            crate::rust_poly::rust_coerce(g, &raw, &from_t, expr_ty)
        } else {
            Ok(raw)
        }
    }
}

fn rust_instance_fn_call(
    g: &mut RustGen<'_>,
    fname: &str,
    targs: &str,
    owner_id: Option<DefId>,
    recv: &TypedExpr,
    cargs: &[String],
) -> Result<String, String> {
    let is_dt = owner_id.is_some_and(|oid| g.ctx.cp.datatypes.contains_key(&oid))
        || matches!(
            g.ctx.cp.unwrap_ty(&recv.ty),
            Ty::Datatype { .. } | Ty::Trait { .. }
        );
    if is_dt {
        if matches!(recv.kind, TypedExprKind::This) && g.impl_kind == ImplKind::Datatype {
            Ok(format!(
                "{}.{fname}{targs}({})",
                g.self_name(),
                cargs.join(", ")
            ))
        } else {
            Ok(format!(
                "({}).{fname}{targs}({})",
                rust_expr(g, recv)?,
                cargs.join(", ")
            ))
        }
    } else {
        let r_s = rust_expr(g, recv)?;
        let mut full_args = vec![r_s];
        full_args.extend(cargs.iter().cloned());
        if let Some(cid) = class_owner_id(g.ctx.cp, owner_id, &recv.ty) {
            Ok(format!(
                "{}::{fname}{targs}({})",
                g.ctx.ty_name(cid),
                full_args.join(", ")
            ))
        } else if matches!(recv.kind, TypedExprKind::This) && g.impl_kind == ImplKind::Class {
            Ok(format!("Self::{fname}{targs}({})", full_args.join(", ")))
        } else {
            Err("cannot resolve class target for instance function call".to_owned())
        }
    }
}

fn class_owner_id(
    cp: &CompiledProgram<'_>,
    owner_id: Option<DefId>,
    recv_ty: &Ty,
) -> Option<DefId> {
    if let Some(oid) = owner_id
        && cp.classes.contains_key(&oid)
    {
        return Some(oid);
    }
    if let Ty::Class { id, .. } = cp.unwrap_ty(recv_ty) {
        return Some(*id);
    }
    None
}

fn rust_new_obj_or_array_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            type_args,
            args,
        } => {
            let Some(cid) = class_id else {
                return Ok("DafnyObject::plain()".to_owned());
            };
            if ctor_id.is_none() {
                let message = object_without_constructor(g.ctx.cp, expr.span, &expr.ty);
                g.ctx.refuse(Pass::First, expr.span, message);
                return Ok(String::new());
            }
            let cname = g.ctx.ty_name(*cid);
            let cls_hir = g.ctx.cp.classes.get(cid).copied();
            let cls_tps = cls_hir.map_or(0, |c| c.type_params.len());
            let cls_arg_tys: &[Ty] = match g.ctx.cp.unwrap_ty(&expr.ty) {
                Ty::Class { args: ca, .. } if !ca.is_empty() => ca,
                _ => type_args,
            };
            let cls_targs = turbofish_suffix(g, cls_tps, cls_arg_tys);
            if let Some(ctor) = ctor_id {
                let ctor_hir = g.ctx.cp.methods.get(ctor).copied();
                if ctor_hir.is_some_and(|m| m.is_ghost) {
                    return Ok(format!("DafnyRef::new({cname}{cls_targs}::default())"));
                }
                let own_args = type_args.get(cls_tps..).unwrap_or_default();
                let mname = g.ctx.method_name(*ctor);
                let mut cargs = rust_tp_default_args(
                    g,
                    ctor_hir.map_or(&[][..], |m| m.type_params.as_slice()),
                    own_args,
                )?;
                let mut tp_map = crate::rust_poly::build_tp_subst_map(
                    g.ctx.cp,
                    Some(*cid),
                    Some(expr),
                    ctor_hir.map_or(&[][..], |m| m.type_params.as_slice()),
                    own_args,
                    &[],
                );
                if let Some(cls) = cls_hir {
                    for (tp, arg) in cls.type_params.iter().zip(cls_arg_tys.iter()) {
                        if !matches!(arg, Ty::Proxy(_) | Ty::Error) {
                            tp_map.entry(tp.id).or_insert_with(|| arg.clone());
                        }
                    }
                }
                let exec_ps: Vec<&VarDeclHir> =
                    ctor_hir.map_or_default(|m| m.params.iter().filter(|p| !p.is_ghost).collect());
                for (idx, a) in exec_call_args(ctor_hir.map(|m| m.params.as_slice()), args)
                    .into_iter()
                    .enumerate()
                {
                    let mut a_s = rust_expr(g, a)?;
                    if let Some(cp) = exec_ps.get(idx) {
                        a_s = crate::rust_poly::coerce_subst(g, &a_s, &a.ty, &cp.ty, &tp_map)?;
                    }
                    cargs.push(a_s);
                }
                let targs =
                    turbofish_suffix(g, ctor_hir.map_or(0, |m| m.type_params.len()), type_args);
                let obj = g.ctx.fresh_tmp("_obj");
                let mut full_args = vec![format!("{obj}.clone()")];
                full_args.extend(cargs);
                Ok(format!(
                    "{{ let {obj} = DafnyRef::new({cname}{cls_targs}::default()); {cname}{cls_targs}::{mname}{targs}({}); {obj} }}",
                    full_args.join(", ")
                ))
            } else {
                Ok(format!("DafnyRef::new({cname}{cls_targs}::default())"))
            }
        }
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
            ..
        } => {
            g.ctx.check_new_array(dims.len());
            rust_new_array_expr(g, elem_ty, dims, init.as_deref())
        }
        _ => Err("internal error in rust_new_obj_or_array_expr".to_owned()),
    }
}

fn rust_index_and_member_expr(g: &mut RustGen<'_>, expr: &TypedExpr) -> Result<String, String> {
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            let rs = match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Array { .. } => rust_expr(g, receiver)?,
                _ => rust_borrow_expr(g, receiver)?,
            };
            let is_md = indices.len() >= 2
                || matches!(
                    g.ctx.cp.unwrap_ty(&receiver.ty),
                    Ty::Array { dims, .. } if *dims >= 2
                );
            if is_md {
                let arr = g.ctx.fresh_tmp("_arr");
                let mut is = Vec::with_capacity(indices.len());
                for ix in indices {
                    is.push(rust_expr(g, ix)?);
                }
                return Ok(format!(
                    "{{ let {arr} = {rs}; let _idx = {arr}.borrow().index(&[{}]); let _elem = {arr}.borrow().data[_idx].clone(); _elem }}",
                    is.join(", ")
                ));
            }
            let idx0 = match indices.first() {
                None => "DafnyInt::S(0)".to_owned(),
                Some(i) => rust_expr(g, i)?,
            };
            match g.ctx.cp.unwrap_ty(&receiver.ty) {
                Ty::Map(k, _) | Ty::IMap(k, _) => {
                    let k_coerced = if let Some(i) = indices.first() {
                        crate::rust_poly::rust_coerce(g, &idx0, &i.ty, k)?
                    } else {
                        idx0
                    };
                    Ok(format!(
                        "{rs}.get(&({k_coerced})).expect(\"map key missing\").clone()"
                    ))
                }
                Ty::MultiSet(e) => {
                    let e_coerced = if let Some(i) = indices.first() {
                        crate::rust_poly::rust_coerce(g, &idx0, &i.ty, e)?
                    } else {
                        idx0
                    };
                    Ok(format!("{rs}.count(&({e_coerced}))"))
                }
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
        } => rust_index_update_expr(g, receiver, index, value),
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let ss = match start.as_ref() {
                None => "DafnyInt::S(0)".to_owned(),
                Some(s) => rust_expr(g, s)?,
            };
            let es = match end.as_ref() {
                None => "std::option::Option::None".to_owned(),
                Some(e) => format!("std::option::Option::Some({})", rust_expr(g, e)?),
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
        TypedExprKind::RealFloor(inner) => Ok(format!("({}).floor()", rust_expr(g, inner)?)),
        _ => Err("internal error in rust_index_and_member_expr".to_owned()),
    }
}

fn rust_match_expr(
    g: &mut RustGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[bayleaf_resolve::hir::TypedMatchCaseExpr],
    expr_ty: &Ty,
) -> Result<String, String> {
    let sc = rust_expr(g, scrutinee)?;
    let needs_guards = cases
        .iter()
        .any(|c| pattern_needs_guards(g.ctx.cp, &c.pattern));
    if !needs_guards {
        let sc_match = rust_match_scrutinee(g.ctx.cp, &scrutinee.ty, sc);
        let mut arms = Vec::with_capacity(cases.len() + 1);
        let mut has_wildcard = false;
        for c in cases {
            has_wildcard |= is_catch_all(&c.pattern);
            g.ctx.register_pattern_aliases(&c.pattern);
            let p = rust_pattern(g, &c.pattern)?;
            let b_raw = rust_expr(g, &c.body)?;
            let b = crate::rust_poly::rust_coerce(g, &b_raw, &c.body.ty, expr_ty)?;
            arms.push(format!("{p} => {b}"));
        }
        if !has_wildcard {
            arms.push("_ => unreachable!()".to_owned());
        }
        return Ok(format!("match ({sc_match}) {{ {} }}", arms.join(", ")));
    }

    let sc_var = g.ctx.fresh_tmp("_me");
    let done_lbl = g.ctx.fresh_tmp("'_me");
    let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("    ", 512));
    let res = (|| -> Result<(), String> {
        g.ctx.line(&format!("let {sc_var} = {sc};"));
        g.ctx.line(&format!("{done_lbl}: {{"));
        g.ctx.indent();
        for c in cases {
            g.ctx.register_pattern_aliases(&c.pattern);
            emit_rust_pattern_guard(g, &sc_var, &c.pattern, &mut |g_inner| {
                let b_raw = rust_expr(g_inner, &c.body)?;
                let b = crate::rust_poly::rust_coerce(g_inner, &b_raw, &c.body.ty, expr_ty)?;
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

fn rust_binary_expr(
    g: &mut RustGen<'_>,
    op: BinOp,
    left: &TypedExpr,
    right: &TypedExpr,
    expr_ty: &Ty,
) -> Result<String, String> {
    let lty_unwrapped = g.ctx.cp.unwrap_ty(&left.ty);
    let rty_unwrapped = g.ctx.cp.unwrap_ty(&right.ty);
    let same_ty = lty_unwrapped == rty_unwrapped;
    let ls = if same_ty
        && matches!(op, BinOp::Disjoint | BinOp::Sub | BinOp::Mul)
        && matches!(lty_unwrapped, Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_))
    {
        rust_borrow_expr(g, left)?
    } else {
        rust_expr(g, left)?
    };
    let rs = if matches!(
        op,
        BinOp::In | BinOp::NotIn | BinOp::Disjoint | BinOp::Sub | BinOp::Mul
    ) && matches!(
        rty_unwrapped,
        Ty::Seq(_) | Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_) | Ty::Map(_, _) | Ty::IMap(_, _)
    ) && !(op == BinOp::Sub && matches!(lty_unwrapped, Ty::Map(_, _) | Ty::IMap(_, _)))
        && (matches!(op, BinOp::In | BinOp::NotIn) || same_ty)
    {
        // Only borrow when `rust_coerce` won't run `into_iter()` on the operand.
        let elem_matches = match (op, rty_unwrapped) {
            (BinOp::In | BinOp::NotIn, Ty::Seq(e) | Ty::Set(e) | Ty::ISet(e) | Ty::MultiSet(e)) => {
                lty_unwrapped == g.ctx.cp.unwrap_ty(e)
            }
            (BinOp::In | BinOp::NotIn, Ty::Map(k, _) | Ty::IMap(k, _)) => {
                lty_unwrapped == g.ctx.cp.unwrap_ty(k)
            }
            _ => same_ty,
        };
        if elem_matches {
            rust_borrow_expr(g, right)?
        } else {
            rust_expr(g, right)?
        }
    } else {
        rust_expr(g, right)?
    };
    let (ls, lty, rs, rty) =
        crate::rust_poly::coerce_binary_operands(g, op, &ls, &left.ty, &rs, &right.ty)?;
    let raw = rust_binary_parts(g.ctx.cp, op, &ls, &lty, &rs, &rty)?;
    if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
        && matches!(
            g.ctx.cp.unwrap_ty(&lty),
            Ty::Seq(_)
                | Ty::Set(_)
                | Ty::ISet(_)
                | Ty::MultiSet(_)
                | Ty::Map(_, _)
                | Ty::IMap(_, _)
        )
    {
        crate::rust_poly::rust_coerce(g, &raw, &lty, expr_ty)
    } else {
        Ok(raw)
    }
}

fn rust_index_update_expr(
    g: &mut RustGen<'_>,
    receiver: &TypedExpr,
    index: &TypedExpr,
    value: &TypedExpr,
) -> Result<String, String> {
    let rs = rust_expr(g, receiver)?;
    let is = rust_expr(g, index)?;
    let vs = rust_expr(g, value)?;
    match g.ctx.cp.unwrap_ty(&receiver.ty) {
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            let is = crate::rust_poly::rust_coerce(g, &is, &index.ty, k)?;
            let vs = crate::rust_poly::rust_coerce(g, &vs, &value.ty, v)?;
            Ok(format!("dafny_map_update({rs}, {is}, {vs})"))
        }
        Ty::MultiSet(_) => {
            let operation = format!("<i>EmitIndexCollectionUpdate for {}</i>", receiver.ty);
            g.ctx
                .refuse_operation_at(origin_of(g.ctx.cp, receiver), &operation);
            Ok(String::new())
        }
        Ty::Seq(e) => {
            let vs = crate::rust_poly::rust_coerce(g, &vs, &value.ty, e)?;
            Ok(format!("dafny_seq_update({rs}, {is}, {vs})"))
        }
        _ => Ok(format!("dafny_seq_update({rs}, {is}, {vs})")),
    }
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
        BinOp::Explies => Ok(format!("(!({rs}) || ({ls}))")),
        BinOp::And => Ok(format!("(({ls}) && ({rs}))")),
        BinOp::Or => Ok(format!("(({ls}) || ({rs}))")),
        BinOp::Equiv | BinOp::Eq => Ok(format!("(({ls}) == ({rs}))")),
        BinOp::Neq => Ok(format!("(({ls}) != ({rs}))")),
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => rust_cmp_binary(op, lty, ls, rs),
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
            Ty::Char => Ok(format!(
                "char::from_u32((({ls}) as u32).wrapping_add(({rs}) as u32)).unwrap_or('\\0')"
            )),
            Ty::Seq(_) => Ok(format!("dafny_seq_concat({ls}, {rs})")),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("dafny_set_union({ls}, {rs})")),
            Ty::MultiSet(_) => Ok(format!("({ls}.union(&{rs}))")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("dafny_map_union({ls}, {rs})")),
            Ty::BitVec(_) => Ok(rust_mask_bv(&format!("({ls}) + ({rs})"), lty_raw, cp)),
            _ => Ok(format!("(({ls}) + ({rs}))")),
        },
        BinOp::Sub => match lty {
            Ty::Char => Ok(format!(
                "char::from_u32((({ls}) as u32).wrapping_sub(({rs}) as u32)).unwrap_or('\\0')"
            )),
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("dafny_set_diff(&({ls}), &({rs}))")),
            Ty::MultiSet(_) => Ok(format!("({ls}.diff(&{rs}))")),
            Ty::Map(_, _) | Ty::IMap(_, _) => Ok(format!("dafny_map_diff({ls}, {rs})")),
            Ty::BitVec(_) => Ok(rust_mask_bv(&format!("({ls}) - ({rs})"), lty_raw, cp)),
            _ => Ok(format!("(({ls}) - ({rs}))")),
        },
        BinOp::Mul => match lty {
            Ty::Set(_) | Ty::ISet(_) => Ok(format!("dafny_set_inter(&({ls}), &({rs}))")),
            Ty::MultiSet(_) => Ok(format!("({ls}.inter(&{rs}))")),
            Ty::BitVec(_) => Ok(rust_mask_bv(&format!("({ls}) * ({rs})"), lty_raw, cp)),
            _ => Ok(format!("(({ls}) * ({rs}))")),
        },
        BinOp::Div => match lty {
            Ty::Real | Ty::Fp32 | Ty::Fp64 => Ok(format!("(({ls}) / ({rs}))")),
            _ => Ok(format!("dafny_div({ls}, {rs})")),
        },
        BinOp::Mod => Ok(format!("dafny_mod({ls}, {rs})")),
        BinOp::ShiftLeft | BinOp::ShiftRight => {
            let Ty::BitVec(w) = lty else {
                return Err("shift of a value that is not a bit-vector in Rust codegen".to_owned());
            };
            Ok(match op {
                BinOp::ShiftLeft => format!("({ls}).bv_shl({rs}, {w})"),
                _ => format!("({ls}).bv_shr({rs})"),
            })
        }
        BinOp::BitAnd => Ok(format!("(({ls}) & ({rs}))")),
        BinOp::BitOr => Ok(format!("(({ls}) | ({rs}))")),
        BinOp::BitXor => Ok(format!("(({ls}) ^ ({rs}))")),
        BinOp::BvRotateLeft | BinOp::BvRotateRight => {
            Err("internal error in rust_binary_parts".to_owned())
        }
        BinOp::DecreasesTo | BinOp::NonincreasesTo => Err(
            "decreases relation operator is not supported in executable Rust codegen".to_owned(),
        ),
    }
}

fn rust_cmp_binary(op: BinOp, lty: &Ty, ls: &str, rs: &str) -> Result<String, String> {
    match op {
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
        _ => Err("internal error in rust_cmp_binary".to_owned()),
    }
}

fn emit_rust_tail_continue(
    g: &mut RustGen<'_>,
    tt: &RustTailTarget,
    receiver: Option<&TypedExpr>,
    new_arg_exprs: &[String],
) -> Result<(), String> {
    let this_tmp = if tt.has_this {
        match receiver {
            None => None,
            Some(r) if matches!(r.kind, TypedExprKind::This) => None,
            Some(r) => {
                let rs = rust_expr(g, r)?;
                let t = g.ctx.fresh_tmp("_tr_this");
                g.ctx.line(&format!("let {t} = {rs};"));
                Some(t)
            }
        }
    } else {
        None
    };
    let mut tmps = Vec::with_capacity(new_arg_exprs.len());
    for (idx, val_s) in new_arg_exprs.iter().enumerate() {
        let t = g.ctx.fresh_tmp(&format!("_tr_{idx}"));
        g.ctx.line(&format!("let {t} = {val_s};"));
        tmps.push(t);
    }
    if let Some(t) = this_tmp {
        g.ctx.line(&format!("_dafny_this = {t};"));
    }
    for (p, t) in tt.param_names.iter().zip(tmps.iter()) {
        g.ctx.line(&format!("{p} = {t};"));
    }
    g.ctx.line("continue 'tail_loop;");
    Ok(())
}

/// The element that `call` of the function `init` gives. The function can have another result type
/// than the elements: that of `_ => null` is `object?`.
fn init_elem(
    g: &mut RustGen<'_>,
    call: &str,
    init: &TypedExpr,
    elem_ty: &Ty,
) -> Result<String, String> {
    match g.ctx.cp.unwrap_ty(&init.ty) {
        Ty::Arrow { ret, .. } => crate::rust_poly::rust_coerce(g, call, &ret.clone(), elem_ty),
        _ => Ok(call.to_owned()),
    }
}

fn rust_new_array_expr(
    g: &mut RustGen<'_>,
    elem_ty: &Ty,
    dims: &[TypedExpr],
    init: Option<&TypedExpr>,
) -> Result<String, String> {
    if dims.is_empty() {
        return match init {
            None => Ok("DafnyRef::new(Vec::new())".to_owned()),
            Some(e) => Ok(format!("DafnyRef::new({})", rust_expr(g, e)?)),
        };
    }
    if dims.len() == 1 {
        let d0 = rust_expr(g, &dims[0])?;
        return match init {
            Some(e) if matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Seq(_)) => {
                Ok(format!("DafnyRef::new(({}).clone())", rust_expr(g, e)?))
            }
            Some(e) if matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. }) => {
                let f_s = rust_expr(g, e)?;
                let elem = init_elem(g, "_f(DafnyInt::len_of(_i))", e, elem_ty)?;
                Ok(format!(
                    "DafnyRef::new({{ let _n = usize::try_from({d0}).unwrap_or(0); let _f = {f_s}; (0.._n).map(|_i| {elem}).collect::<Vec<_>>() }})"
                ))
            }
            _ => {
                let val = rust_default(g, elem_ty)?;
                Ok(format!(
                    "DafnyRef::new(vec![{val}; usize::try_from({d0}).unwrap_or(0)])"
                ))
            }
        };
    }
    let mut dim_binds = String::new();
    let mut dim_vars = Vec::with_capacity(dims.len());
    let mut idx_vars = Vec::with_capacity(dims.len());
    for (i, d) in dims.iter().enumerate() {
        let dv = g.ctx.fresh_tmp(&format!("_d{i}"));
        let ds = rust_expr(g, d)?;
        let _ = write!(dim_binds, "let {dv}: DafnyInt = {ds}; ");
        dim_vars.push(dv);
        idx_vars.push(g.ctx.fresh_tmp(&format!("_i{i}")));
    }
    let data_expr = if let Some(e) = init
        && matches!(g.ctx.cp.unwrap_ty(&e.ty), Ty::Arrow { .. })
    {
        let f_s = rust_expr(g, e)?;
        let f_tmp = g.ctx.fresh_tmp("_finit");
        let _ = write!(
            dim_binds,
            "let {f_tmp} = {f_s}; let mut _data = Vec::new(); "
        );
        let mut loop_head = String::new();
        for (dv, iv) in dim_vars.iter().zip(idx_vars.iter()) {
            let _ = write!(
                loop_head,
                "for {iv} in 0..usize::try_from({dv}.clone()).unwrap_or(0) {{ "
            );
        }
        let call_args: Vec<String> = (idx_vars.iter())
            .map(|v| format!("DafnyInt::len_of({v})"))
            .collect();
        let closes = "}".repeat(dim_vars.len());
        let call = format!("{f_tmp}({})", call_args.join(", "));
        let elem = init_elem(g, &call, e, elem_ty)?;
        format!("{loop_head}_data.push({elem}); {closes} _data")
    } else {
        let val = rust_default(g, elem_ty)?;
        let prods: Vec<String> = dim_vars
            .iter()
            .map(|d| format!("usize::try_from({d}.clone()).unwrap_or(0)"))
            .collect();
        format!("vec![{val}; {}]", prods.join(" * "))
    };
    Ok(format!(
        "DafnyRef::new({{ {dim_binds}DafnyMdArray {{ dims: vec![{}], data: {{ {data_expr} }} }} }})",
        dim_vars
            .iter()
            .map(|d| format!("{d}.clone()"))
            .collect::<Vec<_>>()
            .join(", ")
    ))
}

fn infer_fn_call_type_args(
    cp: &CompiledProgram<'_>,
    f_hir: Option<&FunctionHir>,
    type_args: &[Ty],
    args: &[TypedExpr],
    expr_ty: &Ty,
) -> Vec<Ty> {
    let Some(f) = f_hir else {
        return type_args.to_vec();
    };
    let mut subst: HashMap<u32, Ty> = HashMap::new();
    if args.is_empty()
        && arrow_depth(cp, expr_ty) > arrow_depth(cp, &f.return_ty)
        && let Ty::Arrow {
            params: ap,
            ret: ar,
            ..
        } = cp.unwrap_ty(expr_ty)
    {
        match_ty_for_params(cp, &f.return_ty, ar, &mut subst);
        for (p, a) in f
            .params
            .iter()
            .filter(|p| !p.is_ghost)
            .zip(ap.iter().filter(|t| !matches!(t, Ty::Ghost(_))))
        {
            match_ty_for_params(cp, &p.ty, a, &mut subst);
        }
    } else {
        match_ty_for_params(cp, &f.return_ty, expr_ty, &mut subst);
        for (p, a) in f.params.iter().filter(|p| !p.is_ghost).zip(args.iter()) {
            let concrete = infer_arg_concrete_ty(a);
            match_ty_for_params(cp, &p.ty, &concrete, &mut subst);
        }
    }
    f.type_params
        .iter()
        .enumerate()
        .map(|(idx, tp)| pick_inferred_type_arg(cp, tp, idx, type_args, &subst))
        .collect()
}

fn infer_method_call_type_args(
    cp: &CompiledProgram<'_>,
    m_hir: Option<&MethodHir>,
    type_args: &[Ty],
    args: &[TypedExpr],
    outs: &[TypedAssignLhs],
) -> Vec<Ty> {
    let Some(m) = m_hir else {
        return type_args.to_vec();
    };
    let mut subst: HashMap<u32, Ty> = HashMap::new();
    for (ret, lhs) in m.returns.iter().zip(outs.iter()) {
        if !ret.is_ghost {
            match_ty_for_params(cp, &ret.ty, lhs.ty(), &mut subst);
        }
    }
    for (p, a) in exec_call_args(Some(m.params.as_slice()), args)
        .into_iter()
        .zip(m.params.iter().filter(|p| !p.is_ghost))
    {
        let concrete = infer_arg_concrete_ty(p);
        match_ty_for_params(cp, &a.ty, &concrete, &mut subst);
    }
    m.type_params
        .iter()
        .enumerate()
        .map(|(idx, tp)| pick_inferred_type_arg(cp, tp, idx, type_args, &subst))
        .collect()
}

fn pick_inferred_type_arg(
    cp: &CompiledProgram<'_>,
    tp: &TypeParamHir,
    idx: usize,
    type_args: &[Ty],
    subst: &HashMap<u32, Ty>,
) -> Ty {
    let explicit = type_args
        .get(idx)
        .filter(|t| !matches!(t, Ty::Proxy(_) | Ty::Error));
    if let Some(t) = explicit {
        if matches!(cp.unwrap_ty(t), Ty::Int)
            && let Some(s) = subst.get(&tp.id)
            && crate::rust_poly::is_ref_or_trait_ty(cp, s)
        {
            return s.clone();
        }
        return t.clone();
    }
    subst.get(&tp.id).cloned().unwrap_or(Ty::Int)
}

fn infer_arg_concrete_ty(arg: &TypedExpr) -> Ty {
    if matches!(arg.kind, TypedExprKind::Null) {
        Ty::Object { nullable: true }
    } else {
        arg.ty.clone()
    }
}

fn match_ty_for_params(
    cp: &CompiledProgram<'_>,
    pattern: &Ty,
    concrete: &Ty,
    subst: &mut HashMap<u32, Ty>,
) {
    match (cp.unwrap_ty(pattern), cp.unwrap_ty(concrete)) {
        (Ty::TypeParam { id, .. }, c) if !matches!(c, Ty::Proxy(_) | Ty::Error) => {
            subst.entry(*id).or_insert_with(|| c.clone());
        }
        (Ty::Seq(a), Ty::Seq(b))
        | (Ty::Set(a) | Ty::ISet(a), Ty::Set(b) | Ty::ISet(b))
        | (Ty::MultiSet(a), Ty::MultiSet(b))
        | (Ty::Array { elem: a, .. }, Ty::Array { elem: b, .. }) => {
            match_ty_for_params(cp, a, b, subst);
        }
        (Ty::Map(k1, v1) | Ty::IMap(k1, v1), Ty::Map(k2, v2) | Ty::IMap(k2, v2)) => {
            match_ty_for_params(cp, k1, k2, subst);
            match_ty_for_params(cp, v1, v2, subst);
        }
        (Ty::Tuple(xs), Ty::Tuple(ys)) => {
            for (x, y) in xs.iter().zip(ys.iter()) {
                match_ty_for_params(cp, x, y, subst);
            }
        }
        (
            Ty::Datatype { args: a1, .. } | Ty::Class { args: a1, .. } | Ty::Trait { args: a1, .. },
            Ty::Datatype { args: a2, .. } | Ty::Class { args: a2, .. } | Ty::Trait { args: a2, .. },
        ) => {
            for (x, y) in a1.iter().zip(a2.iter()) {
                match_ty_for_params(cp, x, y, subst);
            }
        }
        _ => {}
    }
}

fn emit_rust_tail_fn_expr(
    g: &mut RustGen<'_>,
    expr: &TypedExpr,
    tt: &RustTailTarget,
) -> Result<(), String> {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            args,
            ..
        } if *func == tt.id => {
            let f_hir = g.ctx.cp.functions.get(func).copied();
            let resolved_targs =
                infer_fn_call_type_args(g.ctx.cp, f_hir, type_args, args, &expr.ty);
            let new_vals = rust_coerced_call_args(
                g,
                f_hir,
                receiver.as_deref(),
                args,
                &resolved_targs,
                &expr.ty,
            )?
            .lowered;
            emit_rust_tail_continue(g, tt, receiver.as_deref(), &new_vals)?;
            Ok(())
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cs = rust_expr(g, cond)?;
            g.ctx.line(&format!("if {cs} {{"));
            g.ctx.indent();
            emit_rust_tail_fn_expr(g, then_branch, tt)?;
            g.ctx.dedent();
            g.ctx.line("} else {");
            g.ctx.indent();
            emit_rust_tail_fn_expr(g, else_branch, tt)?;
            g.ctx.dedent();
            g.ctx.line("}");
            Ok(())
        }
        TypedExprKind::Let {
            is_such_that: false,
            vars,
            rhs,
            body,
            ..
        } => {
            for (v, r) in exec_let_bindings(vars, rhs) {
                let vn = g.ctx.local_name(v);
                let rs = rust_expr(g, r)?;
                let rs = crate::rust_poly::rust_coerce(g, &rs, &r.ty, &v.ty)?;
                g.ctx.line(&format!("let {vn} = {rs};"));
            }
            emit_rust_tail_fn_expr(g, body, tt)
        }
        TypedExprKind::Match { scrutinee, cases } => {
            emit_rust_tail_match_expr(g, scrutinee, cases, tt)
        }
        _ => {
            let es = rust_expr(g, expr)?;
            let es = if let Some(rt) = &tt.ret_ty {
                crate::rust_poly::rust_coerce(g, &es, &expr.ty, rt)?
            } else {
                es
            };
            g.ctx.line(&format!("return {es};"));
            Ok(())
        }
    }
}

fn emit_rust_tail_match_expr(
    g: &mut RustGen<'_>,
    scrutinee: &TypedExpr,
    cases: &[TypedMatchCaseExpr],
    tt: &RustTailTarget,
) -> Result<(), String> {
    let sc = rust_expr(g, scrutinee)?;
    let needs_guards = cases
        .iter()
        .any(|c| pattern_needs_guards(g.ctx.cp, &c.pattern));
    if !needs_guards {
        g.ctx.line(&format!("match ({sc}) {{"));
        g.ctx.indent();
        let mut has_wildcard = false;
        for c in cases {
            has_wildcard |= is_catch_all(&c.pattern);
            g.ctx.register_pattern_aliases(&c.pattern);
            let pat = rust_pattern(g, &c.pattern)?;
            g.ctx.line(&format!("{pat} => {{"));
            g.ctx.indent();
            emit_rust_tail_fn_expr(g, &c.body, tt)?;
            g.ctx.dedent();
            g.ctx.line("}");
        }
        if !has_wildcard {
            g.ctx.line("_ => unreachable!(),");
        }
        g.ctx.dedent();
        g.ctx.line("}");
        return Ok(());
    }
    let sc_var = g.ctx.fresh_tmp("_mt");
    let done_lbl = g.ctx.fresh_tmp("'_mt");
    g.ctx.line(&format!("let {sc_var} = {sc};"));
    g.ctx.line(&format!("{done_lbl}: {{"));
    g.ctx.indent();
    for c in cases {
        g.ctx.register_pattern_aliases(&c.pattern);
        emit_rust_pattern_guard(g, &sc_var, &c.pattern, &mut |g_inner| {
            emit_rust_tail_fn_expr(g_inner, &c.body, tt)?;
            g_inner.ctx.line(&format!("break {done_lbl};"));
            Ok(())
        })?;
    }
    g.ctx.dedent();
    g.ctx.line("}");
    Ok(())
}

fn emit_rust_int_domain_step(
    g: &mut RustGen<'_>,
    dom: &BinderDomain<'_>,
    cand_var: &str,
    opens: &mut Vec<String>,
) -> Result<Option<usize>, String> {
    match dom {
        BinderDomain::IntRange {
            lo,
            lo_inc,
            hi,
            hi_inc,
        } => {
            let lo_s = rust_expr(g, lo)?;
            let start_s = if *lo_inc {
                lo_s
            } else {
                format!("(({lo_s}) + DafnyInt::S(1))")
            };
            let hi_s = rust_expr(g, hi)?;
            let hi_var = g.ctx.fresh_tmp("_hi");
            let first_var = g.ctx.fresh_tmp("_f");
            let cmp = if *hi_inc { "<=" } else { "<" };
            opens.push(format!(
                "let {hi_var}: DafnyInt = {hi_s}; let mut {cand_var}: DafnyInt = {start_s}; let mut {first_var} = true; loop {{ if {first_var} {{ {first_var} = false; }} else {{ {cand_var} += DafnyInt::S(1); }} if !({cand_var} {cmp} {hi_var}) {{ break; }}"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntFrom { lo, lo_inc } => {
            let lo_s = rust_expr(g, lo)?;
            let start_s = if *lo_inc {
                lo_s
            } else {
                format!("(({lo_s}) + DafnyInt::S(1))")
            };
            let first_var = g.ctx.fresh_tmp("_f");
            opens.push(format!(
                "let mut {cand_var}: DafnyInt = {start_s}; let mut {first_var} = true; loop {{ if {first_var} {{ {first_var} = false; }} else {{ {cand_var} += DafnyInt::S(1); }}"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntUpTo { hi, hi_inc } => {
            let hi_s = rust_expr(g, hi)?;
            let end_s = if *hi_inc {
                hi_s
            } else {
                format!("(({hi_s}) - DafnyInt::S(1))")
            };
            let first_var = g.ctx.fresh_tmp("_f");
            opens.push(format!(
                "let mut {cand_var}: DafnyInt = {end_s}; let mut {first_var} = true; loop {{ if {first_var} {{ {first_var} = false; }} else {{ {cand_var} -= DafnyInt::S(1); }}"
            ));
            Ok(Some(1))
        }
        BinderDomain::IntUnbounded => {
            let step_var = g.ctx.fresh_tmp("_step");
            opens.push(format!(
                "let mut {step_var}: i64 = 0; let mut {cand_var} = DafnyInt::S(0); loop {{ if {step_var} > 0 {{ {cand_var} = DafnyInt::S(if ({step_var} & 1) == 0 {{ -({step_var} >> 1) }} else {{ ({step_var} + 1) >> 1 }}); }} {step_var} += 1;"
            ));
            Ok(Some(1))
        }
        _ => Ok(None),
    }
}

fn emit_rust_domain_collection_step(
    g: &mut RustGen<'_>,
    at: Span,
    coll: &TypedExpr,
    cand_var: &str,
    bty: &Ty,
    opens: &mut Vec<String>,
) -> Result<Option<usize>, String> {
    let elem_ty = crate::rust_poly::domain_collection_elem_ty(g.ctx.cp, &coll.ty);
    if let Some(elem_ty) = &elem_ty {
        g.ctx.check_elements(at, elem_ty, bty);
    }
    let cs = rust_expr(g, coll)?;
    let needs_filter = elem_ty.as_ref().is_some_and(|et| {
        crate::rust_poly::domain_needs_guard_or_coerce(g.ctx.cp, &g.ctx, et, bty)
    });
    let loop_var = if needs_filter {
        g.ctx.fresh_tmp("_rcand")
    } else {
        cand_var.to_owned()
    };
    let added = match g.ctx.cp.unwrap_ty(&coll.ty) {
        Ty::Set(_) | Ty::ISet(_) | Ty::Seq(_) => {
            opens.push(format!("for {loop_var} in ({cs}) {{"));
            1
        }
        Ty::MultiSet(_) => {
            let cnt = g.ctx.fresh_tmp("_cnt");
            opens.push(format!(
                "for ({loop_var}, {cnt}) in ({cs}).0 {{ if {cnt} > DafnyInt::S(0) {{"
            ));
            2
        }
        Ty::Map(_, _) | Ty::IMap(_, _) => {
            opens.push(format!("for ({loop_var}, _) in ({cs}) {{"));
            1
        }
        _ => return Ok(None),
    };
    if needs_filter && let Some(et) = elem_ty {
        let cond =
            crate::rust_poly::rust_is_type_expr(g, &format!("{loop_var}.clone()"), &et, bty)?;
        opens.push(format!("if !({cond}) {{ continue; }}"));
        let coerced = crate::rust_poly::rust_coerce(g, &loop_var, &et, bty)?;
        opens.push(format!("let {cand_var} = {coerced};"));
    }
    Ok(Some(added))
}

fn emit_rust_domain_step(
    g: &mut RustGen<'_>,
    at: Span,
    dom: &BinderDomain<'_>,
    cand_var: &str,
    bty: &Ty,
    opens: &mut Vec<String>,
) -> Result<Option<usize>, String> {
    match dom {
        BinderDomain::Collection(coll) => {
            emit_rust_domain_collection_step(g, at, coll, cand_var, bty, opens)
        }
        BinderDomain::Subsets { superset, .. } => {
            let operation = "<i>EmitSubSetBoundedPool</i>";
            g.ctx
                .refuse_operation_at(origin_of(g.ctx.cp, superset), operation);
            opens.push("{".to_owned());
            Ok(Some(1))
        }
        BinderDomain::IntRange { .. } => emit_rust_int_domain_step(g, dom, cand_var, opens),
        BinderDomain::IntFrom { .. } | BinderDomain::IntUpTo { .. } => {
            g.ctx.refuse_operation(Pass::First, "<i>EmitNull</i>");
            emit_rust_int_domain_step(g, dom, cand_var, opens)
        }
        BinderDomain::IntUnbounded => {
            let operation = "<i>EmitWiggleWaggleBoundedPool</i>";
            g.ctx.refuse_operation(Pass::First, operation);
            emit_rust_int_domain_step(g, dom, cand_var, opens)
        }
        BinderDomain::Exact(value) => {
            let vs = rust_expr(g, value)?;
            opens.push(format!("for {cand_var} in [{vs}] {{"));
            Ok(Some(1))
        }
        BinderDomain::Bool => {
            opens.push(format!("for {cand_var} in [false, true] {{"));
            Ok(Some(1))
        }
        BinderDomain::Char => {
            let operation = "<i>EmitCharBoundedPool</i>";
            g.ctx.refuse_operation(Pass::First, operation);
            opens.push("{".to_owned());
            Ok(Some(1))
        }
        BinderDomain::BitVec(w) => {
            let lim = g.ctx.fresh_tmp("_bv_lim");
            let first_var = g.ctx.fresh_tmp("_f");
            opens.push(format!(
                "let {lim} = DafnyInt::pow2({w}); let mut {cand_var} = DafnyInt::S(0); let mut {first_var} = true; loop {{ if {first_var} {{ {first_var} = false; }} else {{ {cand_var} += DafnyInt::S(1); }} if !({cand_var} < {lim}) {{ break; }}"
            ));
            Ok(Some(1))
        }
        BinderDomain::NullaryDatatype(dt_id) => {
            let dt_name = g.ctx.ty_name(*dt_id);
            let is_co = g
                .ctx
                .cp
                .datatypes
                .get(dt_id)
                .is_some_and(|dt| dt.is_codatatype);
            let items: Vec<String> = g.ctx.cp.datatypes.get(dt_id).map_or_default(|dt| {
                dt.ctors
                    .iter()
                    .filter(|c| !c.is_ghost)
                    .map(|c| {
                        let cn = sanitize_ident(&c.name, RUST_RESERVED);
                        if is_co {
                            format!("{dt_name}::eager({dt_name}Repr::{cn})")
                        } else {
                            format!("{dt_name}::{cn}")
                        }
                    })
                    .collect()
            });
            if items.is_empty() {
                let def = rust_default(g, bty)?;
                let ty_s = rust_ty(g.ctx.cp, &g.ctx, bty);
                opens.push(format!(
                    "for {cand_var} in [{{ let _v: {ty_s} = {def}; _v }}] {{"
                ));
            } else {
                opens.push(format!("for {cand_var} in [{}] {{", items.join(", ")));
            }
            Ok(Some(1))
        }
    }
}

const RUST_SEARCH: SearchSyntax = SearchSyntax {
    start: "for $l in (0..).map(|n| 5_u64 << n) {",
    count: "let mut $c = $l;",
    check: "if $c == 0 { break; } $c -= 1;",
};

type RustDomainBodyFn<'a> = dyn FnMut(&mut RustGen<'_>, &[String]) -> Result<String, String> + 'a;

fn emit_rust_domain_loops(
    g: &mut RustGen<'_>,
    // The locations of the variables in Dafny's messages, or one location for all.
    locations: &[Span],
    binders: &[(LocalId, String, Ty)],
    init_conjuncts: Vec<&TypedExpr>,
    assign_existing: bool,
    inner_body: &mut RustDomainBodyFn<'_>,
) -> Result<Option<String>, String> {
    let extra = binders_type_constraints(g.ctx.cp, binders)?;
    let mut rem = init_conjuncts;
    rem.extend(extra.iter());
    let mut opens: Vec<String> = Vec::new();
    let limit = (assign_existing && search_needs_limit(g.ctx.cp, binders, &rem, &extra))
        .then(|| SearchLimit::start(g.ctx.fresh_tmp("_limit"), &RUST_SEARCH, &mut opens));
    let mut closes = usize::from(limit.is_some());

    if limit.is_some() {
        g.ctx.refuse_feature("`for` loops");
        SearchLimit::order_conjuncts(&mut rem, &extra);
    }

    for (idx, (bid, bname, bty)) in binders.iter().enumerate() {
        let unbound: HashSet<LocalId> = binders[idx..].iter().map(|(id, _, _)| *id).collect();
        let Some((dom, next_rem)) =
            extract_binder_domain(&rem, *bid, bty, &unbound, g.ctx.cp, assign_existing)
        else {
            return Ok(None);
        };
        let later_unbound: HashSet<LocalId> =
            binders[idx + 1..].iter().map(|(id, _, _)| *id).collect();
        let cand_var = if assign_existing {
            g.ctx.fresh_tmp("_cand")
        } else {
            bname.clone()
        };
        let loop_start = opens.len();
        let at = locations.get(idx).or_else(|| locations.first());
        let at = at.copied().unwrap_or_else(|| g.ctx.at.get());
        let Some(added) = emit_rust_domain_step(g, at, &dom, &cand_var, bty, &mut opens)? else {
            return Ok(None);
        };
        closes += added;
        if assign_existing {
            opens.push(format!("{bname} = {cand_var}.clone();"));
        }
        let (mut early, mut later) = split_binder_guards(next_rem, &extra, &later_unbound);
        if let Some(limit) = &limit {
            let (types, others) = split_type_guards(early, &extra);
            for e in types {
                opens.push(format!("if !({}) {{ continue; }}", rust_expr(g, e)?));
            }
            limit.count(&g.ctx.fresh_tmp("_count"), loop_start, &mut opens);
            early = others;
        }
        if idx + 1 < binders.len() {
            for e in early {
                opens.push(format!("if !({}) {{ continue; }}", rust_expr(g, e)?));
            }
        } else {
            later.extend(early);
        }
        rem = later;
    }

    let guard_parts: Vec<String> = rem
        .iter()
        .map(|e| Ok(format!("({})", rust_expr(g, e)?)))
        .collect::<Result<_, String>>()?;
    let inner = inner_body(g, &guard_parts)?;
    let close_str = "} ".repeat(closes);
    Ok(Some(format!("{} {inner} {close_str}", opens.join(" "))))
}

fn rust_let_expr(
    g: &mut RustGen<'_>,
    is_such_that: bool,
    vars: &[VarDeclHir],
    rhs: &[TypedExpr],
    body: &TypedExpr,
) -> Result<String, String> {
    if !is_such_that {
        let mut stmts = String::from("{ ");
        for (v, r) in exec_let_bindings(vars, rhs) {
            let vn = g.ctx.local_name(v);
            let rs = rust_expr(g, r)?;
            let rs = crate::rust_poly::rust_coerce(g, &rs, &r.ty, &v.ty)?;
            let _ = write!(stmts, "let {vn} = {rs}; ");
        }
        let bs = rust_expr(g, body)?;
        let _ = write!(stmts, "{bs} }}");
        return Ok(stmts);
    }
    let exec_vars: Vec<(LocalId, String, Ty)> = vars
        .iter()
        .filter(|v| !v.is_ghost)
        .map(|v| (v.id, g.ctx.local_name(v), v.ty.clone()))
        .collect();
    let mut decls = String::from("{ ");
    for (_, name, ty) in &exec_vars {
        let rty = rust_ty(g.ctx.cp, &g.ctx, ty);
        let def = rust_default(g, ty)?;
        let _ = write!(decls, "let mut {name}: {rty} = {def}; ");
    }
    if let Some(pred) = rhs.first()
        && !exec_vars.is_empty()
    {
        let mut conjs = Vec::new();
        collect_conjuncts(pred, &mut conjs);
        let lbl = g.ctx.fresh_tmp("'_st");
        let locations: Vec<Span> = (vars.iter())
            .filter(|v| !v.is_ghost)
            .map(|v| keyword(v.span, &v.name))
            .collect();
        let Some(loops) =
            emit_rust_domain_loops(g, &locations, &exec_vars, conjs, true, &mut |_g, rem| {
                if rem.is_empty() {
                    Ok(format!("break {lbl};"))
                } else {
                    Ok(format!("if {} {{ break {lbl}; }}", rem.join(" && ")))
                }
            })?
        else {
            return Err(
                "executable let-such-that (`:|`) with unbounded domain is not supported in Rust codegen"
                    .to_owned(),
            );
        };
        let _ = write!(decls, "{lbl}: {{ {loops} }} ");
    }
    let bs = rust_expr(g, body)?;
    let _ = write!(decls, "{bs} }}");
    Ok(decls)
}

fn rust_comprehension(
    g: &mut RustGen<'_>,
    span: Span,
    kind: CompKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: Option<&TypedExpr>,
    map_val: Option<&TypedExpr>,
) -> Result<String, String> {
    if matches!(kind, CompKind::Iset | CompKind::Imap) {
        return Err("infinite comprehension is not supported in Rust codegen".to_owned());
    }
    let exec_binders: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, g.ctx.local_name(b), b.ty.clone()))
        .collect();
    let is_map = matches!(kind, CompKind::Map);
    let empty = if is_map {
        "BTreeMap::new()"
    } else {
        "BTreeSet::new()"
    };
    if exec_binders.is_empty() {
        return Ok(empty.to_owned());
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
    // Dafny gives the location of the first variable for a map.
    let locations = match binders {
        [first, ..] if is_map => [keyword(first.span, &first.name)],
        _ => [keyword(span, "set")],
    };
    let Some(loops) =
        emit_rust_domain_loops(g, &locations, &exec_binders, conjs, false, &mut |g, rem| {
            let item_push = if is_map {
                let k = match term {
                    Some(t) => rust_expr(g, t)?,
                    None => binder_key(),
                };
                let v = match map_val {
                    Some(e) => rust_expr(g, e)?,
                    None => "Default::default()".to_owned(),
                };
                format!("_acc.insert({k}, {v});")
            } else {
                let elem = match term {
                    Some(t) => rust_expr(g, t)?,
                    None => binder_key(),
                };
                format!("_acc.insert({elem});")
            };
            Ok(wrap_rust_rem_guard(rem, &item_push))
        })?
    else {
        return Err("unbounded set/map comprehension is not supported in Rust codegen".to_owned());
    };
    Ok(format!("{{ let mut _acc = {empty}; {loops} _acc }}"))
}

fn rust_quantifier(
    g: &mut RustGen<'_>,
    span: Span,
    (kind, binders): (QuantKind, &[VarDeclHir]),
    range: Option<&TypedExpr>,
    body: &TypedExpr,
) -> Result<String, String> {
    let exec_binders: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, g.ctx.local_name(b), b.ty.clone()))
        .collect();
    if exec_binders.is_empty() {
        return rust_expr(g, body);
    }
    if let Some(coll) = empty_collection_quantifier(kind, binders, range, body) {
        let cs = rust_expr(g, coll)?;
        return match g.ctx.cp.unwrap_ty(&coll.ty) {
            Ty::MultiSet(_) => Ok(format!("({cs}.len() == DafnyInt::S(0))")),
            _ => Ok(format!("{cs}.is_empty()")),
        };
    }
    let fallback = match kind {
        QuantKind::Forall => "true",
        QuantKind::Exists => "false",
    };
    let (conjs, check_expr) = quantifier_domain_parts(kind, range, body);
    let lbl = g.ctx.fresh_tmp("'_q");
    let res_var = g.ctx.fresh_tmp("_qr");
    let word = match kind {
        QuantKind::Forall => "forall",
        QuantKind::Exists => "exists",
    };
    let locations = [keyword(span, word)];
    let Some(loops) =
        emit_rust_domain_loops(g, &locations, &exec_binders, conjs, false, &mut |g, rem| {
            let mut parts = rem.to_vec();
            match (kind, check_expr) {
                (QuantKind::Forall, Some(b)) => {
                    let bs = rust_expr(g, b)?;
                    if parts.is_empty() {
                        Ok(format!("if !({bs}) {{ {res_var} = false; break {lbl}; }}"))
                    } else {
                        Ok(format!(
                            "if ({}) && !({bs}) {{ {res_var} = false; break {lbl}; }}",
                            parts.join(" && ")
                        ))
                    }
                }
                (QuantKind::Exists, ce) => {
                    if let Some(b) = ce {
                        parts.push(format!("({})", rust_expr(g, b)?));
                    }
                    if parts.is_empty() {
                        Ok(format!("{res_var} = true; break {lbl};"))
                    } else {
                        Ok(format!(
                            "if {} {{ {res_var} = true; break {lbl}; }}",
                            parts.join(" && ")
                        ))
                    }
                }
                _ => Ok(String::new()),
            }
        })?
    else {
        return Err("unbounded quantifier expression is not supported in Rust codegen".to_owned());
    };
    Ok(format!(
        "{{ let mut {res_var} = {fallback}; {lbl}: {{ {loops} }} {res_var} }}"
    ))
}

/// Brings the integer `expr_s` into the range of the bit-vector type `ty`.
fn rust_mask_bv(expr_s: &str, ty: &Ty, cp: &CompiledProgram<'_>) -> String {
    if let Ty::BitVec(w) = cp.unwrap_ty(ty) {
        format!("({expr_s}).bv({w})")
    } else {
        expr_s.to_owned()
    }
}

pub(crate) fn rust_tp_default_args(
    g: &mut RustGen<'_>,
    tps: &[bayleaf_resolve::hir::TypeParamHir],
    type_args: &[Ty],
) -> Result<Vec<String>, String> {
    tps.iter()
        .enumerate()
        .filter(|(_, tp)| tp.is_auto_init)
        .map(|(idx, _)| {
            type_args.get(idx).map_or_else(
                || Ok("Default::default()".to_owned()),
                |ta| rust_default(g, ta),
            )
        })
        .collect()
}

pub(crate) fn fmt_type_params_decl(
    tps: &[bayleaf_resolve::hir::TypeParamHir],
    bounds: &str,
) -> String {
    if tps.is_empty() {
        return String::new();
    }
    let ps: Vec<String> = tps
        .iter()
        .map(|tp| format!("{}{bounds}", sanitize_ident(&tp.name, RUST_RESERVED)))
        .collect();
    format!("<{}>", ps.join(", "))
}

pub(crate) fn fmt_type_params_use(tps: &[bayleaf_resolve::hir::TypeParamHir]) -> String {
    if tps.is_empty() {
        return String::new();
    }
    let ps: Vec<String> = tps
        .iter()
        .map(|tp| sanitize_ident(&tp.name, RUST_RESERVED))
        .collect();
    format!("<{}>", ps.join(", "))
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

pub(crate) fn has_unused_dt_type_param(cp: &CompiledProgram<'_>, dt: &DatatypeHir) -> bool {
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
        Ty::Bool
        | Ty::Int
        | Ty::Nat
        | Ty::BitVec(_)
        | Ty::Ordinal
        | Ty::Real
        | Ty::Fp32
        | Ty::Fp64
        | Ty::Char
        | Ty::Object { .. } => true,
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

fn turbofish_suffix_force(g: &RustGen<'_>, expected_arity: usize, type_args: &[Ty]) -> String {
    if expected_arity == 0 || type_args.len() != expected_arity {
        return String::new();
    }
    let ps: Vec<String> = type_args
        .iter()
        .map(|t| {
            if ty_safe_for_turbofish(g.ctx.cp, t, &g.in_scope_type_params) {
                rust_ty(g.ctx.cp, &g.ctx, t)
            } else {
                "DafnyInt".to_owned()
            }
        })
        .collect();
    format!("::<{}>", ps.join(", "))
}

pub(crate) fn turbofish_suffix(g: &RustGen<'_>, expected_arity: usize, type_args: &[Ty]) -> String {
    if expected_arity == 0
        || type_args.len() != expected_arity
        || !type_args
            .iter()
            .all(|t| ty_safe_for_turbofish(g.ctx.cp, t, &g.in_scope_type_params))
    {
        return String::new();
    }
    let ps: Vec<String> = type_args
        .iter()
        .map(|t| rust_ty(g.ctx.cp, &g.ctx, t))
        .collect();
    format!("::<{}>", ps.join(", "))
}

fn emit_rust_such_that_multi(
    g: &mut RustGen<'_>,
    vars: &[(LocalId, String, Ty)],
    pred: &TypedExpr,
) -> Result<(), String> {
    let mut conjs = Vec::new();
    collect_conjuncts(pred, &mut conjs);
    let lbl = g.ctx.fresh_tmp("'_st");
    let Some(loops) = emit_rust_domain_loops(g, &[], vars, conjs, true, &mut |_g, rem| {
        if rem.is_empty() {
            Ok(format!("break {lbl};"))
        } else {
            Ok(format!("if {} {{ break {lbl}; }}", rem.join(" && ")))
        }
    })?
    else {
        return Err(
            "executable assign-such-that (`:|`) with unbounded domain is not supported in Rust codegen"
                .to_owned(),
        );
    };
    g.ctx.line(&format!("{lbl}: {{ {loops} }}"));
    Ok(())
}

fn rust_fn_value_sig(
    ctx: &CodegenCtx<'_>,
    f: &FunctionHir,
    expr_ty: &Ty,
) -> (Vec<String>, Vec<String>, String) {
    if let Ty::Arrow {
        params: ap,
        ret: ar,
        ..
    } = ctx.cp.unwrap_ty(expr_ty)
    {
        let non_ghost_ap: Vec<&Ty> = ap.iter().filter(|t| !matches!(t, Ty::Ghost(_))).collect();
        let ptys = non_ghost_ap
            .iter()
            .map(|t| rust_ty(ctx.cp, ctx, t))
            .collect();
        let pbinds = non_ghost_ap
            .iter()
            .enumerate()
            .map(|(i, t)| format!("_p{i}: {}", rust_ty(ctx.cp, ctx, t)))
            .collect();
        (ptys, pbinds, rust_ty(ctx.cp, ctx, ar))
    } else {
        let mut ptys = Vec::new();
        let mut pbinds = Vec::new();
        for p in &f.params {
            if !p.is_ghost {
                let t = rust_ty(ctx.cp, ctx, &p.ty);
                pbinds.push(format!("_p{}: {t}", ptys.len()));
                ptys.push(t);
            }
        }
        (ptys, pbinds, rust_ty(ctx.cp, ctx, &f.return_ty))
    }
}

fn rust_fn_value(
    g: &mut RustGen<'_>,
    f: &FunctionHir,
    expr_ty: &Ty,
    receiver: Option<&TypedExpr>,
    type_args: &[Ty],
    mut cargs: Vec<String>,
) -> Result<String, String> {
    let fname = g.ctx.fn_name(f.id);
    let (ptys, pbinds, rty) = rust_fn_value_sig(&g.ctx, f, expr_ty);
    let arg_names: Vec<String> = (0..ptys.len()).map(|i| format!("_p{i}")).collect();
    cargs.extend(arg_names);
    let targs = turbofish_suffix(g, f.type_params.len(), type_args);
    let sig = format!("dyn Fn({}) -> {rty}", ptys.join(", "));
    let pbinds_s = pbinds.join(", ");
    if let Some(oid) = f.enclosing_datatype
        && !f.is_static
        && g.ctx.cp.newtypes.contains_key(&oid)
    {
        let rs = match receiver {
            Some(r) => rust_expr(g, r)?,
            None => g
                .this_override
                .clone()
                .unwrap_or_else(|| "_this.clone()".to_owned()),
        };
        let mut all_args = vec!["_r.clone()".to_owned()];
        all_args.extend(cargs);
        Ok(format!(
            "{{ let _r = ({rs}).clone(); DafnyFn::<{sig}>::new(Rc::new(move |{pbinds_s}| {}::{fname}{targs}({}))) }}",
            g.ctx.ty_name(oid),
            all_args.join(", ")
        ))
    } else if !f.is_static
        && let Some(recv) = receiver
    {
        let fn_ctx = FnValueCtx {
            fname: &fname,
            targs: &targs,
            sig: &sig,
            pbinds_s: &pbinds_s,
        };
        rust_fn_value_recv(g, f, recv, &fn_ctx, cargs)
    } else if !f.is_static && f.enclosing_datatype.is_some() {
        if g.impl_kind == ImplKind::Class {
            let mut all_args = vec!["_r.clone()".to_owned()];
            all_args.extend(cargs);
            Ok(format!(
                "{{ let _r = _dafny_this.clone(); DafnyFn::<{sig}>::new(Rc::new(move |{pbinds_s}| Self::{fname}{targs}({}))) }}",
                all_args.join(", ")
            ))
        } else {
            Ok(format!(
                "{{ let _r = {}.clone(); DafnyFn::<{sig}>::new(Rc::new(move |{pbinds_s}| _r.{fname}{targs}({}))) }}",
                g.self_name(),
                cargs.join(", ")
            ))
        }
    } else if let Some(oid) = f.enclosing_datatype {
        let mut fn_pat_pairs: Vec<(&Ty, &Ty)> = Vec::new();
        if let Ty::Arrow {
            params: ap,
            ret: ar,
            ..
        } = g.ctx.cp.unwrap_ty(expr_ty)
        {
            fn_pat_pairs.push((&f.return_ty, ar));
            let exec_fps: Vec<&VarDeclHir> = f.params.iter().filter(|p| !p.is_ghost).collect();
            for (fp, a) in exec_fps
                .iter()
                .zip(ap.iter().filter(|t| !matches!(t, Ty::Ghost(_))))
            {
                fn_pat_pairs.push((&fp.ty, a));
            }
        }
        let enc_targs =
            crate::rust_poly::format_enclosing_turbofish(g, oid, receiver, &fn_pat_pairs);
        Ok(format!(
            "DafnyFn::<{sig}>::new(Rc::new(move |{pbinds_s}| {}{enc_targs}::{fname}{targs}({})))",
            g.ctx.ty_name(oid),
            cargs.join(", ")
        ))
    } else {
        Ok(format!(
            "DafnyFn::<{sig}>::new(Rc::new(move |{pbinds_s}| {fname}{targs}({})))",
            cargs.join(", ")
        ))
    }
}

/// The name of the copy of `self` in a closure.
const CLOSURE_SELF: &str = "_dafny_self";

impl RustGen<'_> {
    /// The variable that holds `this` in the methods of a datatype or a trait.
    fn self_name(&self) -> &'static str {
        if (self.this_override.as_deref()).is_some_and(|t| t.starts_with(CLOSURE_SELF)) {
            CLOSURE_SELF
        } else {
            "self"
        }
    }

    /// Copies `this` for a closure, which can live longer than the call that makes it. Returns the
    /// statement that makes the copy and the value of `this_override` to restore.
    fn capture_this(&mut self) -> Option<(String, Option<String>)> {
        if self.impl_kind == ImplKind::Class && !self.this_is_trait() {
            let stmt = "let _dafny_this = _dafny_this.clone();".to_owned();
            return Some((stmt, self.this_override.clone()));
        }
        let this = self.this_override.clone()?;
        let var = this.strip_suffix(".clone()")?;
        let copy = if var == "self" { CLOSURE_SELF } else { var };
        let prev = self.this_override.replace(format!("{copy}.clone()"));
        Some((format!("let {copy} = {this};"), prev))
    }
}

struct FnValueCtx<'a> {
    fname: &'a str,
    targs: &'a str,
    sig: &'a str,
    pbinds_s: &'a str,
}

fn rust_fn_value_recv(
    g: &mut RustGen<'_>,
    f: &FunctionHir,
    recv: &TypedExpr,
    ctx: &FnValueCtx<'_>,
    cargs: Vec<String>,
) -> Result<String, String> {
    let FnValueCtx {
        fname,
        targs,
        sig,
        pbinds_s,
    } = *ctx;
    let is_dt = f
        .enclosing_datatype
        .is_some_and(|oid| g.ctx.cp.datatypes.contains_key(&oid))
        || matches!(
            g.ctx.cp.unwrap_ty(&recv.ty),
            Ty::Datatype { .. } | Ty::Trait { .. }
        );
    if is_dt {
        if matches!(recv.kind, TypedExprKind::This) && g.impl_kind == ImplKind::Datatype {
            return Ok(format!(
                "{{ let _r = {}.clone(); DafnyFn::<{sig}>::new(Rc::new(move |{pbinds_s}| _r.{fname}{targs}({}))) }}",
                g.self_name(),
                cargs.join(", ")
            ));
        }
        let rs = rust_expr(g, recv)?;
        return Ok(format!(
            "{{ let _r = ({rs}).clone(); DafnyFn::<{sig}>::new(Rc::new(move |{pbinds_s}| _r.{fname}{targs}({}))) }}",
            cargs.join(", ")
        ));
    }
    let rs = rust_expr(g, recv)?;
    let mut all_args = vec!["_r.clone()".to_owned()];
    all_args.extend(cargs);
    if let Some(cid) = class_owner_id(g.ctx.cp, f.enclosing_datatype, &recv.ty) {
        let enc_targs = crate::rust_poly::format_enclosing_turbofish(g, cid, Some(recv), &[]);
        Ok(format!(
            "{{ let _r = ({rs}).clone(); DafnyFn::<{sig}>::new(Rc::new(move |{pbinds_s}| {}{enc_targs}::{fname}{targs}({}))) }}",
            g.ctx.ty_name(cid),
            all_args.join(", ")
        ))
    } else if g.impl_kind == ImplKind::Class {
        Ok(format!(
            "{{ let _r = ({rs}).clone(); DafnyFn::<{sig}>::new(Rc::new(move |{pbinds_s}| Self::{fname}{targs}({}))) }}",
            all_args.join(", ")
        ))
    } else {
        Err("cannot resolve class target for function value".to_owned())
    }
}

struct MethodCallTarget<'a> {
    mname: &'a str,
    targs: &'a str,
    is_static: bool,
    owner_id: Option<DefId>,
    receiver: Option<&'a TypedExpr>,
    pat_pairs: &'a [(&'a Ty, &'a Ty)],
}

fn format_method_call_expr(
    g: &mut RustGen<'_>,
    target: &MethodCallTarget<'_>,
    compiled_args: Vec<String>,
) -> Result<String, String> {
    let MethodCallTarget {
        mname,
        targs,
        is_static,
        owner_id,
        receiver,
        pat_pairs,
    } = *target;
    if let Some(oid) = owner_id
        && !is_static
        && g.ctx.cp.newtypes.contains_key(&oid)
    {
        let oname = g.ctx.ty_name(oid);
        let recv_s = match receiver {
            Some(r) => rust_expr(g, r)?,
            None => g
                .this_override
                .clone()
                .unwrap_or_else(|| "_this.clone()".to_owned()),
        };
        let mut all_args = vec![recv_s];
        all_args.extend(compiled_args);
        return Ok(format!("{oname}::{mname}{targs}({})", all_args.join(", ")));
    }
    if !is_static && let Some(recv) = receiver {
        let is_dt = owner_id.is_some_and(|oid| g.ctx.cp.datatypes.contains_key(&oid))
            || matches!(
                g.ctx.cp.unwrap_ty(&recv.ty),
                Ty::Datatype { .. } | Ty::Trait { .. }
            );
        if is_dt {
            if matches!(recv.kind, TypedExprKind::This) && g.impl_kind == ImplKind::Datatype {
                return Ok(format!(
                    "{}.{mname}{targs}({})",
                    g.self_name(),
                    compiled_args.join(", ")
                ));
            }
            let recv_var = g.ctx.fresh_tmp("_recv");
            let r_s = rust_expr(g, recv)?;
            g.ctx.line(&format!("let {recv_var} = {r_s};"));
            let mut arg_vars = Vec::with_capacity(compiled_args.len());
            for (i, a_s) in compiled_args.iter().enumerate() {
                let av = g.ctx.fresh_tmp(&format!("_arg_{i}"));
                g.ctx.line(&format!("let {av} = {a_s};"));
                arg_vars.push(av);
            }
            return Ok(format!(
                "{recv_var}.{mname}{targs}({})",
                arg_vars.join(", ")
            ));
        }
        let recv_var = g.ctx.fresh_tmp("_recv");
        let r_s = rust_expr(g, recv)?;
        g.ctx.line(&format!("let {recv_var} = {r_s};"));
        let mut full_args = vec![recv_var];
        for (i, a_s) in compiled_args.iter().enumerate() {
            let av = g.ctx.fresh_tmp(&format!("_arg_{i}"));
            g.ctx.line(&format!("let {av} = {a_s};"));
            full_args.push(av);
        }
        if let Some(cid) = class_owner_id(g.ctx.cp, owner_id, &recv.ty) {
            let oname = g.ctx.ty_name(cid);
            Ok(format!("{oname}::{mname}{targs}({})", full_args.join(", ")))
        } else if matches!(recv.kind, TypedExprKind::This) && g.impl_kind == ImplKind::Class {
            Ok(format!("Self::{mname}{targs}({})", full_args.join(", ")))
        } else {
            Err("cannot resolve class target for instance method call".to_owned())
        }
    } else if !is_static && owner_id.is_some() {
        if g.impl_kind == ImplKind::Class {
            let mut full_args = vec!["_dafny_this.clone()".to_owned()];
            full_args.extend(compiled_args);
            Ok(format!("Self::{mname}{targs}({})", full_args.join(", ")))
        } else {
            Ok(format!(
                "{}.{mname}{targs}({})",
                g.self_name(),
                compiled_args.join(", ")
            ))
        }
    } else if let Some(oid) = owner_id {
        let oname = g.ctx.ty_name(oid);
        let enc_targs = crate::rust_poly::format_enclosing_turbofish(g, oid, receiver, pat_pairs);
        Ok(format!(
            "{oname}{enc_targs}::{mname}{targs}({})",
            compiled_args.join(", ")
        ))
    } else {
        Ok(format!("{mname}{targs}({})", compiled_args.join(", ")))
    }
}

fn rust_int_lit(s: &str) -> String {
    let clean: String = s.chars().filter(|&c| c != '_').collect();
    let hex = (clean.strip_prefix("0x")).or_else(|| clean.strip_prefix("0X"));
    let small = hex.map_or_else(
        || clean.parse::<i64>().ok(),
        |h| i64::from_str_radix(h, 16).ok(),
    );
    match (small, hex) {
        (Some(v), _) => format!("DafnyInt::S({v})"),
        (None, Some(h)) => format!("DafnyInt::hex(\"{h}\")"),
        (None, None) => format!("DafnyInt::dec(\"{clean}\")"),
    }
}

fn wrap_rust_rem_guard(rem: &[String], stmt_s: &str) -> String {
    if rem.is_empty() {
        stmt_s.to_owned()
    } else {
        format!("if {} {{ {stmt_s} }}", rem.join(" && "))
    }
}

fn emit_rust_forall_index_assign(
    g: &mut RustGen<'_>,
    locations: &[Span],
    binder_info: &[(LocalId, String, Ty)],
    conjs: Vec<&TypedExpr>,
    receiver: &TypedExpr,
    indices: &[TypedExpr],
    rhs_e: &TypedExpr,
) -> Result<(), String> {
    let fa = g.ctx.fresh_tmp("_fa");
    let is_md = indices.len() >= 2
        || matches!(
            g.ctx.cp.unwrap_ty(&receiver.ty),
            Ty::Array { dims, .. } if *dims >= 2
        );
    let Some(loops) = emit_rust_domain_loops(
        g,
        locations,
        binder_info,
        conjs,
        false,
        &mut |g, rem| {
            let rs = rust_expr(g, receiver)?;
            let idx_expr = if is_md {
                let mut idxs_s = Vec::with_capacity(indices.len());
                for ix in indices {
                    idxs_s.push(rust_expr(g, ix)?);
                }
                format!(
                    "{{ let _r_fa = ({rs}).clone(); let _idx_fa = _r_fa.borrow().index(&[{}]); _idx_fa }}",
                    idxs_s.join(", ")
                )
            } else {
                match indices.first() {
                    None => "0_usize".to_owned(),
                    Some(i) => format!(
                        "usize::try_from({}).expect(\"array index\")",
                        rust_expr(g, i)?
                    ),
                }
            };
            let vs = rust_expr(g, rhs_e)?;
            let push = format!("{fa}.push((({rs}).clone(), {idx_expr}, {vs}));");
            Ok(wrap_rust_rem_guard(rem, &push))
        },
    )?
    else {
        return Err("unbounded `forall` statement is not supported in Rust codegen".to_owned());
    };
    g.ctx.line(&format!("let mut {fa} = Vec::new();"));
    g.ctx.line(&loops);
    if is_md {
        g.ctx.line(&format!(
            "for (_r, _i, _v) in {fa} {{ _r.borrow_mut().data[_i] = _v; }}"
        ));
    } else {
        g.ctx.line(&format!(
            "for (_r, _i, _v) in {fa} {{ _r.borrow_mut()[_i] = _v; }}"
        ));
    }
    Ok(())
}

fn emit_rust_forall(
    g: &mut RustGen<'_>,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &[TypedStmt],
    all_returns: &[VarDeclHir],
) -> Result<(), String> {
    let binder_info: Vec<(LocalId, String, Ty)> = binders
        .iter()
        .map(|b| (b.id, g.ctx.local_name(b), b.ty.clone()))
        .collect();
    let mut conjs = Vec::new();
    let location = range.map(|r| match (&r.kind, origin_of(g.ctx.cp, r)) {
        (TypedExprKind::Binary { op: BinOp::In, .. }, at) => keyword(at, "in"),
        (_, at) => at,
    });
    let locations: Vec<Span> = location.into_iter().collect();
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
            } => {
                let fa = g.ctx.fresh_tmp("_fa");
                let Some(loops) = emit_rust_domain_loops(
                    g,
                    &locations,
                    &binder_info,
                    conjs,
                    false,
                    &mut |g, rem| {
                        let rs = rust_expr(g, receiver)?;
                        let vs = rust_expr(g, rhs_e)?;
                        let push = format!("{fa}.push((({rs}).clone(), {vs}));");
                        Ok(wrap_rust_rem_guard(rem, &push))
                    },
                )?
                else {
                    return Err(
                        "unbounded `forall` statement is not supported in Rust codegen".to_owned(),
                    );
                };
                let f_ident = sanitize_ident(field, RUST_RESERVED);
                g.ctx.line(&format!("let mut {fa} = Vec::new();"));
                g.ctx.line(&loops);
                g.ctx.line(&format!(
                    "for (_r, _v) in {fa} {{ _r.borrow_mut().{f_ident} = _v; }}"
                ));
                return Ok(());
            }
            TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                return emit_rust_forall_index_assign(
                    g,
                    &locations,
                    &binder_info,
                    conjs,
                    receiver,
                    indices,
                    rhs_e,
                );
            }
            TypedAssignLhs::Local(..) => {}
        }
    }
    let Some(loops) =
        emit_rust_domain_loops(g, &locations, &binder_info, conjs, false, &mut |g, rem| {
            let saved = std::mem::replace(&mut g.ctx.writer, CodeWriter::new("    ", 256));
            let res = emit_method_stmt_seq(g, body, all_returns, false);
            let body_writer = std::mem::replace(&mut g.ctx.writer, saved);
            res?;
            let body_s = body_writer.finish();
            Ok(wrap_rust_rem_guard(rem, body_s.trim()))
        })?
    else {
        return Err("unbounded `forall` statement is not supported in Rust codegen".to_owned());
    };
    g.ctx.line(&loops);
    Ok(())
}
