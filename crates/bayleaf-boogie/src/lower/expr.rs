use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::BuildHasher;
use std::rc::Rc;

use bayleaf_core::Span;
use bayleaf_resolve::{
    DefId, LocalId, MapMemberKind, NEXT_STMT_PROOF, Ty, TypedAssignLhs, TypedAssignRhs, TypedExpr,
    TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use bayleaf_syntax::{ArrowKind, BinOp, CompKind, FunctionKind, QuantKind, UnOp};

use super::reads::holds_by_form;
use crate::ir::ast::{BBinOp, BUnOp, BoogieDecl, BoogieExpr, BoogieSort, RevealCmd};
use crate::lower::goals::{Goal, precondition_parts, push_goal, split_goal};
use crate::lower::loop_measure::{MeasureStep, measure_at_most, measure_decreases};
use crate::lower::reads::ReadsFrame;
use crate::lower::stmt::FrameTarget;
use crate::lower::{LowerCtx, type_param_mapping};

pub(crate) fn array_index_field(indices: &[BoogieExpr]) -> BoogieExpr {
    let mut iter = indices.iter();
    let Some(first) = iter.next() else {
        return BoogieExpr::app("IndexField", vec![BoogieExpr::int(0)]);
    };
    let mut acc = BoogieExpr::app("IndexField", vec![first.clone()]);
    for idx in iter {
        acc = BoogieExpr::app("MultiIndexField", vec![acc, idx.clone()]);
    }
    acc
}

pub(crate) fn array_dim_length_fn(dims: usize, dim: usize) -> String {
    if dims <= 1 {
        "_System.array.Length".to_owned()
    } else {
        format!("_System.array{dims}.Length{dim}")
    }
}

pub(super) fn array_index_error(dimensions: usize, dimension: usize) -> String {
    if dimensions > 1 {
        format!("index {dimension} out of range")
    } else {
        "index out of range".to_owned()
    }
}

fn normalize_real_lit(raw: &str) -> String {
    let cleaned: String = raw.chars().filter(|&c| c != '_').collect();
    let (sign, rest) = cleaned
        .strip_prefix('-')
        .map_or(("", cleaned.as_str()), |s| ("-", s));
    let (mantissa, exp) = if let Some((m, e)) = rest.split_once(['e', 'E']) {
        let parsed = e.parse::<isize>().unwrap_or(0);
        if parsed.unsigned_abs() > 4096 {
            return "0.0".to_owned();
        }
        (m, parsed)
    } else {
        (rest, 0_isize)
    };
    expand_real_decimal(sign, mantissa, exp)
}

fn expand_real_decimal(sign: &str, mantissa: &str, exp: isize) -> String {
    let (int_raw, frac_raw) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let int_p: String = int_raw.chars().filter(char::is_ascii_digit).collect();
    let frac_p: String = frac_raw.chars().filter(char::is_ascii_digit).collect();
    let digits = format!("{int_p}{frac_p}");
    if digits.is_empty() || digits.bytes().all(|b| b == b'0') {
        return "0.0".to_owned();
    }
    let int_len = isize::try_from(int_p.len()).unwrap_or(0);
    let pos = int_len + exp;
    let body = if pos <= 0 {
        let zeros = "0".repeat((-pos).unsigned_abs());
        format!("0.{zeros}{digits}")
    } else {
        let upos = pos.unsigned_abs();
        if upos >= digits.len() {
            let zeros = "0".repeat(upos - digits.len());
            let int_part = format!("{digits}{zeros}");
            let trimmed = int_part.trim_start_matches('0');
            let int_clean = if trimmed.is_empty() { "0" } else { trimmed };
            format!("{int_clean}.0")
        } else {
            let hi = digits.get(..upos).unwrap_or("0");
            let trimmed = hi.trim_start_matches('0');
            let hi_clean = if trimmed.is_empty() { "0" } else { trimmed };
            let lo = digits.get(upos..).unwrap_or("0");
            let lo_nonempty = if lo.is_empty() { "0" } else { lo };
            format!("{hi_clean}.{lo_nonempty}")
        }
    };
    format!("{sign}{body}")
}

fn pow10_real(ctx: &mut LowerCtx<'_>, exp: usize) -> BoogieExpr {
    let mut cur = BoogieExpr::RealLit("10.0".to_owned());
    let mut acc: Option<BoogieExpr> = None;
    let mut rem = exp;
    while rem > 0 {
        if rem & 1 == 1 {
            acc = Some(acc.map_or_else(
                || cur.clone(),
                |prev| BoogieExpr::bin(BBinOp::Mul, prev, cur.clone()),
            ));
        }
        rem >>= 1;
        if rem > 0 {
            let tmp = ctx.fresh_var("rpow");
            let tv = BoogieExpr::var(&tmp);
            cur = BoogieExpr::Let(
                vec![(tmp, cur)],
                Box::new(BoogieExpr::bin(BBinOp::Mul, tv.clone(), tv)),
            );
        }
    }
    acc.unwrap_or_else(|| BoogieExpr::RealLit("1.0".to_owned()))
}

fn lower_real_lit(ctx: &mut LowerCtx<'_>, raw: &str) -> BoogieExpr {
    let cleaned: String = raw.chars().filter(|&c| c != '_').collect();
    let (sign, rest) = cleaned
        .strip_prefix('-')
        .map_or(("", cleaned.as_str()), |s| ("-", s));
    if let Some((mantissa, e)) = rest.split_once(['e', 'E'])
        && let Ok(parsed) = e.parse::<isize>()
        && parsed.unsigned_abs() > 4096
    {
        let base_str = expand_real_decimal(sign, mantissa, 0);
        if base_str == "0.0" {
            return BoogieExpr::RealLit(base_str);
        }
        let base = BoogieExpr::RealLit(base_str);
        let scale = pow10_real(ctx, parsed.unsigned_abs());
        let op = if parsed >= 0 {
            BBinOp::Mul
        } else {
            BBinOp::RealDiv
        };
        return BoogieExpr::bin(op, base, scale);
    }
    BoogieExpr::RealLit(normalize_real_lit(raw))
}

fn normalize_int_lit(raw: &str) -> String {
    let cleaned: String = raw.chars().filter(|&c| c != '_').collect();
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        let mut digits: Vec<u8> = vec![0];
        let mut any_digit = false;
        for ch in hex.chars() {
            let Some(d) = ch.to_digit(16) else {
                continue;
            };
            any_digit = true;
            let mut carry = d;
            for slot in &mut digits {
                let val = u32::from(*slot) * 16 + carry;
                *slot = (val % 10) as u8;
                carry = val / 10;
            }
            while carry > 0 {
                digits.push((carry % 10) as u8);
                carry /= 10;
            }
        }
        if !any_digit {
            return "0".to_owned();
        }
        return digits.iter().rev().map(|d| char::from(b'0' + *d)).collect();
    }
    if cleaned.is_empty() {
        "0".to_owned()
    } else {
        cleaned
    }
}

fn one_fuel() -> BoogieExpr {
    BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")])
}

fn two_fuel() -> BoogieExpr {
    BoogieExpr::app("$LS", vec![one_fuel()])
}

fn char_from_int(code: u32) -> BoogieExpr {
    BoogieExpr::app("char#FromInt", vec![BoogieExpr::int(i64::from(code))])
}

fn boxed_char(code: u32) -> BoogieExpr {
    BoogieExpr::app("Box_Char", vec![char_from_int(code)])
}

fn lit_char(code: u32) -> BoogieExpr {
    BoogieExpr::app("LitChar", vec![char_from_int(code)])
}

fn char_lit_code(opts: &bayleaf_core::DafnyOptions, s: &str, raw_unit: Option<u16>) -> u32 {
    if opts.unicode_char {
        s.chars().next().map_or(0_u32, u32::from)
    } else {
        raw_unit.map_or_else(
            || s.encode_utf16().next().map_or(0_u32, u32::from),
            u32::from,
        )
    }
}

/// `0 <= i < len`
pub(crate) fn index_in_range(i: BoogieExpr, len: BoogieExpr) -> BoogieExpr {
    BoogieExpr::and(
        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), i.clone()),
        BoogieExpr::bin(BBinOp::Lt, i, len),
    )
}

fn apply_or_var(name: impl Into<String>, args: Vec<BoogieExpr>) -> BoogieExpr {
    if args.is_empty() {
        BoogieExpr::var(name)
    } else {
        BoogieExpr::app(name, args)
    }
}

fn param_vars(params: &[(String, BoogieSort)]) -> Vec<BoogieExpr> {
    params.iter().map(|(n, _)| BoogieExpr::var(n)).collect()
}

fn declare_lifted_guard(
    ctx: &mut LowerCtx<'_>,
    name: &str,
    params: &[(String, BoogieSort)],
    uses: &[String],
) {
    ctx.decls.push(if params.is_empty() {
        BoogieDecl::Const {
            name: name.to_owned(),
            sort: BoogieSort::Bool,
            unique: false,
            uses: uses.to_vec(),
        }
    } else {
        BoogieDecl::Function {
            name: name.to_owned(),
            params: params.to_vec(),
            ret: BoogieSort::Bool,
            body: None,
            uses: uses.to_vec(),
        }
    });
}

/// Declares `symbol#canCall` with the axiom that it gives `#canCall` for the calls in `body`. The
/// place that uses the lifted `symbol` does not show these calls.
fn emit_lifted_can_call(
    ctx: &mut LowerCtx<'_>,
    symbol: &str,
    params: &[(String, BoogieSort)],
    bound: &[(String, BoogieSort)],
    triggers: Vec<Vec<BoogieExpr>>,
    body: &BoogieExpr,
    uses: Vec<String>,
) {
    let Some(can_calls) = ctx.can_call.lifted_assumption(body) else {
        return;
    };
    let name = format!("{symbol}#canCall");
    declare_lifted_guard(ctx, &name, params, &uses);
    let mut triggers = triggers;
    if !bound.is_empty() {
        let app = (!params.is_empty()).then(|| apply_or_var(symbol.to_owned(), param_vars(params)));
        for calls in ctx.can_call.call_triggers(bound, body) {
            let trigger = app.iter().cloned().chain(calls).collect();
            if !triggers.contains(&trigger) {
                triggers.push(trigger);
            }
        }
    }
    ctx.can_call.insert(symbol, name.clone(), 0);
    let fact = BoogieExpr::implies(apply_or_var(name, param_vars(params)), can_calls);
    let qvars = [params, bound].concat();
    ctx.decls.push(BoogieDecl::Axiom {
        expr: if qvars.is_empty() {
            fact
        } else {
            BoogieExpr::forall(qvars, triggers, None, fact)
        },
        uses,
    });
}

/// The name of a lifted symbol from its application.
fn lifted_name(app: &BoogieExpr) -> &str {
    match app {
        BoogieExpr::App(name, _) | BoogieExpr::Var(name) => name,
        _ => "",
    }
}

/// Declares an otherwise unconstrained constant of the sort of `ty`.
fn fresh_const(ctx: &mut LowerCtx<'_>, prefix: &str, ty: &Ty) -> BoogieExpr {
    let name = ctx.fresh_var(prefix);
    let sort = ctx.sort_of_ty(ty);
    ctx.decls.push(BoogieDecl::Const {
        name: name.clone(),
        sort,
        unique: false,
        uses: vec![name.clone()],
    });
    BoogieExpr::var(name)
}

fn labeled_heap(ctx: &LowerCtx<'_>, at_label: Option<&str>) -> BoogieExpr {
    at_label
        .and_then(|l| ctx.label_heaps.get(l))
        .map_or_else(|| ctx.old_heap.clone(), BoogieExpr::var)
}

pub(super) fn is_allocated_ref(heap: &BoogieExpr, r: BoogieExpr) -> BoogieExpr {
    BoogieExpr::app(
        "Unbox_Bool",
        vec![BoogieExpr::app(
            "read",
            vec![heap.clone(), r, BoogieExpr::var("alloc")],
        )],
    )
}

fn declare_seq_const(ctx: &mut LowerCtx<'_>, cname: &str, len: usize) -> BoogieExpr {
    let cvar = BoogieExpr::var(cname);
    ctx.decls.push(BoogieDecl::Const {
        name: cname.to_owned(),
        sort: BoogieSort::Seq,
        unique: false,
        uses: vec![cname.to_owned()],
    });
    let len_i64 = i64::try_from(len).unwrap_or(i64::MAX);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(
            BoogieExpr::app("Seq#Length", vec![cvar.clone()]),
            BoogieExpr::int(len_i64),
        ),
        uses: vec![cname.to_owned()],
    });
    cvar
}

fn emit_seq_index_axiom(
    ctx: &mut LowerCtx<'_>,
    cname: &str,
    cvar: &BoogieExpr,
    boxed: &[BoogieExpr],
) {
    let idx_var = BoogieExpr::var("$i");
    let seq_idx = BoogieExpr::app("Seq#Index", vec![cvar.clone(), idx_var.clone()]);
    let len_i64 = i64::try_from(boxed.len()).unwrap_or(i64::MAX);
    let in_bounds = index_in_range(idx_var.clone(), BoogieExpr::int(len_i64));
    let tree = build_boxed_ite_tree(&idx_var, boxed, 0, boxed.len());
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("$i".to_owned(), BoogieSort::Int)],
            vec![vec![seq_idx.clone()]],
            None,
            BoogieExpr::implies(in_bounds, BoogieExpr::eq(seq_idx, tree)),
        ),
        uses: vec![cname.to_owned()],
    });
}

/// `Seq#Contains` over the distinct elements, identified by `keys`.
fn emit_seq_contains_axiom<K: PartialEq>(
    ctx: &mut LowerCtx<'_>,
    cname: &str,
    cvar: &BoogieExpr,
    keys: &[K],
    boxed: &[BoogieExpr],
) {
    let xv = BoogieExpr::var("$x");
    let contains = BoogieExpr::app("Seq#Contains", vec![cvar.clone(), xv.clone()]);
    let disj = keys
        .iter()
        .zip(boxed)
        .enumerate()
        .filter(|(i, (k, _))| !keys.iter().take(*i).any(|seen| seen == *k))
        .map(|(_, (_, b))| BoogieExpr::eq(xv.clone(), b.clone()))
        .reduce(BoogieExpr::or)
        .unwrap_or(BoogieExpr::BoolLit(false));
    ctx.decls.push(BoogieDecl::GatedAxiom {
        expr: BoogieExpr::forall(
            vec![("$x".to_owned(), BoogieSort::Box)],
            vec![vec![contains.clone()]],
            None,
            BoogieExpr::bin(BBinOp::Equiv, contains, disj),
        ),
        gate: "Seq#Contains".to_owned(),
        uses: vec![cname.to_owned()],
    });
}

fn lower_string_lit(ctx: &mut LowerCtx<'_>, s: &str, raw_units: Option<&[u16]>) -> BoogieExpr {
    let codes = string_lit_codes(ctx.opts, s, raw_units);
    if codes.len() <= 1 {
        let mut acc = BoogieExpr::app("Seq#Empty", Vec::new());
        for code in codes {
            acc = BoogieExpr::app("Seq#Build", vec![acc, boxed_char(code)]);
        }
        return BoogieExpr::app("LitSeq", vec![acc]);
    }
    if let Some(existing) = ctx.string_lits.get(&codes) {
        return BoogieExpr::app("LitSeq", vec![BoogieExpr::var(existing)]);
    }
    if !ctx.string_lit_id_fn_emitted {
        ctx.string_lit_id_fn_emitted = true;
        ctx.decls.push(BoogieDecl::Function {
            name: "$StrLit#Id".to_owned(),
            params: vec![("s".to_owned(), BoogieSort::Seq)],
            ret: BoogieSort::Int,
            body: None,
            uses: vec!["$StrLit#Id".to_owned()],
        });
    }
    let id = ctx.string_lits.len();
    let cname = format!("$StrLit#{id}");
    let cvar = declare_seq_const(ctx, &cname, codes.len());
    let id_i64 = i64::try_from(id).unwrap_or(i64::MAX);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(
            BoogieExpr::app("$StrLit#Id", vec![cvar.clone()]),
            BoogieExpr::int(id_i64),
        ),
        uses: vec![cname.clone()],
    });
    let boxed: Vec<BoogieExpr> = codes.iter().copied().map(boxed_char).collect();
    emit_seq_index_axiom(ctx, &cname, &cvar, &boxed);
    if codes.len() <= 64 {
        emit_seq_contains_axiom(ctx, &cname, &cvar, &codes, &boxed);
    }
    ctx.string_lits.insert(codes, cname);
    BoogieExpr::app("LitSeq", vec![cvar])
}

fn string_lit_codes(
    opts: &bayleaf_core::DafnyOptions,
    s: &str,
    raw_units: Option<&[u16]>,
) -> Vec<u32> {
    if opts.unicode_char {
        s.chars().map(u32::from).collect()
    } else {
        raw_units.map_or_else(
            || s.encode_utf16().map(u32::from).collect(),
            |units| units.iter().copied().map(u32::from).collect(),
        )
    }
}

fn build_boxed_ite_tree(
    idx_var: &BoogieExpr,
    boxed: &[BoogieExpr],
    lo: usize,
    hi: usize,
) -> BoogieExpr {
    if lo + 1 == hi {
        return boxed[lo].clone();
    }
    let mid = lo + (hi - lo) / 2;
    let cond = BoogieExpr::bin(
        BBinOp::Lt,
        idx_var.clone(),
        BoogieExpr::int(i64::try_from(mid).unwrap_or(i64::MAX)),
    );
    let left = build_boxed_ite_tree(idx_var, boxed, lo, mid);
    let right = build_boxed_ite_tree(idx_var, boxed, mid, hi);
    BoogieExpr::Ite(Box::new(cond), Box::new(left), Box::new(right))
}

fn try_ground_seq_elem(
    ctx: &mut LowerCtx<'_>,
    e: &TypedExpr,
) -> Option<(super::SeqLitKey, BoogieExpr)> {
    use super::SeqLitKey;
    let (key, val) = match &e.kind {
        TypedExprKind::BoolLit(b) => (SeqLitKey::Bool(*b), BoogieExpr::BoolLit(*b)),
        TypedExprKind::IntLit(s) => {
            let norm = normalize_int_lit(s);
            if let Ty::BitVec(w) = e.ty.unwrap_newtype_and_subset_base()
                && *w > 0
            {
                (SeqLitKey::Bv(norm.clone(), *w), BoogieExpr::BvLit(norm, *w))
            } else {
                (
                    SeqLitKey::Int(norm.clone()),
                    BoogieExpr::app("LitInt", vec![BoogieExpr::IntLit(norm)]),
                )
            }
        }
        TypedExprKind::RealLit(s) => {
            if matches!(e.ty.unwrap_newtype_and_subset_base(), Ty::Fp32 | Ty::Fp64) {
                return None;
            }
            let norm = normalize_real_lit(s);
            let expr = lower_real_lit(ctx, s);
            if !matches!(expr, BoogieExpr::RealLit(_)) {
                return None;
            }
            (
                SeqLitKey::Real(norm),
                BoogieExpr::app("LitReal", vec![expr]),
            )
        }
        TypedExprKind::CharLit(s, raw_unit) => {
            let code = char_lit_code(ctx.opts, s, *raw_unit);
            (SeqLitKey::Char(code), lit_char(code))
        }
        TypedExprKind::StringLit(s, raw_units) => {
            let codes = string_lit_codes(ctx.opts, s, raw_units.as_deref());
            let expr = lower_string_lit(ctx, s, raw_units.as_deref());
            (SeqLitKey::Str(codes), expr)
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } if args.is_empty() => {
            let dt = ctx.datatypes_by_id.get(datatype).copied()?;
            let ctor = dt.ctors.get(*ctor_idx)?;
            if !ctor.params.is_empty() {
                return None;
            }
            let full_name = format!("{}.{}", dt.boogie_name, ctor.name);
            (
                SeqLitKey::NullaryCtor(full_name.clone()),
                BoogieExpr::app("LitDt", vec![BoogieExpr::var(full_name)]),
            )
        }
        _ => return None,
    };
    Some((key, ctx.box_expr(val, &e.ty)))
}

fn try_intern_seq_display(ctx: &mut LowerCtx<'_>, elems: &[TypedExpr]) -> Option<BoogieExpr> {
    if elems.len() < 3 {
        return None;
    }
    let mut keys = Vec::with_capacity(elems.len());
    let mut boxed = Vec::with_capacity(elems.len());
    for e in elems {
        let (k, b) = try_ground_seq_elem(ctx, e)?;
        keys.push(k);
        boxed.push(b);
    }
    if let Some(existing) = ctx.seq_lits.get(&keys) {
        return Some(BoogieExpr::app("LitSeq", vec![BoogieExpr::var(existing)]));
    }
    let id = ctx.seq_lits.len();
    let cname = format!("$SeqLit#{id}");
    let cvar = declare_seq_const(ctx, &cname, boxed.len());
    emit_seq_index_axiom(ctx, &cname, &cvar, &boxed);
    emit_seq_contains_axiom(ctx, &cname, &cvar, &keys, &boxed);
    let mut ms = BoogieExpr::app("MultiSet#Empty", Vec::new());
    for b in &boxed {
        ms = BoogieExpr::app("MultiSet#UnionOne", vec![ms, b.clone()]);
    }
    ctx.decls.push(BoogieDecl::GatedAxiom {
        expr: BoogieExpr::eq(BoogieExpr::app("MultiSet#FromSeq", vec![cvar.clone()]), ms),
        gate: "MultiSet#FromSeq".to_owned(),
        uses: vec![cname.clone()],
    });
    ctx.seq_lits.insert(keys, cname);
    Some(BoogieExpr::app("LitSeq", vec![cvar]))
}

fn effective_cast_from_ty<'a>(inner: &'a TypedExpr, lowered: &BoogieExpr) -> &'a Ty {
    if let TypedExprKind::Index { receiver, .. } = &inner.kind
        && let Ty::Seq(elem) = receiver.ty.unwrap_subset_base()
        && matches!(elem.unwrap_newtype_and_subset_base(), Ty::Char)
    {
        return elem.as_ref();
    }
    if matches!(
        lowered,
        BoogieExpr::App(name, _)
            if matches!(name.as_str(), "Unbox_Char" | "char#FromInt" | "LitChar")
    ) && !matches!(inner.ty.unwrap_newtype_and_subset_base(), Ty::Char)
    {
        return &Ty::Char;
    }
    &inner.ty
}

fn ordinal_offset(o: BoogieExpr) -> BoogieExpr {
    BoogieExpr::app("ORD#Offset", vec![o])
}

/// The number that the bit-vector `value` of width `w` represents. As in Dafny, an axiom gives its
/// range and its value: the solver finds the range of its own function only bit by bit.
fn nat_from_bv(ctx: &LowerCtx<'_>, value: BoogieExpr, w: u32) -> BoogieExpr {
    ctx.nat_from_bv_widths.borrow_mut().insert(w);
    BoogieExpr::app(format!("nat_from_bv{w}"), vec![value])
}

/// Declares the functions that [`nat_from_bv`] used.
pub(super) fn ensure_nat_from_bv_decls(ctx: &mut LowerCtx<'_>) {
    let widths = ctx.nat_from_bv_widths.take();
    for w in widths {
        let name = format!("nat_from_bv{w}");
        let var = BoogieExpr::var("b");
        let number = BoogieExpr::app(name.clone(), vec![var.clone()]);
        let is_natural = BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), number.clone());
        let limit = BoogieExpr::IntLit(power_of_two(w));
        let is_small = BoogieExpr::bin(BBinOp::Lt, number.clone(), limit);
        let is_value = BoogieExpr::eq(number.clone(), BoogieExpr::BvToInt(Box::new(var)));
        ctx.decls.push(BoogieDecl::Function {
            name: name.clone(),
            params: vec![("b".to_owned(), BoogieSort::BitVec(w))],
            ret: BoogieSort::Int,
            body: None,
            uses: vec![name.clone()],
        });
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("b".to_owned(), BoogieSort::BitVec(w))],
                vec![vec![number]],
                None,
                BoogieExpr::and(BoogieExpr::and(is_natural, is_small), is_value),
            ),
            uses: vec![name],
        });
    }
}

/// The decimal digits of 2 to the power of `exponent`.
fn power_of_two(exponent: u32) -> String {
    let mut digits = vec![1_u8];
    for _ in 0..exponent {
        let mut carry = 0;
        for digit in &mut digits {
            let double = *digit * 2 + carry;
            *digit = double % 10;
            carry = double / 10;
        }
        if carry > 0 {
            digits.push(carry);
        }
    }
    (digits.iter().rev())
        .map(|digit| char::from(b'0' + digit))
        .collect()
}

fn lower_fp_const(kind: bayleaf_resolve::FpKind, c: bayleaf_resolve::FpConst) -> BoogieExpr {
    match kind {
        bayleaf_resolve::FpKind::Fp32 => BoogieExpr::Fp32Lit(c.bits32()),
        bayleaf_resolve::FpKind::Fp64 => BoogieExpr::Fp64Lit(c.bits64()),
    }
}

fn wf_check_no_fp_eq(
    ctx: &LowerCtx<'_>,
    sp: Span,
    lhs_ty: &Ty,
    rhs_ty: &Ty,
    out: &mut Vec<WfItem>,
) {
    if ctx.in_ghost_wf {
        return;
    }
    let fp_name = ty_contains_fp_for_eq(ctx, lhs_ty, &mut HashSet::new()).or_else(|| {
        (rhs_ty != lhs_ty)
            .then(|| ty_contains_fp_for_eq(ctx, rhs_ty, &mut HashSet::new()))
            .flatten()
    });
    if let Some(fp_name) = fp_name {
        let msg = if let Ty::Datatype { name, .. } = lhs_ty.unwrap_subset_base() {
            format!(
                "equality comparison of datatype '{name}' containing {fp_name} is not supported in compiled code (use ghost context or compare elements individually)"
            )
        } else {
            format!(
                "equality comparison of {lhs_ty} is not supported in compiled code (use ghost context or compare elements individually)"
            )
        };
        out.push(WfItem::Assert(sp, msg, BoogieExpr::BoolLit(false)));
    }
}

fn ty_contains_fp_for_eq(
    ctx: &LowerCtx<'_>,
    ty: &Ty,
    visited: &mut HashSet<DefId>,
) -> Option<&'static str> {
    match ty {
        Ty::Fp32 => Some("fp32"),
        Ty::Fp64 => Some("fp64"),
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Ghost(t) => {
            ty_contains_fp_for_eq(ctx, t, visited)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_contains_fp_for_eq(ctx, k, visited)
            .or_else(|| ty_contains_fp_for_eq(ctx, v, visited)),
        Ty::Tuple(es) => es
            .iter()
            .find_map(|e| ty_contains_fp_for_eq(ctx, e, visited)),
        Ty::Subset { base, .. } | Ty::Newtype { base, .. } => {
            ty_contains_fp_for_eq(ctx, base, visited)
        }
        Ty::Datatype { id, args, .. } => {
            if let Some(fp) = args
                .iter()
                .find_map(|a| ty_contains_fp_for_eq(ctx, a, visited))
            {
                return Some(fp);
            }
            if !visited.insert(*id) {
                return None;
            }
            let dt = ctx.datatypes_by_id.get(id)?;
            for ctor in &dt.ctors {
                for p in &ctor.params {
                    if let Some(fp) = ty_contains_fp_for_eq(ctx, &p.ty, visited) {
                        return Some(fp);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn fp_prefix(ty: &Ty) -> Option<&'static str> {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Fp32 => Some("fp32"),
        Ty::Fp64 => Some("fp64"),
        _ => None,
    }
}

#[allow(clippy::too_many_lines)]
fn wf_fp_binary(
    sp: Span,
    op: BinOp,
    prefix: &str,
    ll: &BoogieExpr,
    lr: &BoogieExpr,
    in_ghost_wf: bool,
    out: &mut Vec<WfItem>,
) {
    let is_nan = |e: &BoogieExpr| BoogieExpr::app(format!("{prefix}_is_nan"), vec![e.clone()]);
    let is_inf = |e: &BoogieExpr| BoogieExpr::app(format!("{prefix}_is_infinite"), vec![e.clone()]);
    let is_pos = |e: &BoogieExpr| BoogieExpr::app(format!("{prefix}_is_positive"), vec![e.clone()]);
    let is_neg = |e: &BoogieExpr| BoogieExpr::app(format!("{prefix}_is_negative"), vec![e.clone()]);
    let is_zero = |e: &BoogieExpr| BoogieExpr::app(format!("{prefix}_is_zero"), vec![e.clone()]);
    let bind_pair = |body: BoogieExpr| {
        BoogieExpr::Let(
            vec![
                ("$fp_l".to_owned(), ll.clone()),
                ("$fp_r".to_owned(), lr.clone()),
            ],
            Box::new(body),
        )
    };
    let vl = BoogieExpr::var("$fp_l");
    let vr = BoogieExpr::var("$fp_r");
    match op {
        BinOp::Add => {
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} arithmetic requires that operands are not NaN"),
                BoogieExpr::not(is_nan(ll)),
            ));
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} arithmetic requires that operands are not NaN"),
                BoogieExpr::not(is_nan(lr)),
            ));
            out.push(WfItem::Assert(
                sp,
                format!(
                    "{prefix} addition has invalid operand combination (e.g., ∞+(-∞), ∞*0, 0/0, ∞/∞)"
                ),
                bind_pair(BoogieExpr::not(BoogieExpr::and(
                    BoogieExpr::and(is_inf(&vl), is_inf(&vr)),
                    BoogieExpr::bin(BBinOp::Neq, is_pos(&vl), is_pos(&vr)),
                ))),
            ));
        }
        BinOp::Sub => {
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} arithmetic requires that operands are not NaN"),
                BoogieExpr::not(is_nan(ll)),
            ));
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} arithmetic requires that operands are not NaN"),
                BoogieExpr::not(is_nan(lr)),
            ));
            out.push(WfItem::Assert(
                sp,
                format!(
                    "{prefix} subtraction has invalid operand combination (e.g., ∞+(-∞), ∞*0, 0/0, ∞/∞)"
                ),
                bind_pair(BoogieExpr::not(BoogieExpr::and(
                    BoogieExpr::and(is_inf(&vl), is_inf(&vr)),
                    BoogieExpr::bin(BBinOp::Eq, is_pos(&vl), is_pos(&vr)),
                ))),
            ));
        }
        BinOp::Mul => {
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} arithmetic requires that operands are not NaN"),
                BoogieExpr::not(is_nan(ll)),
            ));
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} arithmetic requires that operands are not NaN"),
                BoogieExpr::not(is_nan(lr)),
            ));
            out.push(WfItem::Assert(
                sp,
                format!(
                    "{prefix} multiplication has invalid operand combination (e.g., ∞+(-∞), ∞*0, 0/0, ∞/∞)"
                ),
                bind_pair(BoogieExpr::not(BoogieExpr::or(
                    BoogieExpr::and(is_inf(&vl), is_zero(&vr)),
                    BoogieExpr::and(is_inf(&vr), is_zero(&vl)),
                ))),
            ));
        }
        BinOp::Div => {
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} arithmetic requires that operands are not NaN"),
                BoogieExpr::not(is_nan(ll)),
            ));
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} arithmetic requires that operands are not NaN"),
                BoogieExpr::not(is_nan(lr)),
            ));
            out.push(WfItem::Assert(
                sp,
                format!(
                    "{prefix} division has invalid operand combination (e.g., ∞+(-∞), ∞*0, 0/0, ∞/∞)"
                ),
                bind_pair(BoogieExpr::not(BoogieExpr::or(
                    BoogieExpr::and(is_zero(&vl), is_zero(&vr)),
                    BoogieExpr::and(is_inf(&vl), is_inf(&vr)),
                ))),
            ));
            out.push(WfItem::Assert(
                sp,
                "possible division by zero".to_owned(),
                BoogieExpr::not(is_zero(lr)),
            ));
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} comparison requires that operands are not NaN"),
                BoogieExpr::not(is_nan(ll)),
            ));
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} comparison requires that operands are not NaN"),
                BoogieExpr::not(is_nan(lr)),
            ));
        }
        BinOp::Eq | BinOp::Neq if !in_ghost_wf => {
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} equality comparison requires that operands are not NaN"),
                BoogieExpr::not(is_nan(ll)),
            ));
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} equality comparison requires that operands are not NaN"),
                BoogieExpr::not(is_nan(lr)),
            ));
            out.push(WfItem::Assert(
                sp,
                format!(
                    "{prefix} equality comparison requires that signed zeros have the same sign"
                ),
                bind_pair(BoogieExpr::not(BoogieExpr::and(
                    BoogieExpr::and(is_zero(&vl), is_zero(&vr)),
                    BoogieExpr::bin(BBinOp::Neq, is_neg(&vl), is_neg(&vr)),
                ))),
            ));
        }
        _ => {}
    }
}

fn lower_cast_expr(ctx: &LowerCtx<'_>, li: BoogieExpr, from_ty: &Ty, to_ty: &Ty) -> BoogieExpr {
    match (
        from_ty.unwrap_newtype_and_subset_base(),
        to_ty.unwrap_newtype_and_subset_base(),
    ) {
        // ConvertExpression removes LitInt before converting an integer to a real.
        (Ty::Int | Ty::Nat | Ty::BitVec(0), Ty::Real) => {
            BoogieExpr::app("Real#FromInt", vec![unwrap_lit_int(li)])
        }
        (Ty::Real, Ty::Int | Ty::Nat) => BoogieExpr::app("Real#Floor", vec![li]),
        (Ty::Char, Ty::Int | Ty::Nat) => BoogieExpr::app("char#ToInt", vec![li]),
        (Ty::Char, Ty::Real) => BoogieExpr::app(
            "Real#FromInt",
            vec![BoogieExpr::app("char#ToInt", vec![li])],
        ),
        (Ty::Int | Ty::Nat | Ty::BitVec(0), Ty::Char) => BoogieExpr::app("char#FromInt", vec![li]),
        (Ty::BitVec(0), Ty::Int | Ty::Nat) => li,
        (Ty::BitVec(w), Ty::Int | Ty::Nat) => nat_from_bv(ctx, li, *w),
        (Ty::BitVec(w), Ty::Real) => {
            BoogieExpr::app("Real#FromInt", vec![nat_from_bv(ctx, li, *w)])
        }
        (Ty::Real, Ty::BitVec(w)) => {
            coerce_bv_width(BoogieExpr::app("Real#Floor", vec![li]), &Ty::Int, *w)
        }
        (Ty::BitVec(w), Ty::Char) => {
            let int_e = if *w > 32 {
                nat_from_bv(ctx, coerce_bv_width(li, from_ty, 32), 32)
            } else {
                nat_from_bv(ctx, li, *w)
            };
            BoogieExpr::app("char#FromInt", vec![int_e])
        }
        (Ty::Char, Ty::BitVec(w)) => {
            coerce_bv_width(BoogieExpr::app("char#ToInt", vec![li]), &Ty::Int, *w)
        }
        (Ty::Int | Ty::Nat | Ty::BitVec(_), Ty::BitVec(w)) => coerce_bv_width(li, from_ty, *w),
        (Ty::Real, Ty::Char) => BoogieExpr::app(
            "char#FromInt",
            vec![BoogieExpr::app("Real#Floor", vec![li])],
        ),
        (Ty::Int | Ty::Nat | Ty::BitVec(0), Ty::Ordinal) => {
            BoogieExpr::app("ORD#FromNat", vec![li])
        }
        (Ty::BitVec(w), Ty::Ordinal) => {
            BoogieExpr::app("ORD#FromNat", vec![nat_from_bv(ctx, li, *w)])
        }
        (Ty::Char, Ty::Ordinal) => {
            BoogieExpr::app("ORD#FromNat", vec![BoogieExpr::app("char#ToInt", vec![li])])
        }
        (Ty::Real, Ty::Ordinal) => {
            BoogieExpr::app("ORD#FromNat", vec![BoogieExpr::app("Real#Floor", vec![li])])
        }
        (Ty::Ordinal, Ty::Real) => BoogieExpr::app("Real#FromInt", vec![ordinal_offset(li)]),
        (Ty::Ordinal, Ty::Char) => BoogieExpr::app("char#FromInt", vec![ordinal_offset(li)]),
        (Ty::Ordinal, Ty::BitVec(w)) => coerce_bv_width(ordinal_offset(li), &Ty::Int, *w),
        (Ty::Fp32, Ty::Fp64) => BoogieExpr::app("fp32_to_fp64", vec![li]),
        (Ty::Fp64, Ty::Fp32) => BoogieExpr::app("fp64_to_fp32_RNE", vec![li]),
        (Ty::Fp32, Ty::Real) => BoogieExpr::Ite(
            Box::new(BoogieExpr::app("fp32_is_finite", vec![li.clone()])),
            Box::new(BoogieExpr::app("fp32_to_real", vec![li])),
            Box::new(BoogieExpr::RealLit("0.0".to_owned())),
        ),
        (Ty::Fp64, Ty::Real) => BoogieExpr::Ite(
            Box::new(BoogieExpr::app("fp64_is_finite", vec![li.clone()])),
            Box::new(BoogieExpr::app("fp64_to_real", vec![li])),
            Box::new(BoogieExpr::RealLit("0.0".to_owned())),
        ),
        (Ty::Fp32, Ty::Int | Ty::Nat) => BoogieExpr::app("fp32_to_int", vec![li]),
        (Ty::Fp64, Ty::Int | Ty::Nat) => BoogieExpr::app("fp64_to_int", vec![li]),
        (Ty::Real, Ty::Fp32) => BoogieExpr::app("real_to_fp32_RNE", vec![li]),
        (Ty::Real, Ty::Fp64) => BoogieExpr::app("real_to_fp64_RNE", vec![li]),
        (Ty::Int | Ty::Nat | Ty::BitVec(0), Ty::Fp32) => BoogieExpr::app(
            "real_to_fp32_RNE",
            vec![BoogieExpr::app("Real#FromInt", vec![unwrap_lit_int(li)])],
        ),
        (Ty::Int | Ty::Nat | Ty::BitVec(0), Ty::Fp64) => BoogieExpr::app(
            "real_to_fp64_RNE",
            vec![BoogieExpr::app("Real#FromInt", vec![unwrap_lit_int(li)])],
        ),
        _ => ctx.coerce_to_expected_sort(li, from_ty, to_ty),
    }
}

fn in_same_rec_scc(
    f: &bayleaf_resolve::FunctionHir,
    active: Option<(Option<usize>, DefId)>,
) -> bool {
    matches!(active, Some((scc, id)) if id == f.id || (scc.is_some() && scc == f.scc_id))
}

fn resolve_fn_prefix_and_fuel<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    f: &bayleaf_resolve::FunctionHir,
    prefix_k: Option<&TypedExpr>,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    full_args: &mut Vec<BoogieExpr>,
) -> bool {
    let in_def_other = ctx.def_rec_scc.is_some() && !in_same_rec_scc(f, ctx.def_rec_scc);
    let is_extreme = matches!(
        f.kind,
        bayleaf_syntax::FunctionKind::GreatestPredicate
            | bayleaf_syntax::FunctionKind::LeastPredicate
    );
    let implicit_prefix = if prefix_k.is_none() && is_extreme {
        if let Some((active_scc, active_id, ref k_val)) = ctx.prefix_pred_ctx
            && (f.id == active_id || (active_scc.is_some() && active_scc == f.scc_id))
        {
            Some(k_val.clone())
        } else if let Some((ref focal_ids, ref k_val)) = ctx.focal_body_preds
            && focal_ids.contains(&f.id)
        {
            Some(k_val.clone())
        } else {
            None
        }
    } else {
        None
    };
    let explicit_prefix = prefix_k.map(|ke| lower_expr(ctx, ke, env, fuel.cloned()));
    let prefix_k_val = explicit_prefix.or(implicit_prefix);
    let is_prefix_call = prefix_k_val.is_some();
    if is_prefix_call || f.is_recursive {
        let eff_fuel = match fuel {
            Some(active) if !in_def_other => active.clone(),
            _ => one_fuel(),
        };
        full_args.push(eff_fuel);
    }
    full_args.extend(prefix_k_val);
    is_prefix_call
}

fn push_fn_value_args<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    f: &bayleaf_resolve::FunctionHir,
    args: &[TypedExpr],
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    wrap_lit: bool,
    full_args: &mut Vec<BoogieExpr>,
) {
    for (i, a) in args.iter().enumerate() {
        let la = lower_expr(ctx, a, env, fuel.cloned());
        let coerced = if let Some(p) = f.params.get(i) {
            ctx.coerce_to_expected_sort(la, &a.ty, &p.ty)
        } else {
            la
        };
        let target_ty = f.params.get(i).map_or(&a.ty, |p| &p.ty);
        let ground_wrap = f.is_recursive
            && ctx.def_rec_scc.is_none()
            && !wrap_lit
            && !matches!(
                a.kind,
                TypedExprKind::BoolLit(_)
                    | TypedExprKind::IntLit(_)
                    | TypedExprKind::CharLit(..)
                    | TypedExprKind::RealLit(_)
                    | TypedExprKind::StringLit(..)
                    | TypedExprKind::SeqDisplay(_)
                    | TypedExprKind::SetDisplay { .. }
                    | TypedExprKind::MultiSetDisplay(_)
                    | TypedExprKind::DatatypeCtor { .. }
            )
            && is_lit_expr(ctx, a);
        let final_arg = if wrap_lit || ground_wrap {
            ctx.lit_wrap(coerced, target_ty)
        } else {
            coerced
        };
        full_args.push(final_arg);
    }
}

/// The receiver of a use of `c`, in the sort of `this`; `None` if `c` has no receiver.
fn lower_const_receiver<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    c: &bayleaf_resolve::ConstHir,
    receiver: Option<&TypedExpr>,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> Option<BoogieExpr> {
    let owner = c
        .enclosing_type
        .filter(|_| super::const_has_receiver(c))
        .and_then(|o| ctx.owner_self_ty(o))?;
    Some(match receiver {
        Some(r) => {
            let lr = lower_expr(ctx, r, env, fuel);
            ctx.coerce_to_expected_sort(lr, &r.ty, &owner)
        }
        None => ctx
            .cur_this
            .clone()
            .unwrap_or_else(|| BoogieExpr::var("this")),
    })
}

/// `K(recv) == init[this := recv]` for the use `e` of an opaque const that has parameters.
pub(crate) fn const_definition_at<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    e: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> Option<BoogieExpr> {
    let TypedExprKind::ConstRef(id, _, receiver, owner_args) = &e.kind else {
        return None;
    };
    let c = ctx.consts_by_id.get(id).copied()?;
    let init = c.init.as_ref().filter(|_| c.is_opaque)?;
    let this = lower_const_receiver(ctx, c, receiver.as_deref(), env, fuel);
    let tags = ctx.owner_tag_args(c.enclosing_type, c.is_static, owner_args);
    if this.is_none() && tags.is_empty() {
        return None;
    }
    let app = ctx.const_app(c, owner_args, this.clone());
    let prev_tags = ctx.active_type_param_tags.clone();
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    ctx.bind_owner_tags(c.enclosing_type, tags);
    if this.is_some() {
        ctx.cur_this_sort = c
            .enclosing_type
            .and_then(|o| ctx.owner_self_ty(o))
            .map(|ty| ctx.sort_of_ty(&ty));
        ctx.cur_this = this;
    }
    let body = lower_expr(ctx, init, &HashMap::new(), None);
    let body = ctx.coerce_to_expected_sort(body, &init.ty, &c.ty);
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
    ctx.active_type_param_tags = prev_tags;
    Some(BoogieExpr::eq(app, body))
}

fn lower_function_call<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let TypedExprKind::FunctionCall {
        at_label,
        func,
        owner_args,
        type_args,
        receiver,
        args,
        prefix_k,
    } = &expr.kind
    else {
        return BoogieExpr::int(0);
    };
    let Some(f) = ctx.functions_by_id.get(func).copied() else {
        return BoogieExpr::int(0);
    };
    if is_function_value_ref(f, type_args, &expr.ty, args) {
        let lrec = receiver
            .as_ref()
            .map(|rec| (lower_expr(ctx, rec, env, fuel.cloned()), &rec.ty));
        return lower_function_handle(ctx, f, owner_args, type_args, lrec);
    }
    if let Some((caller, result)) = ctx.checking_result
        && caller == *func
        && super::stmt::passes_own_parameters(
            receiver.as_deref(),
            args,
            f.this_param.iter().chain(&f.params).map(|p| p.id),
            f.this_param.is_some(),
        )
        && let Some(value) = env.get(&result)
    {
        return value.clone();
    }
    let wrap_lit =
        in_same_rec_scc(f, ctx.lit_unroll_scc) || (ctx.lit_unroll_all_rec && f.is_recursive);
    let is_twostate = crate::lower::decls::is_twostate_fn(f);
    let mut full_args = Vec::new();
    let is_prefix_call =
        resolve_fn_prefix_and_fuel(ctx, f, prefix_k.as_deref(), env, fuel, &mut full_args);
    let callee_name = if is_prefix_call {
        format!("{}#", f.boogie_name)
    } else {
        f.boogie_name.clone()
    };
    if is_twostate {
        full_args.push(labeled_heap(ctx, at_label.as_deref()));
    }
    if ctx.heap_funcs.contains(func) {
        full_args.push(ctx.cur_heap.clone());
    }
    full_args.extend(ctx.fn_tag_args(f, owner_args, type_args));
    if let Some(rec) = receiver
        && !f.is_static
        && let Some(ref tp) = f.this_param
    {
        let lrec = lower_expr(ctx, rec, env, fuel.cloned());
        let coerced = ctx.coerce_to_expected_sort(lrec, &rec.ty, &tp.ty);
        let final_arg = if wrap_lit {
            ctx.lit_wrap(coerced, &tp.ty)
        } else {
            coerced
        };
        full_args.push(final_arg);
    }
    push_fn_value_args(ctx, f, args, env, fuel, wrap_lit, &mut full_args);
    // Beta-reduce only a closed, transparent integer call. The separate
    // well-formedness walk still checks every argument, domain and descent
    // obligation. Keep the surrounding operator and assertion for the solver.
    if !is_prefix_call
        && receiver.is_none()
        && at_label.is_none()
        && type_args.is_empty()
        && owner_args.is_empty()
        && let Some(values) = full_args.get(usize::from(f.is_recursive)..)
        && let Some(value) = super::ground_integer::unfold(ctx, f, values)
    {
        return value;
    }
    let res = BoogieExpr::app(callee_name, full_args);
    ctx.coerce_to_expected_sort(res, &f.return_ty, &expr.ty)
}

fn lower_index_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    receiver: &TypedExpr,
    indices: &[TypedExpr],
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let rec_ty = receiver.ty.clone();
    let lr = lower_expr(ctx, receiver, env, fuel.cloned());
    let idx_expr = indices.first().map_or_else(
        || BoogieExpr::int(0),
        |i| lower_expr(ctx, i, env, fuel.cloned()),
    );
    match rec_ty.unwrap_newtype_and_subset_base() {
        Ty::Seq(elem_ty) => {
            let raw = BoogieExpr::app("Seq#Index", vec![lr, idx_expr]);
            ctx.unbox_expr(raw, elem_ty)
        }
        Ty::Map(k_ty, v_ty) | Ty::IMap(k_ty, v_ty) => {
            let elts = BoogieExpr::app("Map#Elements", vec![lr]);
            let raw = BoogieExpr::Select(Box::new(elts), Box::new(ctx.box_expr(idx_expr, k_ty)));
            ctx.unbox_expr(raw, v_ty)
        }
        Ty::MultiSet(k_ty) => {
            BoogieExpr::Select(Box::new(lr), Box::new(ctx.box_expr(idx_expr, k_ty)))
        }
        Ty::Array { elem, .. } => {
            let lowered_indices: Vec<BoogieExpr> = indices
                .iter()
                .map(|i| lower_expr(ctx, i, env, fuel.cloned()))
                .collect();
            let raw = BoogieExpr::app(
                "read",
                vec![
                    ctx.cur_heap.clone(),
                    lr,
                    array_index_field(&lowered_indices),
                ],
            );
            ctx.unbox_expr(raw, elem)
        }
        _ => BoogieExpr::int(0),
    }
}

/// Tuple variable name, element bindings, and the environment extended with them.
type LetTupleBinding<S> = (
    String,
    Vec<(String, BoogieExpr)>,
    HashMap<LocalId, BoogieExpr, S>,
);

/// Binds `vars` to the projections of a tuple variable.
fn bind_let_tuple<S: BuildHasher + Clone>(
    ctx: &LowerCtx<'_>,
    vars: &[VarDeclHir],
    env: &HashMap<LocalId, BoogieExpr, S>,
) -> LetTupleBinding<S> {
    let tup_name = format!("let_tup_{}", vars[0].id.0);
    let tup_expr = BoogieExpr::var(&tup_name);
    let mut inner_env = env.clone();
    let mut elem_binds = Vec::with_capacity(vars.len());
    for (idx, v) in vars.iter().enumerate() {
        let vname = format!("let_{}", v.id.0);
        let proj = BoogieExpr::app(
            format!("_System.Tuple{}._{idx}", vars.len()),
            vec![tup_expr.clone()],
        );
        let unboxed = ctx.unbox_expr(proj, &v.ty);
        elem_binds.push((vname.clone(), unboxed));
        inner_env.insert(v.id, BoogieExpr::var(vname));
    }
    (tup_name, elem_binds, inner_env)
}

fn lower_let_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    vars: &[VarDeclHir],
    rhs: &[TypedExpr],
    body: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    if vars.len() >= 2
        && rhs.len() == 1
        && let Some(r0) = rhs.first()
    {
        ctx.ensure_tuple_arity(vars.len());
        let lr = lower_expr(ctx, r0, env, fuel.clone());
        let (tup_name, elem_binds, inner_env) = bind_let_tuple(ctx, vars, env);
        let lbody = lower_expr(ctx, body, &inner_env, fuel);
        return BoogieExpr::Let(
            vec![(tup_name, lr)],
            Box::new(BoogieExpr::Let(elem_binds, Box::new(lbody))),
        );
    }
    let mut inner_env = env.clone();
    let mut binds = Vec::with_capacity(vars.len());
    for (idx, v) in vars.iter().enumerate() {
        let vname = format!("let_{}", v.id.0);
        if let Some(r) = rhs.get(idx) {
            let lr = lower_expr(ctx, r, env, fuel.clone());
            let coerced = ctx.coerce_to_expected_sort(lr, &r.ty, &v.ty);
            binds.push((vname.clone(), coerced));
            inner_env.insert(v.id, BoogieExpr::var(vname));
        } else {
            inner_env.insert(v.id, fresh_const(ctx, "let_missing", &v.ty));
        }
    }
    let lbody = lower_expr(ctx, body, &inner_env, fuel);
    if binds.is_empty() {
        lbody
    } else {
        BoogieExpr::Let(binds, Box::new(lbody))
    }
}

pub(crate) fn lower_triggers<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    triggers: &[Vec<TypedExpr>],
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> Vec<Vec<BoogieExpr>> {
    let mut lowered = Vec::with_capacity(triggers.len());
    for tg in triggers {
        let group: Vec<BoogieExpr> = tg
            .iter()
            .map(|t| strip_trigger_wrappers(lower_expr(ctx, t, env, fuel.cloned())))
            .collect();
        if !group.is_empty() {
            lowered.push(group);
        }
    }
    lowered
}

pub(super) fn lower_quantifier_domain<S: BuildHasher>(
    ctx: &mut LowerCtx<'_>,
    binders: &[VarDeclHir],
    q_env: &mut HashMap<LocalId, BoogieExpr, S>,
) -> (Vec<(String, BoogieSort)>, Option<BoogieExpr>) {
    let mut qvars = Vec::with_capacity(binders.len());
    let mut binder_constraints = Vec::new();
    for b in binders {
        let bname = format!("q_{}", b.id.0);
        // A generic body uses boxes, but the quantifier at a call ranges
        // over the actual argument type. Quantifying over arbitrary boxes
        // admits values the instantiated function can never receive.
        let actual = match &b.ty {
            Ty::TypeParam { id, .. } => ctx.active_type_param_tys.get(id),
            _ => None,
        };
        ctx.instantiated_binder |= actual.is_some();
        let ty = actual.unwrap_or(&b.ty);
        let bsort = ctx.sort_of_ty(ty);
        let bv = BoogieExpr::var(&bname);
        if let Some(tc) = ctx.type_constraint(&bv, ty) {
            binder_constraints.push(tc);
        }
        if let Some(ag) = LowerCtx::quant_binder_type_guard(&bv, ty) {
            binder_constraints.push(ag);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&bv, ty, &ctx.cur_heap)
        {
            binder_constraints.push(ac);
        }
        let value = if actual.is_some() {
            ctx.box_expr(bv, ty)
        } else {
            bv
        };
        q_env.insert(b.id, value);
        qvars.push((bname, bsort));
    }
    (
        qvars,
        binder_constraints.into_iter().reduce(BoogieExpr::and),
    )
}

fn lower_quantifier<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let TypedExprKind::Quantifier {
        kind,
        binders,
        range,
        body,
        triggers,
        ..
    } = &expr.kind
    else {
        return BoogieExpr::BoolLit(true);
    };
    let mut q_env = env.clone();
    let (qvars, binder_guard) = lower_quantifier_domain(ctx, binders, &mut q_env);
    let q_fuel = if ctx.def_rec_scc.is_none() && fuel.is_some() {
        Some(one_fuel())
    } else {
        fuel.cloned()
    };
    let mut full_body = lower_expr(ctx, body, &q_env, q_fuel.clone());
    if let Some(r) = range {
        let lr = lower_expr(ctx, r, &q_env, q_fuel.clone());
        full_body = match kind {
            QuantKind::Forall => BoogieExpr::implies(lr, full_body),
            QuantKind::Exists => BoogieExpr::and(lr, full_body),
        };
    }
    if let Some(guard) = binder_guard {
        full_body = match kind {
            QuantKind::Forall => BoogieExpr::implies(guard, full_body),
            QuantKind::Exists => BoogieExpr::and(guard, full_body),
        };
    }
    let l_triggers = lower_triggers(ctx, triggers, &q_env, q_fuel.as_ref());
    BoogieExpr::Quant {
        is_forall: *kind == QuantKind::Forall,
        vars: qvars,
        triggers: l_triggers,
        weight: None,
        body: Box::new(full_body),
    }
}

fn lower_fresh_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    at_label: Option<&str>,
    inner: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let target_heap = labeled_heap(ctx, at_label);
    match inner.ty.unwrap_subset_base() {
        Ty::Set(_) | Ty::ISet(_) => lower_fresh_set(ctx, inner, &[], &target_heap, env, fuel),
        Ty::Seq(_) => {
            let le = lower_expr(ctx, inner, env, fuel);
            let i = BoogieExpr::var("$i");
            let elem = BoogieExpr::app(
                "Unbox_Ref",
                vec![BoogieExpr::app("Seq#Index", vec![le.clone(), i.clone()])],
            );
            let bounds = index_in_range(i, BoogieExpr::app("Seq#Length", vec![le]));
            BoogieExpr::forall(
                vec![("$i".to_owned(), BoogieSort::Int)],
                vec![vec![elem.clone()]],
                None,
                BoogieExpr::implies(bounds, is_fresh_ref_expr(&target_heap, elem)),
            )
        }
        _ => {
            let le = lower_expr(ctx, inner, env, fuel);
            is_fresh_ref_expr(&target_heap, le)
        }
    }
}

fn lower_unchanged_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    at_label: Option<&str>,
    exprs: &[TypedExpr],
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let target_heap = labeled_heap(ctx, at_label);
    let cur_h = ctx.cur_heap.clone();
    let mut acc = BoogieExpr::BoolLit(true);
    for e in exprs {
        let le = lower_expr(ctx, e, env, fuel.cloned());
        let field = crate::lower::stmt::frame_field(ctx, None, e);
        let eq_ref = |r: BoogieExpr| {
            if let Some(f) = &field {
                let read = |h: &BoogieExpr| {
                    BoogieExpr::app("read", vec![h.clone(), r.clone(), BoogieExpr::var(f)])
                };
                return BoogieExpr::eq(read(&cur_h), read(&target_heap));
            }
            BoogieExpr::eq(
                BoogieExpr::Select(Box::new(cur_h.clone()), Box::new(r.clone())),
                BoogieExpr::Select(Box::new(target_heap.clone()), Box::new(r)),
            )
        };
        let cond = match e.ty.unwrap_subset_base() {
            Ty::Set(_) | Ty::ISet(_) => {
                let o = BoogieExpr::var("$o");
                let mem = BoogieExpr::Select(
                    Box::new(le),
                    Box::new(BoogieExpr::app("Box_Ref", vec![o.clone()])),
                );
                let cur_sel = BoogieExpr::Select(Box::new(cur_h.clone()), Box::new(o.clone()));
                BoogieExpr::forall(
                    vec![("$o".to_owned(), BoogieSort::Ref)],
                    vec![vec![cur_sel]],
                    None,
                    BoogieExpr::implies(
                        BoogieExpr::and(BoogieExpr::neq(o.clone(), BoogieExpr::var("null")), mem),
                        eq_ref(o),
                    ),
                )
            }
            Ty::Seq(_) => {
                let i = BoogieExpr::var("$i");
                let elem = BoogieExpr::app(
                    "Unbox_Ref",
                    vec![BoogieExpr::app("Seq#Index", vec![le.clone(), i.clone()])],
                );
                let bounds = index_in_range(i, BoogieExpr::app("Seq#Length", vec![le]));
                let cur_sel = BoogieExpr::Select(Box::new(cur_h.clone()), Box::new(elem.clone()));
                BoogieExpr::forall(
                    vec![("$i".to_owned(), BoogieSort::Int)],
                    vec![vec![cur_sel]],
                    None,
                    BoogieExpr::implies(
                        BoogieExpr::and(
                            bounds,
                            BoogieExpr::neq(elem.clone(), BoogieExpr::var("null")),
                        ),
                        eq_ref(elem),
                    ),
                )
            }
            _ => {
                let lref = ctx.coerce_to_ref(le, &e.ty);
                BoogieExpr::implies(
                    BoogieExpr::neq(lref.clone(), BoogieExpr::var("null")),
                    eq_ref(lref),
                )
            }
        };
        acc = BoogieExpr::and(acc, cond);
    }
    acc
}

fn lower_datatype_ctor_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    datatype: DefId,
    ctor_idx: usize,
    args: &[TypedExpr],
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let Some(dt) = ctx.datatypes_by_id.get(&datatype).copied() else {
        return BoogieExpr::int(0);
    };
    let ctor = &dt.ctors[ctor_idx];
    let full_name = format!("{}.{}", dt.boogie_name, ctor.name);
    let term = if ctor.params.is_empty() {
        BoogieExpr::var(full_name)
    } else {
        let lowered: Vec<BoogieExpr> = ctor
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                if let Some(a) = args.get(i) {
                    let la = lower_expr(ctx, a, env, fuel.cloned());
                    ctx.coerce_to_expected_sort(la, &a.ty, &p.ty)
                } else {
                    fresh_const(ctx, "dt_default", &p.ty)
                }
            })
            .collect();
        BoogieExpr::app(full_name, lowered)
    };
    if args.iter().all(|a| is_lit_expr(ctx, a)) {
        BoogieExpr::app("LitDt", vec![term])
    } else {
        term
    }
}

#[allow(clippy::too_many_lines)]
fn lower_literal_or_leaf<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> Option<BoogieExpr> {
    Some(match &expr.kind {
        TypedExprKind::BoolLit(b) => BoogieExpr::BoolLit(*b),
        TypedExprKind::IntLit(s) => {
            let lit = if let Ty::BitVec(w) = expr.ty.unwrap_newtype_and_subset_base()
                && *w > 0
            {
                BoogieExpr::BvLit(normalize_int_lit(s), *w)
            } else {
                BoogieExpr::app("LitInt", vec![BoogieExpr::IntLit(normalize_int_lit(s))])
            };
            if matches!(expr.ty.unwrap_subset_base(), Ty::Newtype { .. })
                && ctx.sort_of_ty(&expr.ty) == BoogieSort::Box
            {
                ctx.box_expr(lit, expr.ty.unwrap_newtype_and_subset_base())
            } else {
                lit
            }
        }
        TypedExprKind::RealLit(s) => match expr.ty.unwrap_newtype_and_subset_base() {
            Ty::Fp32 => {
                BoogieExpr::Fp32Lit(bayleaf_resolve::model::floats::fp_lit_bits32(s, false))
            }
            Ty::Fp64 => {
                BoogieExpr::Fp64Lit(bayleaf_resolve::model::floats::fp_lit_bits64(s, false))
            }
            _ => BoogieExpr::app("LitReal", vec![lower_real_lit(ctx, s)]),
        },
        TypedExprKind::ApproxLit { text, is_neg } => {
            match expr.ty.unwrap_newtype_and_subset_base() {
                Ty::Fp32 => BoogieExpr::Fp32Lit(bayleaf_resolve::model::floats::fp_lit_bits32(
                    text, *is_neg,
                )),
                _ => BoogieExpr::Fp64Lit(bayleaf_resolve::model::floats::fp_lit_bits64(
                    text, *is_neg,
                )),
            }
        }
        TypedExprKind::FpConst(kind, c) => lower_fp_const(*kind, *c),
        TypedExprKind::FpBuiltin(kind, op, args) => {
            let lowered: Vec<BoogieExpr> = args
                .iter()
                .map(|a| lower_expr(ctx, a, env, fuel.clone()))
                .collect();
            let prefix = match kind {
                bayleaf_resolve::FpKind::Fp32 => "fp32",
                bayleaf_resolve::FpKind::Fp64 => "fp64",
            };
            let suffix = match op {
                bayleaf_resolve::FpOp::IsNaN => "is_nan",
                bayleaf_resolve::FpOp::IsFinite => "is_finite",
                bayleaf_resolve::FpOp::IsInfinite => "is_infinite",
                bayleaf_resolve::FpOp::IsNormal => "is_normal",
                bayleaf_resolve::FpOp::IsSubnormal => "is_subnormal",
                bayleaf_resolve::FpOp::IsZero => "is_zero",
                bayleaf_resolve::FpOp::IsNegative => "is_negative",
                bayleaf_resolve::FpOp::IsPositive => "is_positive",
                bayleaf_resolve::FpOp::Equal => "equal",
                bayleaf_resolve::FpOp::Less => "lt",
                bayleaf_resolve::FpOp::LessOrEqual => "le",
                bayleaf_resolve::FpOp::Greater => "gt",
                bayleaf_resolve::FpOp::GreaterOrEqual => "ge",
                bayleaf_resolve::FpOp::Add => "add",
                bayleaf_resolve::FpOp::Sub => "sub",
                bayleaf_resolve::FpOp::Mul => "mul",
                bayleaf_resolve::FpOp::Div => "div",
                bayleaf_resolve::FpOp::Min => "min",
                bayleaf_resolve::FpOp::Max => "max",
                bayleaf_resolve::FpOp::Neg => "neg",
                bayleaf_resolve::FpOp::Abs => "abs",
                bayleaf_resolve::FpOp::Sqrt => "sqrt",
                bayleaf_resolve::FpOp::Floor => "floor",
                bayleaf_resolve::FpOp::Ceiling => "ceiling",
                bayleaf_resolve::FpOp::Round => "round",
                bayleaf_resolve::FpOp::Truncate => "truncate",
                bayleaf_resolve::FpOp::ToInt => "to_int",
            };
            BoogieExpr::app(format!("{prefix}_{suffix}"), lowered)
        }
        TypedExprKind::CharLit(s, raw_unit) => lit_char(char_lit_code(ctx.opts, s, *raw_unit)),
        TypedExprKind::StringLit(s, raw_units) => lower_string_lit(ctx, s, raw_units.as_deref()),
        TypedExprKind::Local(id, name) => env
            .get(id)
            .cloned()
            .unwrap_or_else(|| BoogieExpr::var(format!("v_{}_{name}", id.0))),
        TypedExprKind::ConstRef(id, name, receiver, owner_args) => {
            let Some(c) = ctx.consts_by_id.get(id).copied() else {
                return Some(BoogieExpr::var(name));
            };
            let this = lower_const_receiver(ctx, c, receiver.as_deref(), env, fuel);
            let app = ctx.const_app(c, owner_args, this);
            ctx.coerce_to_expected_sort(app, &c.ty, &expr.ty)
        }
        TypedExprKind::This => ctx
            .cur_this
            .clone()
            .unwrap_or_else(|| BoogieExpr::var("this")),
        TypedExprKind::Null => {
            let n = BoogieExpr::var("null");
            if ctx.sort_of_ty(&expr.ty) == BoogieSort::Box {
                BoogieExpr::app("Box_Ref", vec![n])
            } else {
                n
            }
        }
        TypedExprKind::NewObject { .. } | TypedExprKind::NewArray { .. } => BoogieExpr::var("null"),
        TypedExprKind::Tuple(elems) => {
            let n = elems.len();
            if n == 0 {
                ctx.ensure_tuple_arity(0);
                return Some(BoogieExpr::app("#_System._tuple#0._#Make0", Vec::new()));
            }
            if n == 1 {
                return Some(lower_expr(ctx, &elems[0], env, fuel));
            }
            ctx.ensure_tuple_arity(n);
            let boxed: Vec<BoogieExpr> = elems
                .iter()
                .map(|e| {
                    let le = lower_expr(ctx, e, env, fuel.clone());
                    ctx.box_expr(le, &e.ty)
                })
                .collect();
            BoogieExpr::app(format!("#_System._tuple#{n}._#Make{n}"), boxed)
        }
        _ => return None,
    })
}

fn lower_map_display<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    entries: &[(TypedExpr, TypedExpr)],
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let mut acc = BoogieExpr::app("Map#Empty", Vec::new());
    for (k, v) in entries {
        let lk = lower_expr(ctx, k, env, fuel.cloned());
        let lv = lower_expr(ctx, v, env, fuel.cloned());
        acc = BoogieExpr::app(
            "Map#Build",
            vec![acc, ctx.box_expr(lk, &k.ty), ctx.box_expr(lv, &v.ty)],
        );
    }
    if entries
        .iter()
        .all(|(k, v)| is_lit_expr(ctx, k) && is_lit_expr(ctx, v))
    {
        BoogieExpr::app("LitMap", vec![acc])
    } else {
        acc
    }
}

/// Folds `elems` into `empty` with `insert`, wrapping in `lit` when all are literals.
fn lower_display<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    elems: &[TypedExpr],
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    empty: &str,
    insert: &str,
    lit: &str,
) -> BoogieExpr {
    let mut acc = BoogieExpr::app(empty, Vec::new());
    for e in elems {
        let le = lower_expr(ctx, e, env, fuel.cloned());
        let bx = ctx.box_expr(le, &e.ty);
        acc = BoogieExpr::app(insert, vec![acc, bx]);
    }
    if elems.iter().all(|e| is_lit_expr(ctx, e)) {
        BoogieExpr::app(lit, vec![acc])
    } else {
        acc
    }
}

fn lower_collection_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> Option<BoogieExpr> {
    Some(match &expr.kind {
        TypedExprKind::SeqDisplay(elems) => {
            if let Some(interned) = try_intern_seq_display(ctx, elems) {
                return Some(interned);
            }
            lower_display(
                ctx,
                elems,
                env,
                fuel.as_ref(),
                "Seq#Empty",
                "Seq#Build",
                "LitSeq",
            )
        }
        TypedExprKind::SeqComprehension { len, init } => {
            lower_seq_comprehension(ctx, len, init, env, fuel)
        }
        TypedExprKind::SetDisplay { is_iset: _, elems } => lower_display(
            ctx,
            elems,
            env,
            fuel.as_ref(),
            "Set#Empty",
            "Set#UnionOne",
            "LitSet",
        ),
        TypedExprKind::MultiSetDisplay(elems) => lower_display(
            ctx,
            elems,
            env,
            fuel.as_ref(),
            "MultiSet#Empty",
            "MultiSet#UnionOne",
            "LitMultiSet",
        ),
        TypedExprKind::MultiSetFrom(inner) => {
            let li = lower_expr(ctx, inner, env, fuel);
            match inner.ty.unwrap_subset_base() {
                Ty::Set(_) => BoogieExpr::app("MultiSet#FromSet", vec![li]),
                _ => BoogieExpr::app("MultiSet#FromSeq", vec![li]),
            }
        }
        TypedExprKind::MapDisplay {
            is_imap: _,
            entries,
        } => lower_map_display(ctx, entries, env, fuel.as_ref()),
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            ..
        } => lower_set_or_map_comprehension(
            ctx,
            *kind,
            binders,
            range.as_deref(),
            term.as_deref(),
            map_val.as_deref(),
            env,
            fuel,
        ),
        TypedExprKind::Cardinality(inner) => {
            let li = lower_expr(ctx, inner, env, fuel);
            match inner.ty.unwrap_subset_base() {
                Ty::Seq(_) => BoogieExpr::app("Seq#Length", vec![li]),
                Ty::Set(_) | Ty::ISet(_) => BoogieExpr::app("Set#Card", vec![li]),
                Ty::MultiSet(_) => BoogieExpr::app("MultiSet#Card", vec![li]),
                Ty::Map(_, _) | Ty::IMap(_, _) => BoogieExpr::app("Map#Card", vec![li]),
                _ => BoogieExpr::int(0),
            }
        }
        _ => return None,
    })
}

fn lower_prefix_eq_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    k: &TypedExpr,
    left: &TypedExpr,
    right: &TypedExpr,
    is_neq: bool,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let lk = lower_expr(ctx, k, env, fuel.clone());
    let ll = lower_expr(ctx, left, env, fuel.clone());
    let lr = lower_expr(ctx, right, env, fuel.clone());
    let eff_fuel = fuel.unwrap_or_else(one_fuel);
    let eq = match left.ty.unwrap_subset_base() {
        Ty::Datatype { id, .. } if ctx.datatypes_by_id.get(id).is_some_and(|d| d.is_codatatype) => {
            let bname = &ctx.datatypes_by_id[id].boogie_name;
            BoogieExpr::app(format!("{bname}#EqualPrefix"), vec![eff_fuel, lk, ll, lr])
        }
        _ => ctx.eq_expr(ll, lr, left.ty.unwrap_subset_base()),
    };
    if is_neq { BoogieExpr::not(eq) } else { eq }
}

fn lower_dt_destructor_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    receiver: &TypedExpr,
    datatype: DefId,
    field_name: &str,
    expr_ty: &Ty,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let dt = ctx.datatypes_by_id.get(&datatype).copied();
    let dest_name = dt.map_or_else(
        || format!("DT.{field_name}"),
        |d| super::dt_destructor_name(d, field_name),
    );
    let lr = lower_expr(ctx, receiver, env, fuel);
    let raw = BoogieExpr::app(dest_name, vec![lr]);
    if let Some(field) = dt.and_then(|d| {
        d.ctors
            .iter()
            .flat_map(|c| c.params.iter())
            .find(|p| p.name == field_name)
    }) {
        ctx.coerce_to_expected_sort(raw, &field.ty, expr_ty)
    } else {
        raw
    }
}

fn lower_expr_ops<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> Option<BoogieExpr> {
    Some(match &expr.kind {
        TypedExprKind::TupleIndex { receiver, index } => {
            let rec_ty = receiver.ty.clone();
            let rec = lower_expr(ctx, receiver, env, fuel);
            let arity = match &rec_ty {
                Ty::Tuple(ts) => ts.len(),
                _ => 2,
            };
            if arity == 1 {
                return Some(rec);
            }
            ctx.ensure_tuple_arity(arity);
            let proj = BoogieExpr::app(format!("_System.Tuple{arity}._{index}"), vec![rec]);
            ctx.unbox_expr(proj, &expr.ty)
        }
        TypedExprKind::Unary { op, expr: inner } => {
            lower_unary_expr(ctx, *op, inner, expr.span, env, fuel)
        }
        TypedExprKind::Binary {
            op: BinOp::DecreasesTo | BinOp::NonincreasesTo,
            ..
        } => lower_decreases_to(ctx, expr, env, fuel.as_ref()),
        TypedExprKind::Binary { op, left, right } => lower_binary(ctx, *op, left, right, env, fuel),
        TypedExprKind::PrefixEq {
            k,
            left,
            right,
            is_neq,
        } => lower_prefix_eq_expr(ctx, k, left, right, *is_neq, env, fuel),
        TypedExprKind::ChainedRel { first, ops } => {
            let mut acc: Option<BoogieExpr> = None;
            let mut prev = first.as_ref();
            for (op, rhs) in ops {
                let cmp = lower_binary(ctx, *op, prev, rhs, env, fuel.clone());
                acc = Some(match acc {
                    None => cmp,
                    Some(a) => BoogieExpr::and(a, cmp),
                });
                prev = rhs;
            }
            acc.unwrap_or(BoogieExpr::BoolLit(true))
        }
        TypedExprKind::Cast { expr: inner, to } => {
            let li = lower_expr(ctx, inner, env, fuel);
            let from_ty = effective_cast_from_ty(inner, &li);
            lower_cast_expr(ctx, li, from_ty, to)
        }
        TypedExprKind::IsType {
            expr: inner,
            target,
        } => {
            let li = lower_expr(ctx, inner, env, fuel);
            let coerced = ctx.coerce_to_expected_sort(li, &inner.ty, target);
            ctx.type_test(&coerced, inner, target)
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => lower_datatype_ctor_expr(ctx, *datatype, *ctor_idx, args, env, fuel.as_ref()),
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let Some(dt) = ctx.datatypes_by_id.get(datatype).copied() else {
                return Some(BoogieExpr::BoolLit(false));
            };
            let disc = format!("is#{}.{}", dt.boogie_name, dt.ctors[*ctor_idx].name);
            let lr = lower_expr(ctx, receiver, env, fuel);
            BoogieExpr::app(disc, vec![lr])
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => lower_dt_destructor_expr(ctx, receiver, *datatype, field_name, &expr.ty, env, fuel),
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => lower_datatype_update(ctx, receiver, *datatype, updates, env, fuel.as_ref()),
        TypedExprKind::FunctionCall { .. } => lower_function_call(ctx, expr, env, fuel.as_ref()),
        TypedExprKind::Apply { callee, args } => match function_member_call(expr) {
            Some(call) => lower_expr(ctx, &call, env, fuel),
            None => lower_arrow_call(ctx, expr, callee, args, env, fuel.as_ref()),
        },
        TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            lower_arrow_meta(ctx, expr, callee, args, env, fuel.as_ref())
        }
        _ => return None,
    })
}

fn lower_expr_misc<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    match &expr.kind {
        TypedExprKind::ArrayLength { receiver, dim } => {
            let lr = lower_expr(ctx, receiver, env, fuel);
            let dims = match receiver.ty.unwrap_newtype_and_subset_base() {
                Ty::Array { dims, .. } => *dims,
                _ => 1,
            };
            BoogieExpr::app(array_dim_length_fn(dims, *dim), vec![lr])
        }
        TypedExprKind::MemLoc { .. } => lower_memory_location(ctx, expr, env, fuel.as_ref()),
        TypedExprKind::Old {
            at_label,
            expr: inner,
        } => {
            let target_heap = labeled_heap(ctx, at_label.as_deref());
            let prev = std::mem::replace(&mut ctx.cur_heap, target_heap);
            let res = lower_expr(ctx, inner, env, fuel);
            ctx.cur_heap = prev;
            res
        }
        TypedExprKind::Fresh {
            at_label,
            expr: inner,
        } => lower_fresh_expr(ctx, at_label.as_deref(), inner, env, fuel),
        TypedExprKind::Allocated(inner) => lower_allocated_expr(ctx, inner, env, fuel),
        TypedExprKind::Assigned(inner) => lower_assigned_expr(ctx, inner, env, fuel),
        TypedExprKind::Unchanged { at_label, exprs } => {
            lower_unchanged_expr(ctx, at_label.as_deref(), exprs, env, fuel.as_ref())
        }
        TypedExprKind::StmtExpr { expr: inner, .. } => lower_expr(ctx, inner, env, fuel),
        TypedExprKind::Unreachable => fresh_const(ctx, "unreach", &expr.ty),
        _ => BoogieExpr::BoolLit(true),
    }
}

pub fn lower_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    if let Some(res) = lower_literal_or_leaf(ctx, expr, env, fuel.clone()) {
        return res;
    }
    if let Some(res) = lower_collection_expr(ctx, expr, env, fuel.clone()) {
        return res;
    }
    if let Some(res) = lower_expr_ops(ctx, expr, env, fuel.clone()) {
        return res;
    }
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            lower_index_expr(ctx, receiver, indices, env, fuel.as_ref())
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => lower_index_update(ctx, receiver, index, value, env, fuel),
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => lower_slice_expr(ctx, receiver, start.as_deref(), end.as_deref(), env, fuel),
        TypedExprKind::MapMember { receiver, member } => {
            if matches!(member, MapMemberKind::Items) {
                ctx.ensure_tuple_arity(2);
            }
            let lr = lower_expr(ctx, receiver, env, fuel);
            match member {
                MapMemberKind::Keys => BoogieExpr::app("Map#Domain", vec![lr]),
                MapMemberKind::Values => BoogieExpr::app("Map#Values", vec![lr]),
                MapMemberKind::Items => BoogieExpr::app("Map#Items", vec![lr]),
            }
        }
        TypedExprKind::RealFloor(inner) => {
            BoogieExpr::app("Real#Floor", vec![lower_expr(ctx, inner, env, fuel)])
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let lc = lower_expr(ctx, cond, env, fuel.clone());
            let then_raw = unwrap_lit_real(lower_expr(ctx, then_branch, env, fuel.clone()));
            let lt = ctx.coerce_to_expected_sort(then_raw, &then_branch.ty, &expr.ty);
            let else_raw = unwrap_lit_real(lower_expr(ctx, else_branch, env, fuel));
            let le = ctx.coerce_to_expected_sort(else_raw, &else_branch.ty, &expr.ty);
            BoogieExpr::Ite(Box::new(lc), Box::new(lt), Box::new(le))
        }
        TypedExprKind::Let {
            vars,
            is_such_that,
            rhs,
            body,
            ..
        } => {
            if *is_such_that {
                lower_let_such_that(ctx, vars, rhs, body, env, fuel)
            } else {
                lower_let_expr(ctx, vars, rhs, body, env, fuel)
            }
        }
        TypedExprKind::Quantifier { .. } => lower_quantifier(ctx, expr, env, fuel.as_ref()),
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            reads_star,
            body,
        } => lower_lambda_lifted(
            ctx,
            params,
            requires,
            reads,
            *reads_star,
            body,
            env,
            fuel.as_ref(),
        ),
        TypedExprKind::FieldRead {
            receiver,
            owner,
            field,
        } => lower_field_read_expr(ctx, &expr.ty, receiver, *owner, field, env, fuel),
        _ => lower_expr_misc(ctx, expr, env, fuel),
    }
}

/// Give the solver ground instances of the prelude definition `Mul(x,y) = x*y`.
/// For a three-factor product a recursive call can provide the value of either
/// grouping. Generate both orders of the inner pair so congruence can use the
/// call's equation. Z3 still has to prove equality in integer arithmetic.
/// No quantified associativity trigger can start a matching loop this way.
pub(super) fn instantiate_product_definitions(check: &mut BoogieExpr) {
    fn factors(term: &BoogieExpr) -> Option<(&BoogieExpr, &BoogieExpr)> {
        if let BoogieExpr::App(name, args) = term
            && name == "Mul"
            && let [a, b] = args.as_slice()
        {
            Some((a, b))
        } else {
            None
        }
    }
    fn mul(a: &BoogieExpr, b: &BoogieExpr) -> BoogieExpr {
        BoogieExpr::app("Mul", vec![a.clone(), b.clone()])
    }
    fn raw(a: &BoogieExpr, b: &BoogieExpr) -> BoogieExpr {
        BoogieExpr::bin(BBinOp::Mul, a.clone(), b.clone())
    }
    let BoogieExpr::Binary(BBinOp::Eq, lhs, rhs) = check else {
        return;
    };
    let mut defs = BoogieExpr::BoolLit(true);
    for (a, b) in [lhs.as_ref(), rhs.as_ref()].into_iter().filter_map(factors) {
        let expand = |t: &BoogieExpr| factors(t).map_or_else(|| t.clone(), |(x, y)| raw(x, y));
        for (left, right) in [(a, b), (b, a)] {
            let def = BoogieExpr::eq(mul(left, right), raw(&expand(left), &expand(right)));
            defs = BoogieExpr::and(defs, def);
            if let Some((x, y)) = factors(left) {
                for (u, v) in [(y, right), (right, y)] {
                    let pair = mul(u, v);
                    let outer = BoogieExpr::eq(mul(x, &pair), raw(x, &raw(u, v)));
                    let inner = BoogieExpr::eq(pair, raw(u, v));
                    defs = BoogieExpr::and(BoogieExpr::and(defs, outer), inner);
                }
            }
        }
    }
    if !matches!(defs, BoogieExpr::BoolLit(true)) {
        let original = std::mem::replace(check, BoogieExpr::BoolLit(true));
        *check = BoogieExpr::implies(defs, original);
    }
}

pub(crate) fn lower_assert_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let assert_fuel = fuel.unwrap_or_else(two_fuel);
    let mut inlined = Vec::new();
    lower_assert_expr_inner(ctx, expr, env, &assert_fuel, Some(&mut inlined))
}

#[allow(clippy::too_many_arguments)]
fn lower_assert_forall<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    body: &TypedExpr,
    triggers: &[Vec<TypedExpr>],
    env: &HashMap<LocalId, BoogieExpr, S>,
    assert_fuel: &BoogieExpr,
) -> BoogieExpr {
    let mut q_env = env.clone();
    let (qvars, binder_guard) = lower_quantifier_domain(ctx, binders, &mut q_env);
    let mut full_body = lower_assert_expr_inner(ctx, body, &q_env, assert_fuel, None);
    if let Some(r) = range {
        let range_fuel = if ctx.def_rec_scc.is_none() {
            Some(one_fuel())
        } else {
            Some(assert_fuel.clone())
        };
        let lr = lower_expr(ctx, r, &q_env, range_fuel);
        full_body = BoogieExpr::implies(lr, full_body);
    }
    if let Some(guard) = binder_guard {
        full_body = BoogieExpr::implies(guard, full_body);
    }
    let l_triggers = lower_triggers(ctx, triggers, &q_env, Some(assert_fuel));
    BoogieExpr::Quant {
        is_forall: true,
        vars: qvars,
        triggers: l_triggers,
        weight: None,
        body: Box::new(full_body),
    }
}

fn is_lit_expr(ctx: &LowerCtx<'_>, expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Null => true,
        TypedExprKind::Unary { expr: e, .. } => is_lit_expr(ctx, e),
        TypedExprKind::Binary { left, right, .. } => {
            is_lit_expr(ctx, left) && is_lit_expr(ctx, right)
        }
        TypedExprKind::DatatypeCtor { args, .. } => args.iter().all(|a| is_lit_expr(ctx, a)),
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => {
            !ctx.heap_funcs.contains(func)
                && receiver.as_deref().is_none_or(|r| is_lit_expr(ctx, r))
                && args.iter().all(|a| is_lit_expr(ctx, a))
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            is_lit_expr(ctx, cond) && is_lit_expr(ctx, then_branch) && is_lit_expr(ctx, else_branch)
        }
        TypedExprKind::SeqDisplay(es)
        | TypedExprKind::SetDisplay { elems: es, .. }
        | TypedExprKind::MultiSetDisplay(es) => es.iter().all(|e| is_lit_expr(ctx, e)),
        TypedExprKind::MapDisplay { entries, .. } => entries
            .iter()
            .all(|(k, v)| is_lit_expr(ctx, k) && is_lit_expr(ctx, v)),
        _ => false,
    }
}

fn lower_assert_let<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    vars: &[VarDeclHir],
    rhs: &[TypedExpr],
    body: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    assert_fuel: &BoogieExpr,
    inlined: Option<&mut Vec<DefId>>,
) -> BoogieExpr {
    if vars.len() >= 2
        && rhs.len() == 1
        && let Some(r0) = rhs.first()
    {
        ctx.ensure_tuple_arity(vars.len());
        let lr = lower_expr(ctx, r0, env, Some(assert_fuel.clone()));
        let (tup_name, elem_binds, inner_env) = bind_let_tuple(ctx, vars, env);
        let lbody = lower_assert_expr_inner(ctx, body, &inner_env, assert_fuel, inlined);
        return BoogieExpr::Let(
            vec![(tup_name, lr)],
            Box::new(BoogieExpr::Let(elem_binds, Box::new(lbody))),
        );
    }
    let mut inner_env = env.clone();
    let mut binds = Vec::with_capacity(vars.len());
    for (idx, v) in vars.iter().enumerate() {
        let vname = format!("let_{}", v.id.0);
        if let Some(r) = rhs.get(idx) {
            let lr = lower_expr(ctx, r, env, Some(assert_fuel.clone()));
            let coerced = ctx.coerce_to_expected_sort(lr, &r.ty, &v.ty);
            binds.push((vname.clone(), coerced));
        }
        inner_env.insert(v.id, BoogieExpr::var(vname));
    }
    let lbody = lower_assert_expr_inner(ctx, body, &inner_env, assert_fuel, inlined);
    if binds.is_empty() {
        lbody
    } else {
        BoogieExpr::Let(binds, Box::new(lbody))
    }
}

/// In a split goal, `S; E` can use S's conclusion. Well-formedness
/// still checks S separately. A desugared calculation or `assert by`
/// exports only the final result, never facts from isolated proof branches.
pub(super) fn statement_conclusion(stmt: &TypedStmt) -> Option<&TypedExpr> {
    use TypedStmtKind as S;
    use bayleaf_resolve::AssumeOrigin;
    match &stmt.kind {
        S::Assert { expr, .. } | S::Assume { expr, .. } | S::Expect { expr, .. } => Some(expr),
        S::Block(body) => match &body.last()?.kind {
            S::Assume {
                expr,
                origin: AssumeOrigin::CalcConclusion | AssumeOrigin::AssumedAssert,
                ..
            }
            | S::Assert {
                expr,
                from_by_block: true,
                ..
            } => Some(expr),
            _ => None,
        },
        _ => None,
    }
}

fn lower_assert_expr_inner<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    assert_fuel: &BoogieExpr,
    mut inlined: Option<&mut Vec<DefId>>,
) -> BoogieExpr {
    // Keep the source connective until split_goal has paired each operand
    // with its position. Simplifying true && p or true ==> p here would
    // also lose the assertion batch for a true conjunct.
    match &expr.kind {
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            let guard = statement_conclusion(stmt)
                .map(|pred| lower_expr(ctx, pred, env, Some(assert_fuel.clone())));
            let goal = lower_assert_expr_inner(ctx, inner, env, assert_fuel, inlined);
            if let Some(guard) = guard {
                BoogieExpr::bin(BBinOp::Implies, guard, goal)
            } else {
                goal
            }
        }
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            let l = lower_assert_expr_inner(ctx, left, env, assert_fuel, inlined.as_deref_mut());
            let r = lower_assert_expr_inner(ctx, right, env, assert_fuel, inlined);
            BoogieExpr::bin(BBinOp::And, l, r)
        }
        TypedExprKind::Binary {
            op: BinOp::Implies,
            left,
            right,
        } => {
            let l = lower_expr(ctx, left, env, Some(assert_fuel.clone()));
            let r = lower_assert_expr_inner(ctx, right, env, assert_fuel, inlined);
            BoogieExpr::bin(BBinOp::Implies, l, r)
        }
        TypedExprKind::Binary {
            op: BinOp::Explies,
            left,
            right,
        } => {
            let r = lower_expr(ctx, right, env, Some(assert_fuel.clone()));
            let l = lower_assert_expr_inner(ctx, left, env, assert_fuel, inlined);
            BoogieExpr::bin(BBinOp::Implies, r, l)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } if matches!(expr.ty.unwrap_subset_base(), Ty::Bool) => {
            let lc = lower_expr(ctx, cond, env, Some(assert_fuel.clone()));
            let lt =
                lower_assert_expr_inner(ctx, then_branch, env, assert_fuel, inlined.as_deref_mut());
            let le = lower_assert_expr_inner(ctx, else_branch, env, assert_fuel, inlined);
            BoogieExpr::Ite(Box::new(lc), Box::new(lt), Box::new(le))
        }
        TypedExprKind::Quantifier {
            kind: QuantKind::Forall,
            binders,
            range,
            body,
            triggers,
            ..
        } => lower_assert_forall(
            ctx,
            binders,
            range.as_deref(),
            body,
            triggers,
            env,
            assert_fuel,
        ),
        TypedExprKind::Let {
            vars,
            is_such_that: false,
            rhs,
            body,
            ..
        } => lower_assert_let(ctx, vars, rhs, body, env, assert_fuel, inlined),
        TypedExprKind::FunctionCall {
            at_label: _,
            func,
            prefix_k: None,
            ..
        } if ctx.def_rec_scc.is_none() => {
            if let Some(inlined_list) = inlined
                && inlined_list.len() < 2
                && !inlined_list.contains(func)
            {
                match inline_predicate(ctx, expr, env, assert_fuel, inlined_list, false) {
                    (orig, Some(can_call), Some(body)) => {
                        BoogieExpr::or(orig, BoogieExpr::and(can_call, body))
                    }
                    (orig, ..) => orig,
                }
            } else {
                lower_expr(ctx, expr, env, Some(assert_fuel.clone()))
            }
        }
        _ => lower_expr(ctx, expr, env, Some(assert_fuel.clone())),
    }
}

/// Lowers `expr` for an assumption. As in Dafny, a call of a predicate gives also the conjuncts of its
/// body, so that the solver has them without the definition axiom.
pub(crate) fn lower_fact_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let fuel = fuel.unwrap_or_else(two_fuel);
    lower_fact_expr_inner(ctx, expr, env, &fuel, &mut Vec::new())
}

fn lower_fact_expr_inner<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: &BoogieExpr,
    inlined: &mut Vec<DefId>,
) -> BoogieExpr {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            let l = lower_fact_expr_inner(ctx, left, env, fuel, inlined);
            let r = lower_fact_expr_inner(ctx, right, env, fuel, inlined);
            BoogieExpr::and(l, r)
        }
        TypedExprKind::FunctionCall {
            func,
            prefix_k: None,
            ..
        } if ctx.def_rec_scc.is_none() && inlined.len() < 2 && !inlined.contains(func) => {
            match inline_predicate(ctx, expr, env, fuel, inlined, true) {
                (orig, Some(_), Some(body)) => BoogieExpr::and(orig, body),
                (orig, ..) => orig,
            }
        }
        _ => lower_expr(ctx, expr, env, Some(fuel.clone())),
    }
}

/// The call `expr`, its `#canCall`, and the body of the predicate for these arguments. The last two
/// are `None` when the body is not available here.
fn inline_predicate<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    assert_fuel: &BoogieExpr,
    inlined: &mut Vec<DefId>,
    is_fact: bool,
) -> (BoogieExpr, Option<BoogieExpr>, Option<BoogieExpr>) {
    let orig = lower_expr(ctx, expr, env, Some(assert_fuel.clone()));
    let TypedExprKind::FunctionCall {
        at_label,
        func,
        owner_args,
        type_args,
        receiver,
        args,
        ..
    } = &expr.kind
    else {
        return (orig, None, None);
    };
    let func = *func;
    let Some(f) = ctx.functions_by_id.get(&func).copied() else {
        return (orig, None, None);
    };
    if ctx.contains_hide
        || f.is_opaque
        || !matches!(f.return_ty, Ty::Bool)
        || matches!(
            f.kind,
            FunctionKind::GreatestPredicate | FunctionKind::LeastPredicate
        )
    {
        return (orig, None, None);
    }
    let Some(f_body) = &f.body else {
        return (orig, None, None);
    };
    let Some(can_call) = ctx.can_call.call_fact(&orig) else {
        return (orig, None, None);
    };

    let owner_tags = ctx.callee_owner_tags(f.enclosing_datatype, owner_args);
    let mut f_env = HashMap::new();
    let mut bound_tp_tags = Vec::with_capacity(f.type_params.len());
    for (i, tp) in f.type_params.iter().enumerate() {
        let ta = type_args.get(i).cloned().unwrap_or(Ty::Int);
        let tag = ctx.type_tag_expr(&ta);
        // A predicate in a generic contract may receive the enclosing
        // function's type parameter. Bind it to the actual argument now,
        // before entering the predicate's own type parameter scope.
        bound_tp_tags.push((tp.id, tag, ctx.substitute_active_tys(&ta).into_owned()));
    }

    let next_this = if !f.is_static
        && let Some(tp) = &f.this_param
    {
        let coerced_this = if let Some(r) = receiver {
            let lr = lower_expr(ctx, r, env, Some(assert_fuel.clone()));
            ctx.coerce_to_expected_sort(lr, &r.ty, &tp.ty)
        } else if let Some(cur) = &ctx.cur_this {
            cur.clone()
        } else {
            return (orig, None, None);
        };
        f_env.insert(tp.id, coerced_this.clone());
        Some((coerced_this, ctx.sort_of_ty(&tp.ty)))
    } else {
        None
    };

    for (i, p) in f.params.iter().enumerate() {
        let Some(a) = args.get(i) else {
            return (orig, None, None);
        };
        let la = lower_expr(ctx, a, env, Some(assert_fuel.clone()));
        let coerced = ctx.coerce_to_expected_sort(la, &a.ty, &p.ty);
        f_env.insert(p.id, coerced);
    }

    let prev_tp_tags = ctx.active_type_param_tags.clone();
    let prev_tp_tys = ctx.active_type_param_tys.clone();
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    ctx.bind_owner_tags(f.enclosing_datatype, owner_tags);
    for (tp_id, tag, ta) in bound_tp_tags {
        ctx.active_type_param_tags.insert(tp_id, tag);
        ctx.active_type_param_tys.insert(tp_id, ta);
    }
    if let Some((ct, cts)) = next_this {
        ctx.cur_this = Some(ct);
        ctx.cur_this_sort = Some(cts);
    }

    // Bind old(...) in the expanded body to the same previous state as
    // the call. Receiver and argument expressions use the caller's state.
    let previous = crate::lower::decls::is_twostate_fn(f).then(|| {
        let heap = labeled_heap(ctx, at_label.as_deref());
        std::mem::replace(&mut ctx.old_heap, heap)
    });
    inlined.push(func);
    let expanded = if is_fact {
        lower_fact_expr_inner(ctx, f_body, &f_env, assert_fuel, inlined)
    } else {
        lower_assert_expr_inner(ctx, f_body, &f_env, assert_fuel, Some(inlined))
    };
    inlined.pop();
    if let Some(previous) = previous {
        ctx.old_heap = previous;
    }

    ctx.active_type_param_tags = prev_tp_tags;
    ctx.active_type_param_tys = prev_tp_tys;
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;

    (orig, Some(can_call), Some(expanded))
}

fn lower_unary_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    op: UnOp,
    inner: &TypedExpr,
    span: Span,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    if matches!(op, UnOp::Neg)
        && let TypedExprKind::RealLit(text) = &inner.kind
        && ctx.prog.program.signed_decimals.contains(&span)
    {
        // Encode the literal's sign bit, including negative zero. A decimal
        // that cannot be represented exactly was rejected during resolution.
        match inner.ty.unwrap_newtype_and_subset_base() {
            Ty::Fp32 => {
                return BoogieExpr::Fp32Lit(bayleaf_resolve::model::floats::fp_lit_bits32(
                    text, true,
                ));
            }
            Ty::Fp64 => {
                return BoogieExpr::Fp64Lit(bayleaf_resolve::model::floats::fp_lit_bits64(
                    text, true,
                ));
            }
            _ => {}
        }
    }
    if matches!(op, UnOp::Neg)
        && !matches!(inner.ty.unwrap_newtype_and_subset_base(), Ty::BitVec(_))
        && let TypedExprKind::IntLit(s) = &inner.kind
    {
        return BoogieExpr::app(
            "LitInt",
            vec![BoogieExpr::Unary(
                BUnOp::Neg,
                Box::new(BoogieExpr::IntLit(normalize_int_lit(s))),
            )],
        );
    }
    let li = lower_expr(ctx, inner, env, fuel);
    if matches!(inner.ty.unwrap_newtype_and_subset_base(), Ty::BitVec(0))
        && matches!(op, UnOp::Neg | UnOp::BitNot | UnOp::Not)
    {
        return BoogieExpr::app("LitInt", vec![BoogieExpr::int(0)]);
    }
    let is_bv = matches!(
        inner.ty.unwrap_newtype_and_subset_base(),
        Ty::BitVec(w) if *w > 0
    );
    match op {
        UnOp::Not => {
            if is_bv {
                BoogieExpr::Unary(BUnOp::BvNot, Box::new(li))
            } else {
                BoogieExpr::not(li)
            }
        }
        UnOp::Neg => match inner.ty.unwrap_newtype_and_subset_base() {
            Ty::Fp32 => BoogieExpr::app("fp32_neg", vec![li]),
            Ty::Fp64 => BoogieExpr::app("fp64_neg", vec![li]),
            Ty::Real if is_lit_real(&li) => {
                // Mathematical reals have only one zero. Preserve the IEEE
                // negations above when the conversion precedes the minus.
                // lower_real_lit strips digit separators and expand_real_decimal
                // canonicalizes every all-zero mantissa, regardless of exponent.
                let value = unwrap_lit_real(li);
                let negated = if matches!(&value, BoogieExpr::RealLit(s) if s == "0.0") {
                    value
                } else {
                    BoogieExpr::Unary(BUnOp::Neg, Box::new(value))
                };
                BoogieExpr::app("LitReal", vec![negated])
            }
            _ => BoogieExpr::Unary(if is_bv { BUnOp::BvNeg } else { BUnOp::Neg }, Box::new(li)),
        },
        UnOp::BitNot => {
            BoogieExpr::Unary(if is_bv { BUnOp::BvNot } else { BUnOp::Neg }, Box::new(li))
        }
    }
}

fn lower_arrow_call<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    callee: &TypedExpr,
    args: &[TypedExpr],
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let lc = lower_expr(ctx, callee, env, fuel.cloned());
    let mut full_args = vec![ctx.arrow_heap(callee), lc];
    for a in args {
        let la = lower_expr(ctx, a, env, fuel.cloned());
        full_args.push(ctx.box_expr(la, &a.ty));
    }
    let apply_fn = ensure_apply_decl(ctx, args.len());
    let res = BoogieExpr::app(apply_fn, full_args);
    ctx.unbox_expr(res, &expr.ty)
}

fn lower_arrow_meta<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    callee: &TypedExpr,
    args: &[TypedExpr],
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let is_req = matches!(expr.kind, TypedExprKind::ArrowRequires { .. });
    // The type of the function gives the answer: a `->` has no precondition, and only a `~>` reads.
    match ctx.own_type(callee).unwrap_subset_base() {
        Ty::Arrow {
            kind: ArrowKind::Pure,
            ..
        } if is_req => return BoogieExpr::BoolLit(true),
        Ty::Arrow {
            kind: ArrowKind::Pure | ArrowKind::Partial,
            ..
        } if !is_req => return BoogieExpr::app("Set#Empty", Vec::new()),
        _ => {}
    }
    let lc = lower_expr(ctx, callee, env, fuel.cloned());
    let mut full_args = vec![ctx.arrow_heap(callee), lc];
    for a in args {
        let la = lower_expr(ctx, a, env, fuel.cloned());
        full_args.push(ctx.box_expr(la, &a.ty));
    }
    let fn_name = if is_req {
        ensure_requires_decl(ctx, args.len())
    } else {
        ensure_reads_decl(ctx, args.len())
    };
    BoogieExpr::app(fn_name, full_args)
}

fn lower_index_update<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    receiver: &TypedExpr,
    index: &TypedExpr,
    value: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let rec_ty = receiver.ty.clone();
    let lr = lower_expr(ctx, receiver, env, fuel.clone());
    let li = lower_expr(ctx, index, env, fuel.clone());
    let lv = lower_expr(ctx, value, env, fuel);
    match rec_ty.unwrap_newtype_and_subset_base() {
        Ty::Seq(_) => BoogieExpr::app("Seq#Update", vec![lr, li, ctx.box_expr(lv, &value.ty)]),
        Ty::Map(k_ty, v_ty) | Ty::IMap(k_ty, v_ty) => BoogieExpr::app(
            "Map#Build",
            vec![lr, ctx.box_expr(li, k_ty), ctx.box_expr(lv, v_ty)],
        ),
        Ty::MultiSet(k_ty) => BoogieExpr::app(
            "MultiSet#UpdateMultiplicity",
            vec![lr, ctx.box_expr(li, k_ty), lv],
        ),
        _ => lr,
    }
}

fn lower_slice_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    receiver: &TypedExpr,
    start: Option<&TypedExpr>,
    end: Option<&TypedExpr>,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let mut cur = lower_expr(ctx, receiver, env, fuel.clone());
    if matches!(receiver.ty.unwrap_subset_base(), Ty::Array { .. }) {
        cur = BoogieExpr::app("Seq#FromArray", vec![ctx.cur_heap.clone(), cur]);
    }
    match (start, end) {
        (Some(lo), Some(hi)) => {
            let l_lo = lower_expr(ctx, lo, env, fuel.clone());
            let l_hi = lower_expr(ctx, hi, env, fuel);
            cur = BoogieExpr::app("Seq#Take", vec![cur, l_hi]);
            BoogieExpr::app("Seq#Drop", vec![cur, l_lo])
        }
        (Some(lo), None) => {
            let l_lo = lower_expr(ctx, lo, env, fuel);
            BoogieExpr::app("Seq#Drop", vec![cur, l_lo])
        }
        (None, Some(hi)) => {
            let l_hi = lower_expr(ctx, hi, env, fuel);
            BoogieExpr::app("Seq#Take", vec![cur, l_hi])
        }
        (None, None) => cur,
    }
}

fn arrow_member_arity(ty: &Ty, field: &str) -> Option<usize> {
    match ty.unwrap_subset_base() {
        Ty::Arrow { params, .. } if matches!(field, "reads" | "requires") => Some(params.len()),
        _ => None,
    }
}

fn lower_field_read_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr_ty: &Ty,
    receiver: &TypedExpr,
    owner: Option<DefId>,
    field: &str,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let lr = lower_expr(ctx, receiver, env, fuel);
    if let Some(arity) = arrow_member_arity(&receiver.ty, field) {
        if field == "reads" && matches!(expr_ty.unwrap_subset_base(), Ty::Set(_) | Ty::ISet(_)) {
            return BoogieExpr::app(
                ensure_reads_decl(ctx, 0),
                vec![ctx.arrow_heap(receiver), lr],
            );
        }
        return lower_member_handle(ctx, arity, field, lr);
    }
    if matches!(receiver.ty.unwrap_newtype_and_subset_base(), Ty::Ordinal) {
        return match field {
            "IsLimit" => BoogieExpr::app("ORD#IsLimit", vec![lr]),
            "IsNat" => BoogieExpr::app("ORD#IsNat", vec![lr]),
            "Offset" => BoogieExpr::app("ORD#Offset", vec![lr]),
            _ => BoogieExpr::int(0),
        };
    }
    let fname = ctx.field_boogie_name(owner, &receiver.ty, field);
    let lr = ctx.coerce_to_ref(lr, &receiver.ty);
    let raw = BoogieExpr::app(
        "read",
        vec![ctx.cur_heap.clone(), lr, BoogieExpr::var(fname)],
    );
    ctx.unbox_expr(raw, expr_ty)
}

/// `prefix` is `Set` or `MultiSet`; strict means a proper subset.
pub(super) fn subset_rel(
    prefix: &str,
    is_strict: bool,
    small: BoogieExpr,
    large: BoogieExpr,
) -> BoogieExpr {
    let sub = BoogieExpr::app(
        format!("{prefix}#Subset"),
        vec![small.clone(), large.clone()],
    );
    if is_strict {
        // BoogieGenerator.ProperSubset uses the reverse subset relation.
        // ProperMultiset checks equality. Each has distinct triggers.
        let reverse = if prefix == "Set" {
            BoogieExpr::app("Set#Subset", vec![large, small])
        } else {
            BoogieExpr::app("MultiSet#Equal", vec![small, large])
        };
        BoogieExpr::and(sub, BoogieExpr::not(reverse))
    } else {
        sub
    }
}

fn lower_order_rel(
    ctx: &LowerCtx<'_>,
    is_strict: bool,
    is_gt: bool,
    left: (BoogieExpr, &Ty),
    right: (BoogieExpr, &Ty),
) -> BoogieExpr {
    let (ll, l_ty) = left;
    let (lr, r_ty) = right;
    // TranslateBinaryExpr keeps the operands and literal markers of >=.
    // Reversing them can change quantifier instantiation on numeric bounds.
    if is_gt
        && !is_strict
        && matches!(l_ty.unwrap_subset_base(), Ty::Int | Ty::Nat | Ty::Real)
        && matches!(r_ty.unwrap_subset_base(), Ty::Int | Ty::Nat | Ty::Real)
    {
        return BoogieExpr::bin(BBinOp::Ge, ll, lr);
    }
    let (small, large, small_ty, large_ty) = if is_gt {
        (lr, ll, r_ty, l_ty)
    } else {
        (ll, lr, l_ty, r_ty)
    };
    let cmp_op = if is_strict { BBinOp::Lt } else { BBinOp::Le };
    match small_ty.unwrap_subset_base() {
        Ty::Seq(_) => BoogieExpr::and(
            BoogieExpr::bin(
                cmp_op,
                BoogieExpr::app("Seq#Length", vec![small.clone()]),
                BoogieExpr::app("Seq#Length", vec![large.clone()]),
            ),
            BoogieExpr::app(
                "Seq#SameUntil",
                vec![
                    small.clone(),
                    large,
                    BoogieExpr::app("Seq#Length", vec![small]),
                ],
            ),
        ),
        Ty::Set(_) | Ty::ISet(_) => subset_rel("Set", is_strict, small, large),
        Ty::MultiSet(_) => subset_rel("MultiSet", is_strict, small, large),
        Ty::Char => BoogieExpr::bin(
            cmp_op,
            BoogieExpr::app("char#ToInt", vec![small]),
            BoogieExpr::app("char#ToInt", vec![large]),
        ),
        Ty::Fp32 => BoogieExpr::app(
            if is_strict { "fp32_lt" } else { "fp32_le" },
            vec![small, large],
        ),
        Ty::Fp64 => BoogieExpr::app(
            if is_strict { "fp64_lt" } else { "fp64_le" },
            vec![small, large],
        ),
        _ if matches!(
            (ctx.sort_of_ty(small_ty), ctx.sort_of_ty(large_ty)),
            (BoogieSort::Box | BoogieSort::Datatype, _)
                | (_, BoogieSort::Box | BoogieSort::Datatype)
        ) =>
        {
            let rank = |value: BoogieExpr, ty: &Ty| {
                if ctx.sort_of_ty(ty) == BoogieSort::Datatype {
                    BoogieExpr::app("DtRank", vec![value])
                } else {
                    BoogieExpr::app("BoxRank", vec![ctx.box_expr(value, ty)])
                }
            };
            BoogieExpr::bin(cmp_op, rank(small, small_ty), rank(large, large_ty))
        }
        _ => BoogieExpr::bin(cmp_op, small, large),
    }
}

#[allow(clippy::too_many_lines)]
fn lower_collection_or_arith_binary(
    ctx: &LowerCtx<'_>,
    op: BinOp,
    ll: BoogieExpr,
    lr: BoogieExpr,
    left_ty: &Ty,
    right_ty: &Ty,
) -> BoogieExpr {
    let lty = left_ty.unwrap_subset_base();
    let rty = right_ty.unwrap_subset_base();
    let base_lty = left_ty.unwrap_newtype_and_subset_base();
    match op {
        BinOp::Eq | BinOp::Neq => {
            // Dafny's TranslateBinaryExpr passes the underlying collections
            // to TypeSpecificEqual. Scalar equality keeps the literal marker.
            let collection =
                |name: &str| matches!(name, "LitSeq" | "LitSet" | "LitMultiSet" | "LitMap");
            let ll = unwrap_lit_if(ll, collection);
            let lr = unwrap_lit_if(lr, collection);
            let lsort = ctx.sort_of_ty(left_ty);
            let rsort = ctx.sort_of_ty(right_ty);
            let (eq_lhs, eq_rhs, eq_ty) = if lsort == rsort {
                (ll, lr, lty)
            } else if rsort == BoogieSort::Box {
                (ctx.box_expr(ll, left_ty), lr, rty)
            } else if lsort == BoogieSort::Box {
                (ll, ctx.box_expr(lr, right_ty), lty)
            } else {
                (ll, ctx.coerce_to_expected_sort(lr, right_ty, left_ty), lty)
            };
            let eq = ctx.eq_expr(eq_lhs, eq_rhs, eq_ty);
            if op == BinOp::Neq {
                BoogieExpr::not(eq)
            } else {
                eq
            }
        }
        BinOp::In | BinOp::NotIn => {
            let mem = match right_ty.unwrap_newtype_and_subset_base() {
                Ty::Seq(_) => BoogieExpr::app("Seq#Contains", vec![lr, ctx.box_expr(ll, lty)]),
                Ty::Set(_) | Ty::ISet(_) => {
                    BoogieExpr::Select(Box::new(lr), Box::new(ctx.box_expr(ll, lty)))
                }
                Ty::MultiSet(_) => BoogieExpr::bin(
                    BBinOp::Lt,
                    BoogieExpr::int(0),
                    BoogieExpr::Select(Box::new(lr), Box::new(ctx.box_expr(ll, lty))),
                ),
                Ty::Map(_, _) | Ty::IMap(_, _) => {
                    let dom = BoogieExpr::app("Map#Domain", vec![lr]);
                    BoogieExpr::Select(Box::new(dom), Box::new(ctx.box_expr(ll, lty)))
                }
                _ => BoogieExpr::BoolLit(false),
            };
            if op == BinOp::NotIn {
                BoogieExpr::not(mem)
            } else {
                mem
            }
        }
        BinOp::Disjoint => match lty {
            Ty::Set(_) | Ty::ISet(_) => BoogieExpr::app("Set#Disjoint", vec![ll, lr]),
            Ty::MultiSet(_) => BoogieExpr::app("MultiSet#Disjoint", vec![ll, lr]),
            Ty::Map(_, _) | Ty::IMap(_, _) => BoogieExpr::app(
                "Set#Disjoint",
                vec![
                    BoogieExpr::app("Map#Domain", vec![ll]),
                    BoogieExpr::app("Map#Domain", vec![lr]),
                ],
            ),
            _ => BoogieExpr::BoolLit(true),
        },
        BinOp::Add => match lty {
            Ty::Seq(_) => BoogieExpr::app("Seq#Append", vec![ll, lr]),
            Ty::Set(_) | Ty::ISet(_) => BoogieExpr::app("Set#Union", vec![ll, lr]),
            Ty::MultiSet(_) => BoogieExpr::app("MultiSet#Union", vec![ll, lr]),
            Ty::Map(_, _) | Ty::IMap(_, _) => BoogieExpr::app("Map#Merge", vec![ll, lr]),
            Ty::Char => BoogieExpr::app("char#Plus", vec![ll, lr]),
            _ if matches!(base_lty, Ty::Real) => real_arithmetic(BBinOp::Add, ll, lr),
            _ if matches!(base_lty, Ty::Fp32) => BoogieExpr::app("fp32_add", vec![ll, lr]),
            _ if matches!(base_lty, Ty::Fp64) => BoogieExpr::app("fp64_add", vec![ll, lr]),
            _ => BoogieExpr::bin(BBinOp::Add, unwrap_lit_int(ll), unwrap_lit_int(lr)),
        },
        BinOp::Sub => match base_lty {
            Ty::Set(_) | Ty::ISet(_) => BoogieExpr::app("Set#Difference", vec![ll, lr]),
            Ty::MultiSet(_) => BoogieExpr::app("MultiSet#Difference", vec![ll, lr]),
            Ty::Map(_, _) | Ty::IMap(_, _) => BoogieExpr::app("Map#Subtract", vec![ll, lr]),
            Ty::Char => BoogieExpr::app("char#Minus", vec![ll, lr]),
            _ if matches!(base_lty, Ty::Real) => real_arithmetic(BBinOp::Sub, ll, lr),
            _ if matches!(base_lty, Ty::Fp32) => BoogieExpr::app("fp32_sub", vec![ll, lr]),
            _ if matches!(base_lty, Ty::Fp64) => BoogieExpr::app("fp64_sub", vec![ll, lr]),
            _ => BoogieExpr::bin(BBinOp::Sub, unwrap_lit_int(ll), unwrap_lit_int(lr)),
        },
        BinOp::Mul => {
            let in_lit_unroll = ctx.lit_unroll_scc.is_some() || ctx.lit_unroll_all_rec;
            match lty {
                Ty::Set(_) | Ty::ISet(_) => BoogieExpr::app("Set#Intersection", vec![ll, lr]),
                Ty::MultiSet(_) => BoogieExpr::app("MultiSet#Intersection", vec![ll, lr]),
                _ if matches!(base_lty, Ty::Real) => real_arithmetic(BBinOp::Mul, ll, lr),
                _ if matches!(base_lty, Ty::Fp32) => BoogieExpr::app("fp32_mul", vec![ll, lr]),
                _ if matches!(base_lty, Ty::Fp64) => BoogieExpr::app("fp64_mul", vec![ll, lr]),
                _ => lower_int_mul(ll, lr, in_lit_unroll),
            }
        }
        BinOp::Div => match base_lty {
            Ty::Real => real_arithmetic(BBinOp::RealDiv, ll, lr),
            Ty::Fp32 => BoogieExpr::app("fp32_div", vec![ll, lr]),
            Ty::Fp64 => BoogieExpr::app("fp64_div", vec![ll, lr]),
            _ => {
                let in_lit_unroll = ctx.lit_unroll_scc.is_some() || ctx.lit_unroll_all_rec;
                lower_int_div(unwrap_lit_int(ll), unwrap_lit_int(lr), in_lit_unroll)
            }
        },
        BinOp::Mod => {
            let in_lit_unroll = ctx.lit_unroll_scc.is_some() || ctx.lit_unroll_all_rec;
            lower_int_mod(unwrap_lit_int(ll), unwrap_lit_int(lr), in_lit_unroll)
        }
        _ => BoogieExpr::int(0),
    }
}

fn lower_binary<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    op: BinOp,
    left: &TypedExpr,
    right: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let ll = lower_expr(ctx, left, env, fuel.clone());
    let lr = lower_expr(ctx, right, env, fuel);
    combine_binary(ctx, op, ll, lr, &left.ty, &right.ty)
}

/// Applies `op` to operands that are already lowered.
pub(super) fn combine_binary(
    ctx: &LowerCtx<'_>,
    op: BinOp,
    ll: BoogieExpr,
    lr: BoogieExpr,
    left_ty: &Ty,
    right_ty: &Ty,
) -> BoogieExpr {
    match op {
        BinOp::Equiv => return BoogieExpr::bin(BBinOp::Equiv, ll, lr),
        BinOp::Implies => return BoogieExpr::implies(ll, lr),
        BinOp::Explies => return BoogieExpr::implies(lr, ll),
        BinOp::And => return BoogieExpr::and(ll, lr),
        BinOp::Or => return BoogieExpr::or(ll, lr),
        _ => {}
    }
    if let Ty::BitVec(w) = left_ty.unwrap_newtype_and_subset_base() {
        if *w == 0
            && matches!(
                op,
                BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
                    | BinOp::ShiftLeft
                    | BinOp::ShiftRight
                    | BinOp::BvRotateLeft
                    | BinOp::BvRotateRight
            )
        {
            return BoogieExpr::app("LitInt", vec![BoogieExpr::int(0)]);
        }
        if *w > 0
            && let Some(bv_op) = bv_binary_op(op)
        {
            return lower_bv_binary(ctx, op, bv_op, *w, ll, lr, right_ty);
        }
    }
    match op {
        BinOp::Lt => lower_order_rel(ctx, true, false, (ll, left_ty), (lr, right_ty)),
        BinOp::Le => lower_order_rel(ctx, false, false, (ll, left_ty), (lr, right_ty)),
        BinOp::Gt => lower_order_rel(ctx, true, true, (ll, left_ty), (lr, right_ty)),
        BinOp::Ge => lower_order_rel(ctx, false, true, (ll, left_ty), (lr, right_ty)),
        BinOp::DecreasesTo | BinOp::NonincreasesTo => {
            MeasureStep::for_operands(ctx, (&ll, left_ty), (&lr, right_ty)).map_or_else(
                || BoogieExpr::BoolLit(op == BinOp::NonincreasesTo),
                |step| match op {
                    BinOp::DecreasesTo => step.less,
                    _ => step.at_most,
                },
            )
        }
        _ => lower_collection_or_arith_binary(ctx, op, ll, lr, left_ty, right_ty),
    }
}

/// The components of an operand of `decreases to`. The parser gives a list of components, such as
/// `x, y` in `(x, y decreases to x, y - 1)`, the span of the whole expression. A tuple that is one
/// component has a smaller span.
fn decreases_to_components(operand: &TypedExpr, whole: Span) -> &[TypedExpr] {
    match &operand.kind {
        TypedExprKind::Tuple(elems) if elems.is_empty() || operand.span == whole => elems,
        _ => std::slice::from_ref(operand),
    }
}

/// `decreases to` and `nonincreases to` compare lists lexicographically. The first pair of types
/// that Dafny cannot compare ends both lists.
fn lower_decreases_to<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let TypedExprKind::Binary { op, left, right } = &expr.kind else {
        return BoogieExpr::BoolLit(false);
    };
    let larger = decreases_to_components(left, expr.span);
    let smaller = decreases_to_components(right, expr.span);
    let mut steps = Vec::new();
    for (l, r) in larger.iter().zip(smaller) {
        let l_value = lower_expr(ctx, l, env, fuel.cloned());
        let r_value = lower_expr(ctx, r, env, fuel.cloned());
        match MeasureStep::for_operands(ctx, (&l_value, &l.ty), (&r_value, &r.ty)) {
            Some(step) => steps.push(step),
            None => break,
        }
    }
    // A list that ends is larger than each list that continues it.
    let ends_first = steps.len() == larger.len() && larger.len() < smaller.len();
    if *op == BinOp::NonincreasesTo || ends_first {
        measure_at_most(&steps)
    } else {
        measure_decreases(&steps)
    }
}

fn coerce_bv_width(expr: BoogieExpr, from_ty: &Ty, to_w: u32) -> BoogieExpr {
    if to_w == 0 {
        return BoogieExpr::app("LitInt", vec![BoogieExpr::int(0)]);
    }
    match from_ty.unwrap_newtype_and_subset_base() {
        Ty::BitVec(0) => BoogieExpr::BvLit("0".to_owned(), to_w),
        Ty::BitVec(w1) => match to_w.cmp(w1) {
            std::cmp::Ordering::Greater => BoogieExpr::BvZeroExtend(to_w - *w1, Box::new(expr)),
            std::cmp::Ordering::Less => BoogieExpr::BvExtract(to_w - 1, 0, Box::new(expr)),
            std::cmp::Ordering::Equal => expr,
        },
        _ => BoogieExpr::IntToBv(to_w, Box::new(unwrap_lit_int(expr))),
    }
}

fn coerce_bv_shift_amt(ctx: &LowerCtx<'_>, expr: BoogieExpr, rhs_ty: &Ty, w: u32) -> BoogieExpr {
    if w == 0 {
        return BoogieExpr::app("LitInt", vec![BoogieExpr::int(0)]);
    }
    if matches!(rhs_ty.unwrap_newtype_and_subset_base(), Ty::BitVec(_)) {
        return coerce_bv_width(expr, rhs_ty, w);
    }
    let inner = unwrap_lit_int(expr);
    if let BoogieExpr::IntLit(s) = &inner {
        return BoogieExpr::BvLit(s.clone(), w);
    }
    // Use the bits needed to represent the width itself, including a shift by w.
    // In mixed-width proofs share the conversion for the same amount wherever
    // it fits. The individual checks in wf_shift_amount still require 0 <= n <= w.
    let widest = ctx.bv_widths.last().copied().unwrap_or(w).max(w);
    let k = widest.bit_width().min(w);
    let narrow = BoogieExpr::IntToBv(k, Box::new(inner));
    if k < w {
        BoogieExpr::BvZeroExtend(w - k, Box::new(narrow))
    } else {
        narrow
    }
}

fn coerce_bv_rotate_amt(expr: BoogieExpr, rhs_ty: &Ty, w: u32) -> BoogieExpr {
    if w <= 1 {
        return BoogieExpr::BvLit("0".to_owned(), w.max(1));
    }
    if let Ty::BitVec(rw) = rhs_ty.unwrap_newtype_and_subset_base() {
        let m = w.max(*rw).max(2);
        let lhs_w = coerce_bv_width(expr, rhs_ty, m);
        let rem = BoogieExpr::bin(BBinOp::BvURem, lhs_w, BoogieExpr::BvLit(w.to_string(), m));
        return coerce_bv_width(rem, &Ty::BitVec(m), w);
    }
    let inner = unwrap_lit_int(expr);
    if let BoogieExpr::IntLit(s) = &inner
        && let Ok(n) = s.parse::<u128>()
    {
        return BoogieExpr::BvLit((n % u128::from(w)).to_string(), w);
    }
    BoogieExpr::IntToBv(
        w,
        Box::new(BoogieExpr::bin(
            BBinOp::Mod,
            inner,
            BoogieExpr::int(i64::from(w)),
        )),
    )
}

/// The bit-vector operator for `op`; for a rotate, the shift in the rotate direction.
const fn bv_binary_op(op: BinOp) -> Option<BBinOp> {
    Some(match op {
        BinOp::Add => BBinOp::BvAdd,
        BinOp::Sub => BBinOp::BvSub,
        BinOp::Mul => BBinOp::BvMul,
        BinOp::Div => BBinOp::BvUDiv,
        BinOp::Mod => BBinOp::BvURem,
        BinOp::BitAnd => BBinOp::BvAnd,
        BinOp::BitOr => BBinOp::BvOr,
        BinOp::BitXor => BBinOp::BvXor,
        BinOp::Lt => BBinOp::BvULt,
        BinOp::Le => BBinOp::BvULe,
        BinOp::Gt => BBinOp::BvUGt,
        BinOp::Ge => BBinOp::BvUGe,
        BinOp::ShiftLeft | BinOp::BvRotateLeft => BBinOp::BvShl,
        BinOp::ShiftRight | BinOp::BvRotateRight => BBinOp::BvLShr,
        _ => return None,
    })
}

fn lower_bv_binary(
    ctx: &LowerCtx<'_>,
    op: BinOp,
    bv_op: BBinOp,
    w: u32,
    ll: BoogieExpr,
    lr: BoogieExpr,
    rhs_ty: &Ty,
) -> BoogieExpr {
    if matches!(op, BinOp::BvRotateLeft | BinOp::BvRotateRight) {
        if w <= 1 {
            return ll;
        }
        let bw = BoogieExpr::BvLit(w.to_string(), w);
        let amt = coerce_bv_rotate_amt(lr, rhs_ty, w);
        let rev = BoogieExpr::bin(BBinOp::BvSub, bw, amt.clone());
        let back = if op == BinOp::BvRotateLeft {
            BBinOp::BvLShr
        } else {
            BBinOp::BvShl
        };
        return BoogieExpr::bin(
            BBinOp::BvOr,
            BoogieExpr::bin(bv_op, ll.clone(), amt),
            BoogieExpr::bin(back, ll, rev),
        );
    }
    let rhs = if matches!(op, BinOp::ShiftLeft | BinOp::ShiftRight) {
        coerce_bv_shift_amt(ctx, lr, rhs_ty, w)
    } else {
        lr
    };
    BoogieExpr::bin(bv_op, ll, rhs)
}

fn lower_datatype_update<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    receiver: &TypedExpr,
    datatype: bayleaf_resolve::DefId,
    updates: &[(String, TypedExpr)],
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let lr = lower_expr(ctx, receiver, env, fuel.cloned());
    let Some(dt) = ctx.datatypes_by_id.get(&datatype).copied() else {
        return lr;
    };
    let mut upd_map = HashMap::new();
    for (fname, rhs) in updates {
        upd_map.insert(
            fname.as_str(),
            (lower_expr(ctx, rhs, env, fuel.cloned()), rhs.ty.clone()),
        );
    }
    let mut acc: Option<BoogieExpr> = None;
    for ctor in dt.ctors.iter().rev() {
        let ctor_matches = ctor
            .params
            .iter()
            .any(|p| upd_map.contains_key(p.name.as_str()));
        if !ctor_matches {
            continue;
        }
        let args: Vec<BoogieExpr> = ctor
            .params
            .iter()
            .map(|p| {
                upd_map.get(p.name.as_str()).map_or_else(
                    || BoogieExpr::app(super::dt_destructor_name(dt, &p.name), vec![lr.clone()]),
                    |(val, rhs_ty)| ctx.coerce_to_expected_sort(val.clone(), rhs_ty, &p.ty),
                )
            })
            .collect();
        let rebuilt = apply_or_var(format!("{}.{}", dt.boogie_name, ctor.name), args);
        acc = Some(match acc {
            None => rebuilt,
            Some(else_e) => BoogieExpr::Ite(
                Box::new(BoogieExpr::app(
                    format!("is#{}.{}", dt.boogie_name, ctor.name),
                    vec![lr.clone()],
                )),
                Box::new(rebuilt),
                Box::new(else_e),
            ),
        });
    }
    acc.unwrap_or(lr)
}

fn ensure_handle_arity_decl(
    seen: &mut std::collections::BTreeSet<usize>,
    decls: &mut Vec<BoogieDecl>,
    prefix: &str,
    arity: usize,
    ret: BoogieSort,
) -> String {
    let name = format!("{prefix}#{arity}");
    if seen.insert(arity) {
        let mut params = vec![
            ("heap".to_owned(), BoogieSort::Heap),
            ("h".to_owned(), BoogieSort::Handle),
        ];
        for i in 0..arity {
            params.push((format!("a{i}"), BoogieSort::Box));
        }
        decls.push(BoogieDecl::Function {
            name: name.clone(),
            params,
            ret,
            body: None,
            uses: vec![name.clone()],
        });
    }
    name
}

pub(super) fn ensure_apply_decl(ctx: &mut LowerCtx<'_>, arity: usize) -> String {
    // `#canCall` of an application is `Requires`.
    ensure_requires_decl(ctx, arity);
    ensure_handle_arity_decl(
        &mut ctx.apply_arities,
        &mut ctx.decls,
        "Apply",
        arity,
        BoogieSort::Box,
    )
}

pub(super) fn ensure_requires_decl(ctx: &mut LowerCtx<'_>, arity: usize) -> String {
    ensure_handle_arity_decl(
        &mut ctx.requires_arities,
        &mut ctx.decls,
        "Requires",
        arity,
        BoogieSort::Bool,
    )
}

/// Declares the selectors used by arrow type constraints and frame facts.
pub(super) fn ensure_partial_arrow_decls(ctx: &mut LowerCtx<'_>) {
    for arity in std::mem::take(ctx.partial_arrow_arities.get_mut()) {
        ensure_apply_decl(ctx, arity);
    }
    for arity in std::mem::take(ctx.reading_arrow_arities.get_mut()) {
        ensure_apply_decl(ctx, arity);
        ensure_reads_decl(ctx, arity);
    }
}

pub(crate) fn ensure_reads_decl(ctx: &mut LowerCtx<'_>, arity: usize) -> String {
    ensure_handle_arity_decl(
        &mut ctx.reads_arities,
        &mut ctx.decls,
        "Reads",
        arity,
        BoogieSort::Set,
    )
}

/// The value of `f.requires` or `f.reads` captures the function, not the
/// current heap. Each application supplies its own heap and arguments.
fn lower_member_handle(
    ctx: &mut LowerCtx<'_>,
    arity: usize,
    member: &str,
    value: BoogieExpr,
) -> BoogieExpr {
    let is_requires = member == "requires";
    let selector = if is_requires { "Requires" } else { "Reads" };
    let name = format!("{selector}{arity}#Handle");
    let result = BoogieExpr::app(&name, vec![value]);
    if !ctx.member_handles.insert(name.clone()) {
        return result;
    }
    let apply = ensure_apply_decl(ctx, arity);
    let requires = ensure_requires_decl(ctx, arity);
    let reads = ensure_reads_decl(ctx, arity);
    ctx.decls.push(BoogieDecl::Function {
        name: name.clone(),
        params: vec![("f".to_owned(), BoogieSort::Handle)],
        ret: BoogieSort::Handle,
        body: None,
        uses: vec![name.clone()],
    });
    let mut vars = vec![
        ("$heap".to_owned(), BoogieSort::Heap),
        ("$f".to_owned(), BoogieSort::Handle),
    ];
    let mut base = vec![BoogieExpr::var("$heap"), BoogieExpr::var("$f")];
    for i in 0..arity {
        let formal = format!("$arg{i}");
        base.push(BoogieExpr::var(&formal));
        vars.push((formal, BoogieSort::Box));
    }
    let mut projected = base.clone();
    projected[1] = BoogieExpr::app(&name, vec![base[1].clone()]);
    let pre = BoogieExpr::app(&requires, base.clone());
    let frame = BoogieExpr::app(&reads, base);
    let (output, domain) = if is_requires {
        (
            ctx.box_expr(pre.clone(), &Ty::Bool),
            BoogieExpr::BoolLit(true),
        )
    } else {
        let set = Ty::Set(Box::new(Ty::Object { nullable: true }));
        (ctx.box_expr(frame.clone(), &set), pre.clone())
    };
    for (symbol, value) in [(&apply, output), (&requires, domain), (&reads, frame)] {
        let lhs = BoogieExpr::app(symbol, projected.clone());
        let equality = BoogieExpr::eq(lhs.clone(), value);
        // The projected function's read set is specified only inside
        // the original function's domain, even for f.requires.
        let body = if symbol == &reads {
            BoogieExpr::implies(pre.clone(), equality)
        } else {
            equality
        };
        ctx.decls.push(BoogieDecl::GatedAxiom {
            expr: BoogieExpr::forall(vars.clone(), vec![vec![lhs]], None, body),
            gate: name.clone(),
            uses: vec![symbol.clone()],
        });
    }
    result
}

fn is_fresh_ref_expr(old_h: &BoogieExpr, r: BoogieExpr) -> BoogieExpr {
    BoogieExpr::and(
        BoogieExpr::neq(r.clone(), BoogieExpr::var("null")),
        BoogieExpr::not(is_allocated_ref(old_h, r)),
    )
}

fn collect_set_diff(mut expr: &TypedExpr) -> (&TypedExpr, Vec<&TypedExpr>) {
    let mut subs = Vec::new();
    while let TypedExprKind::Binary {
        op: BinOp::Sub,
        left,
        right,
    } = &expr.kind
        && matches!(expr.ty.unwrap_subset_base(), Ty::Set(_) | Ty::ISet(_))
    {
        subs.push(right.as_ref());
        expr = left.as_ref();
    }
    subs.reverse();
    (expr, subs)
}

fn lower_fresh_set<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    outer_subs: &[&TypedExpr],
    old_h: &BoogieExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let (base, mut subs) = collect_set_diff(expr);
    let mut combined_subs = outer_subs.to_vec();
    combined_subs.append(&mut subs);
    if let TypedExprKind::Binary {
        op: BinOp::Add,
        left,
        right,
    } = &base.kind
        && matches!(base.ty.unwrap_subset_base(), Ty::Set(_) | Ty::ISet(_))
    {
        let lf = lower_fresh_set(ctx, left, &combined_subs, old_h, env, fuel.clone());
        let rf = lower_fresh_set(ctx, right, &combined_subs, old_h, env, fuel);
        return BoogieExpr::and(lf, rf);
    }
    if let TypedExprKind::SetDisplay { elems, .. } = &base.kind {
        let lowered_subs: Vec<BoogieExpr> = combined_subs
            .iter()
            .map(|ex| lower_expr(ctx, ex, env, fuel.clone()))
            .collect();
        let mut acc = BoogieExpr::BoolLit(true);
        for elem in elems {
            let le = lower_expr(ctx, elem, env, fuel.clone());
            let f = is_fresh_ref_expr(old_h, le.clone());
            let guarded = if lowered_subs.is_empty() {
                f
            } else {
                let bo = BoogieExpr::app("Box_Ref", vec![le]);
                let mut not_in = BoogieExpr::BoolLit(true);
                for lex in &lowered_subs {
                    not_in = BoogieExpr::and(
                        not_in,
                        BoogieExpr::not(BoogieExpr::Select(
                            Box::new(lex.clone()),
                            Box::new(bo.clone()),
                        )),
                    );
                }
                BoogieExpr::implies(not_in, f)
            };
            acc = BoogieExpr::and(acc, guarded);
        }
        return acc;
    }
    let lb = lower_expr(ctx, base, env, fuel.clone());
    let o = BoogieExpr::var("$o");
    let bo = BoogieExpr::app("Box_Ref", vec![o.clone()]);
    let pos_mem = BoogieExpr::Select(Box::new(lb), Box::new(bo.clone()));
    let mut guard = pos_mem.clone();
    for ex in &combined_subs {
        let lex = lower_expr(ctx, ex, env, fuel.clone());
        guard = BoogieExpr::and(
            guard,
            BoogieExpr::not(BoogieExpr::Select(Box::new(lex), Box::new(bo.clone()))),
        );
    }
    BoogieExpr::forall(
        vec![("$o".to_owned(), BoogieSort::Ref)],
        vec![vec![pos_mem]],
        None,
        BoogieExpr::implies(guard, is_fresh_ref_expr(old_h, o)),
    )
}

fn active_type_tag_vars(ctx: &LowerCtx<'_>) -> Vec<String> {
    let mut names: Vec<String> = ctx
        .active_type_param_tags
        .values()
        .filter_map(|e| match e {
            BoogieExpr::Var(n) => Some(n.clone()),
            _ => None,
        })
        .collect();
    names.sort();
    names.dedup();
    names
}

fn build_reads_set_from_frames(frames: &[(BoogieExpr, Ty)]) -> Option<BoogieExpr> {
    let mut set_exprs = Vec::new();
    let mut ref_exprs = Vec::new();
    for (lr, fty) in frames {
        match fty.unwrap_newtype_and_subset_base() {
            Ty::Set(_) | Ty::ISet(_) => set_exprs.push(lr.clone()),
            Ty::Seq(_) | Ty::MultiSet(_) => return None,
            _ => ref_exprs.push(lr.clone()),
        }
    }
    let mut acc = set_exprs
        .into_iter()
        .reduce(|a, b| BoogieExpr::app("Set#Union", vec![a, b]));
    for rf in ref_exprs {
        let base = acc.unwrap_or_else(|| BoogieExpr::app("Set#Empty", Vec::new()));
        acc = Some(BoogieExpr::app(
            "Set#UnionOne",
            vec![base, BoogieExpr::app("Box_Ref", vec![rf])],
        ));
    }
    Some(acc.unwrap_or_else(|| BoogieExpr::app("Set#Empty", Vec::new())))
}

/// The object or the collection of objects of a frame expression, with its type.
pub(super) fn lower_frame_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    frame: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> (BoogieExpr, Ty) {
    match &frame.kind {
        TypedExprKind::MemLoc {
            receiver: Some(rec),
            ..
        } => (lower_expr(ctx, rec, env, fuel), rec.ty.clone()),
        TypedExprKind::MemLoc { receiver: None, .. } => {
            let this = ctx.cur_this.clone();
            (
                this.unwrap_or_else(|| BoogieExpr::var("null")),
                Ty::Object { nullable: false },
            )
        }
        _ => (lower_expr(ctx, frame, env, fuel), frame.ty.clone()),
    }
}

/// The value of a memory location, an object and a field. Only equal locations are of interest.
fn lower_memory_location<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let (object, _) = lower_frame_expr(ctx, expr, env, fuel.cloned());
    let TypedExprKind::MemLoc {
        receiver,
        field,
        indices,
    } = &expr.kind
    else {
        return object;
    };
    if !matches!(expr.ty, Ty::Tuple(_)) {
        return object;
    }
    let (object, place) = match (receiver, indices.as_slice()) {
        // Two activations of a method have different variables, which this does not tell.
        (None, [local]) if matches!(local.kind, TypedExprKind::Local(..)) => {
            let TypedExprKind::Local(id, _) = &local.kind else {
                return object;
            };
            (
                BoogieExpr::var("null"),
                BoogieExpr::int(-1 - i64::from(id.0)),
            )
        }
        _ => {
            let place = match field {
                Some(_) => {
                    let name = crate::lower::stmt::frame_field(ctx, None, expr);
                    ctx.location_tag(&name.unwrap_or_default())
                }
                None => BoogieExpr::int(0),
            };
            let place = indices.iter().fold(place, |place, i| {
                let i = lower_expr(ctx, i, env, fuel.cloned());
                BoogieExpr::app("$MemLocIndex", vec![place, i])
            });
            (object, place)
        }
    };
    BoogieExpr::app("$MemLoc", vec![object, place])
}

#[allow(clippy::too_many_arguments)]
fn emit_handle_reads_axiom<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    reads_arity: usize,
    qvars: Vec<(String, BoogieSort)>,
    apply_args: Vec<BoogieExpr>,
    precondition: &BoogieExpr,
    reads: &[TypedExpr],
    reads_star: bool,
    axiom_env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    mut base_uses: Vec<String>,
) {
    let reads_fn = ensure_reads_decl(ctx, reads_arity);
    base_uses.push(reads_fn.clone());
    if reads_star {
        return;
    }
    let reads_call = BoogieExpr::app(&reads_fn, apply_args);
    // A declared frame can itself read mutable fields. Its expression
    // was checked only under the function's precondition. Defining it in
    // every heap can contradict frame stability when the call is invalid.
    let define = |fact| {
        if reads.is_empty() || matches!(precondition, BoogieExpr::BoolLit(true)) {
            fact
        } else {
            BoogieExpr::implies(precondition.clone(), fact)
        }
    };
    let frames: Vec<(BoogieExpr, Ty)> = reads
        .iter()
        .map(|r| lower_frame_expr(ctx, r, axiom_env, fuel.cloned()))
        .collect();
    if let Some(set_expr) = build_reads_set_from_frames(&frames) {
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                qvars,
                vec![vec![reads_call.clone()]],
                None,
                define(BoogieExpr::eq(reads_call, set_expr)),
            ),
            uses: base_uses,
        });
    } else {
        let mut rq = qvars;
        rq.push(("$o".to_owned(), BoogieSort::Ref));
        let o = BoogieExpr::var("$o");
        let mem = BoogieExpr::Select(
            Box::new(reads_call),
            Box::new(BoogieExpr::app("Box_Ref", vec![o.clone()])),
        );
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                rq,
                vec![vec![mem.clone()]],
                None,
                define(BoogieExpr::bin(
                    BBinOp::Equiv,
                    mem,
                    obj_in_lowered_frames(ctx, &o, &frames),
                )),
            ),
            uses: base_uses,
        });
    }
}

fn emit_unboxed_fn_handle_axiom(
    ctx: &mut LowerCtx<'_>,
    f: &bayleaf_resolve::FunctionHir,
    handle_fn: &str,
    apply_fn: &str,
    cap_params: &[(String, BoogieSort)],
    tag_exprs: &[BoogieExpr],
) {
    let mut u_qvars = cap_params.to_vec();
    let mut u_apply_args = vec![
        BoogieExpr::var("$OneHeap"),
        apply_or_var(handle_fn, param_vars(cap_params)),
    ];
    let mut u_fn_args = Vec::new();
    if f.is_recursive {
        u_fn_args.push(one_fuel());
    }
    if crate::lower::decls::is_twostate_fn(f) {
        u_fn_args.push(BoogieExpr::var("$Heap_old"));
    }
    if ctx.heap_funcs.contains(&f.id) {
        u_fn_args.push(BoogieExpr::var("$Heap"));
    }
    u_fn_args.extend(tag_exprs.iter().cloned());
    if cap_params.iter().any(|(n, _)| n == "self") {
        u_fn_args.push(BoogieExpr::var("self"));
    }
    for (idx, p) in f.params.iter().enumerate() {
        let pname = format!("lu_{idx}");
        u_qvars.push((pname.clone(), ctx.sort_of_ty(&p.ty)));
        let pv = BoogieExpr::var(pname);
        u_apply_args.push(ctx.box_expr(pv.clone(), &p.ty));
        u_fn_args.push(pv);
    }
    let u_apply_call = BoogieExpr::app(apply_fn, u_apply_args);
    let u_f_call = BoogieExpr::app(&f.boogie_name, u_fn_args);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            u_qvars,
            vec![vec![u_f_call.clone()]],
            None,
            BoogieExpr::eq(u_apply_call, ctx.box_expr(u_f_call, &f.return_ty)),
        ),
        uses: vec![
            handle_fn.to_owned(),
            apply_fn.to_owned(),
            f.boogie_name.clone(),
        ],
    });
}

#[allow(clippy::too_many_arguments)]
fn emit_fn_handle_member_axioms(
    ctx: &mut LowerCtx<'_>,
    f: &bayleaf_resolve::FunctionHir,
    handle_fn: &str,
    cap_params: &[(String, BoogieSort)],
    tag_exprs: &[BoogieExpr],
    qvars: Vec<(String, BoogieSort)>,
    apply_args: Vec<BoogieExpr>,
    fn_args: Vec<BoogieExpr>,
    req_args: Vec<BoogieExpr>,
    param_env: &HashMap<LocalId, BoogieExpr>,
    base_uses: Vec<String>,
) {
    let apply_fn = ensure_apply_decl(ctx, f.params.len());
    let apply_call = BoogieExpr::app(&apply_fn, apply_args.clone());
    let f_call = BoogieExpr::app(&f.boogie_name, fn_args);
    let mut apply_uses = base_uses.clone();
    apply_uses.extend([apply_fn.clone(), f.boogie_name.clone()]);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars.clone(),
            vec![vec![apply_call.clone()]],
            None,
            BoogieExpr::eq(apply_call, ctx.box_expr(f_call, &f.return_ty)),
        ),
        uses: apply_uses,
    });
    if !f.params.is_empty() && !ctx.heap_funcs.contains(&f.id) {
        emit_unboxed_fn_handle_axiom(ctx, f, handle_fn, &apply_fn, cap_params, tag_exprs);
    }

    let req_fn = ensure_requires_decl(ctx, f.params.len());
    let req_call = BoogieExpr::app(&req_fn, apply_args.clone());
    let f_req_name = format!("{}#requires", f.boogie_name);
    let f_req_call = BoogieExpr::app(&f_req_name, req_args);
    let mut req_uses = base_uses.clone();
    req_uses.extend([req_fn, f_req_name]);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars.clone(),
            vec![vec![req_call.clone()]],
            None,
            BoogieExpr::eq(req_call, f_req_call.clone()),
        ),
        uses: req_uses,
    });

    emit_handle_reads_axiom(
        ctx,
        f.params.len(),
        qvars,
        apply_args,
        &f_req_call,
        &f.reads,
        f.reads_star,
        param_env,
        None,
        base_uses,
    );
}

/// `assigned(x)` is the definite-assignment tracker of `x`. A variable without a tracker always has
/// a value: Dafny 4.11.0 stops with an internal error there, except for members.
fn lower_assigned_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    operand: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let (receiver, name) = match &operand.kind {
        TypedExprKind::Local(tracker, _) => {
            return env
                .get(tracker)
                .cloned()
                .unwrap_or(BoogieExpr::BoolLit(true));
        }
        TypedExprKind::FieldRead {
            receiver, field, ..
        } => (receiver, field),
        TypedExprKind::ConstRef(_, name, Some(receiver), _) => (receiver, name),
        _ => return BoogieExpr::BoolLit(true),
    };
    let Some(dvar) = ctx.ctor_defass_fields.get(name).cloned() else {
        return BoogieExpr::BoolLit(true);
    };
    let receiver = lower_expr(ctx, receiver, env, fuel);
    if ctx.cur_this.as_ref() == Some(&receiver) {
        BoogieExpr::var(dvar)
    } else {
        BoogieExpr::BoolLit(true)
    }
}

fn lower_allocated_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    inner: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    if ctx.is_no_references_ty(&inner.ty) {
        return BoogieExpr::BoolLit(true);
    }
    let le = lower_expr(ctx, inner, env, fuel);
    let heap = ctx.cur_heap.clone();
    lower_allocated_val(ctx, le, &inner.ty, &heap)
}

pub(crate) fn lower_allocated_val(
    ctx: &mut LowerCtx<'_>,
    val: BoogieExpr,
    ty: &Ty,
    heap: &BoogieExpr,
) -> BoogieExpr {
    if ctx.is_no_references_ty(ty) {
        return BoogieExpr::BoolLit(true);
    }
    if ctx.is_ref_ty(ty) {
        return BoogieExpr::or(
            BoogieExpr::eq(val.clone(), BoogieExpr::var("null")),
            is_allocated_ref(heap, val),
        );
    }
    if let Some(ac) = ctx.alloc_constraint(&val, ty, heap) {
        return ac;
    }
    match ty.unwrap_subset_base() {
        Ty::Seq(inner) => {
            let i = BoogieExpr::var("$i");
            let elem = ctx.unbox_expr(
                BoogieExpr::app("Seq#Index", vec![val.clone(), i.clone()]),
                inner,
            );
            let cond = lower_allocated_val(ctx, elem, inner, heap);
            let bounds = index_in_range(i, BoogieExpr::app("Seq#Length", vec![val]));
            BoogieExpr::forall(
                vec![("$i".to_owned(), BoogieSort::Int)],
                Vec::new(),
                None,
                BoogieExpr::implies(bounds, cond),
            )
        }
        Ty::Set(inner) | Ty::ISet(inner) => {
            let bx = BoogieExpr::var("$bx");
            let mem = BoogieExpr::Select(Box::new(val), Box::new(bx.clone()));
            let elem = ctx.unbox_expr(bx, inner);
            let cond = lower_allocated_val(ctx, elem, inner, heap);
            BoogieExpr::forall(
                vec![("$bx".to_owned(), BoogieSort::Box)],
                vec![vec![mem.clone()]],
                None,
                BoogieExpr::implies(mem, cond),
            )
        }
        _ => {
            ctx.ensure_is_alloc_box_decl();
            let bx = ctx.box_expr(val, ty);
            BoogieExpr::app("$IsAllocBox", vec![heap.clone(), bx])
        }
    }
}

fn arrow_depth(ty: &Ty) -> usize {
    match ty.unwrap_subset_base() {
        Ty::Arrow { ret, .. } => 1 + arrow_depth(ret),
        _ => 0,
    }
}

pub(crate) fn is_function_value_ref(
    f: &bayleaf_resolve::FunctionHir,
    type_args: &[Ty],
    expr_ty: &Ty,
    args: &[TypedExpr],
) -> bool {
    if !args.is_empty() {
        return false;
    }
    let Ty::Arrow { params, .. } = expr_ty.unwrap_subset_base() else {
        return false;
    };
    if params.len() != f.params.len() {
        return false;
    }
    if !f.params.is_empty() {
        return true;
    }
    let subst_ret = if f.type_params.is_empty() || type_args.is_empty() {
        f.return_ty.clone()
    } else {
        let mapping: Vec<(u32, Ty)> = f
            .type_params
            .iter()
            .zip(type_args.iter())
            .map(|(tp, ta)| (tp.id, ta.clone()))
            .collect();
        f.return_ty.substitute_params(&mapping)
    };
    arrow_depth(expr_ty) > arrow_depth(&subst_ret)
}

fn declare_handle_symbol(
    ctx: &mut LowerCtx<'_>,
    handle_fn: &str,
    cap_params: &[(String, BoogieSort)],
    cap_args: Vec<BoogieExpr>,
    base_uses: Vec<String>,
) -> BoogieExpr {
    if cap_args.is_empty() {
        ctx.decls.push(BoogieDecl::Const {
            name: handle_fn.to_owned(),
            sort: BoogieSort::Handle,
            unique: false,
            uses: base_uses,
        });
        BoogieExpr::var(handle_fn)
    } else {
        ctx.decls.push(BoogieDecl::Function {
            name: handle_fn.to_owned(),
            params: cap_params.to_vec(),
            ret: BoogieSort::Handle,
            body: None,
            uses: base_uses,
        });
        BoogieExpr::app(handle_fn, cap_args)
    }
}

struct FnHandleCaps {
    cap_params: Vec<(String, BoogieSort)>,
    cap_args: Vec<BoogieExpr>,
    tag_exprs: Vec<BoogieExpr>,
    has_self: bool,
    uses_heap: bool,
    is_twostate: bool,
}

fn build_fn_handle_caps(
    ctx: &LowerCtx<'_>,
    f: &bayleaf_resolve::FunctionHir,
    owner_args: &[Ty],
    type_args: &[Ty],
    lrec: Option<(BoogieExpr, &Ty)>,
) -> FnHandleCaps {
    let mut cap_params = Vec::new();
    let mut cap_args = Vec::new();
    let has_self = if let (Some(tp), Some((rec_val, rec_ty))) = (&f.this_param, lrec) {
        cap_params.push(("self".to_owned(), ctx.sort_of_ty(&tp.ty)));
        cap_args.push(ctx.coerce_to_expected_sort(rec_val, rec_ty, &tp.ty));
        true
    } else {
        false
    };
    let mut tag_exprs = ctx.fn_tag_args(f, owner_args, type_args);
    for (i, ta) in owner_args.iter().chain(type_args).enumerate() {
        // The tag is a function of the enclosing `this`: the handle takes the tag itself.
        if i < tag_exprs.len() && ctx.owner_tag_mentions_this(ta) {
            let tname = format!("$tag_{i}");
            cap_params.push((tname.clone(), BoogieSort::Int));
            cap_args.push(std::mem::replace(&mut tag_exprs[i], BoogieExpr::var(tname)));
        }
    }
    for tname in active_type_tag_vars(ctx) {
        if tag_exprs
            .iter()
            .any(|e| boogie_expr_mentions_var(e, &tname))
        {
            cap_params.push((tname.clone(), BoogieSort::Int));
            cap_args.push(BoogieExpr::var(tname));
        }
    }
    let uses_heap = ctx.heap_funcs.contains(&f.id);
    let is_twostate = crate::lower::decls::is_twostate_fn(f);
    if is_twostate {
        cap_params.push(("$Heap_old".to_owned(), BoogieSort::Heap));
        cap_args.push(ctx.old_heap.clone());
    }
    FnHandleCaps {
        cap_params,
        cap_args,
        tag_exprs,
        has_self,
        uses_heap,
        is_twostate,
    }
}

struct FnHandleCallArgs {
    qvars: Vec<(String, BoogieSort)>,
    apply_args: Vec<BoogieExpr>,
    fn_args: Vec<BoogieExpr>,
    req_args: Vec<BoogieExpr>,
    param_env: HashMap<LocalId, BoogieExpr>,
}

fn prepare_fn_handle_call_args(
    ctx: &LowerCtx<'_>,
    f: &bayleaf_resolve::FunctionHir,
    handle_fn: &str,
    caps: &FnHandleCaps,
) -> FnHandleCallArgs {
    let mut qvars = caps.cap_params.clone();
    qvars.push(("$Heap".to_owned(), BoogieSort::Heap));
    let mut apply_args = vec![
        BoogieExpr::var("$Heap"),
        apply_or_var(handle_fn, param_vars(&caps.cap_params)),
    ];
    let (mut fn_args, mut req_args) = (Vec::new(), Vec::new());
    if f.is_recursive {
        fn_args.push(one_fuel());
    }
    if caps.is_twostate {
        fn_args.push(BoogieExpr::var("$Heap_old"));
        req_args.push(BoogieExpr::var("$Heap_old"));
    }
    if caps.uses_heap {
        fn_args.push(BoogieExpr::var("$Heap"));
        req_args.push(BoogieExpr::var("$Heap"));
    }
    fn_args.extend(caps.tag_exprs.iter().cloned());
    req_args.extend(caps.tag_exprs.iter().cloned());
    let mut param_env = HashMap::new();
    if caps.has_self {
        fn_args.push(BoogieExpr::var("self"));
        req_args.push(BoogieExpr::var("self"));
        if let Some(tp) = &f.this_param {
            param_env.insert(tp.id, BoogieExpr::var("self"));
        }
    }
    for (idx, p) in f.params.iter().enumerate() {
        let bvar_name = format!("la_{idx}");
        qvars.push((bvar_name.clone(), BoogieSort::Box));
        let bv = BoogieExpr::var(bvar_name);
        let unboxed = ctx.unbox_expr(bv.clone(), &p.ty);
        param_env.insert(p.id, unboxed.clone());
        fn_args.push(unboxed.clone());
        req_args.push(unboxed);
        apply_args.push(bv);
    }
    FnHandleCallArgs {
        qvars,
        apply_args,
        fn_args,
        req_args,
        param_env,
    }
}

fn lower_function_handle(
    ctx: &mut LowerCtx<'_>,
    f: &bayleaf_resolve::FunctionHir,
    owner_args: &[Ty],
    type_args: &[Ty],
    lrec: Option<(BoogieExpr, &Ty)>,
) -> BoogieExpr {
    let caps = build_fn_handle_caps(ctx, f, owner_args, type_args, lrec);
    let key = (
        f.id,
        format!("{:?}|{:?}", caps.tag_exprs, caps.cap_params),
        caps.has_self,
    );
    if let Some(existing) = ctx.fn_handles.get(&key).cloned() {
        return apply_or_var(existing, caps.cap_args);
    }
    let handle_fn = ctx.fresh_var("FnHandle");
    ctx.fn_handles.insert(key, handle_fn.clone());
    ctx.note_handle_type(&handle_fn, f, owner_args, type_args);
    let base_uses = vec![handle_fn.clone()];
    let handle_expr = declare_handle_symbol(
        ctx,
        &handle_fn,
        &caps.cap_params,
        caps.cap_args.clone(),
        base_uses.clone(),
    );
    let call_args = prepare_fn_handle_call_args(ctx, f, &handle_fn, &caps);

    let prev_this = caps
        .has_self
        .then(|| ctx.cur_this.replace(BoogieExpr::var("self")))
        .flatten();
    let prev_old = caps
        .is_twostate
        .then(|| std::mem::replace(&mut ctx.old_heap, BoogieExpr::var("$Heap_old")));
    let prev_heap = caps
        .uses_heap
        .then(|| std::mem::replace(&mut ctx.cur_heap, BoogieExpr::var("$Heap")));
    let prev_in_scope = ctx.heap_in_scope;
    ctx.heap_in_scope = caps.uses_heap;

    emit_fn_handle_member_axioms(
        ctx,
        f,
        &handle_fn,
        &caps.cap_params,
        &caps.tag_exprs,
        call_args.qvars,
        call_args.apply_args,
        call_args.fn_args,
        call_args.req_args,
        &call_args.param_env,
        base_uses,
    );

    if let Some(pt) = prev_this {
        ctx.cur_this = Some(pt);
    }
    if let Some(po) = prev_old {
        ctx.old_heap = po;
    }
    if let Some(ph) = prev_heap {
        ctx.cur_heap = ph;
    }
    ctx.heap_in_scope = prev_in_scope;
    handle_expr
}

pub(crate) fn expr_any(expr: &TypedExpr, pred: &mut impl FnMut(&TypedExpr) -> bool) -> bool {
    if pred(expr) {
        return true;
    }
    match &expr.kind {
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Assigned(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ConstRef(_, _, Some(e), _)
        | TypedExprKind::ArrayLength { receiver: e, .. } => expr_any(e, pred),
        TypedExprKind::FpBuiltin(_, _, args) => args.iter().any(|a| expr_any(a, pred)),
        TypedExprKind::StmtExpr { stmt, expr: e } => stmt_any_expr(stmt, pred) || expr_any(e, pred),
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            receiver.as_deref().is_some_and(|r| expr_any(r, pred))
                || indices.iter().any(|i| expr_any(i, pred))
        }
        TypedExprKind::Binary { left, right, .. } => expr_any(left, pred) || expr_any(right, pred),
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            expr_any(k, pred) || expr_any(left, pred) || expr_any(right, pred)
        }
        TypedExprKind::ChainedRel { first, ops } => {
            expr_any(first, pred) || ops.iter().any(|(_, r)| expr_any(r, pred))
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. }
        | TypedExprKind::Unchanged { exprs: xs, .. }
        | TypedExprKind::NewObject { args: xs, .. } => xs.iter().any(|x| expr_any(x, pred)),
        TypedExprKind::NewArray { dims, init, .. } => {
            dims.iter().any(|d| expr_any(d, pred))
                || init.as_deref().is_some_and(|i| expr_any(i, pred))
        }
        TypedExprKind::MapDisplay { entries, .. } => entries
            .iter()
            .any(|(k, v)| expr_any(k, pred) || expr_any(v, pred)),
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            prefix_k.as_deref().is_some_and(|k| expr_any(k, pred))
                || receiver.as_deref().is_some_and(|r| expr_any(r, pred))
                || args.iter().any(|a| expr_any(a, pred))
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            expr_any(callee, pred) || args.iter().any(|a| expr_any(a, pred))
        }
        TypedExprKind::Index { receiver, indices } => {
            expr_any(receiver, pred) || indices.iter().any(|i| expr_any(i, pred))
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => expr_any(receiver, pred) || expr_any(index, pred) || expr_any(value, pred),
        TypedExprKind::Slice { .. }
        | TypedExprKind::DatatypeUpdate { .. }
        | TypedExprKind::If { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetComprehension { .. } => expr_any_compound(expr, pred),
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(_, _)
        | TypedExprKind::CharLit(_, _)
        | TypedExprKind::StringLit(_, _)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(_, _, _, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => false,
    }
}

fn stmt_any_expr(stmt: &TypedStmt, pred: &mut impl FnMut(&TypedExpr) -> bool) -> bool {
    match &stmt.kind {
        TypedStmtKind::Block(ss) | TypedStmtKind::Opaque { body: ss, .. } => {
            ss.iter().any(|s| stmt_any_expr(s, pred))
        }
        TypedStmtKind::VarDecl { init, .. } => match init {
            Some(TypedVarInit::Assign(rhs)) => rhs.iter().any(|r| match r {
                TypedAssignRhs::Expr(e) => expr_any(e, pred),
                TypedAssignRhs::Havoc(_) => false,
            }),
            Some(TypedVarInit::SuchThat { predicate: e, .. }) => expr_any(e, pred),
            None => false,
        },
        TypedStmtKind::Assign { lhs, rhs } => {
            lhs.iter().any(|l| lhs_any_expr(l, pred))
                || rhs.iter().any(|r| match r {
                    TypedAssignRhs::Expr(e) => expr_any(e, pred),
                    TypedAssignRhs::Havoc(_) => false,
                })
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            lhs.iter().any(|l| lhs_any_expr(l, pred)) || expr_any(predicate, pred)
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            expr_any(expr, pred)
                || by_block
                    .as_deref()
                    .is_some_and(|ss| ss.iter().any(|s| stmt_any_expr(s, pred)))
        }
        TypedStmtKind::Assume { expr, .. }
        | TypedStmtKind::AssumeWf { expr }
        | TypedStmtKind::Expect { expr, .. } => expr_any(expr, pred),
        TypedStmtKind::Return { values } => values.iter().any(|e| expr_any(e, pred)),
        _ => stmt_any_expr_ctrl(stmt, pred),
    }
}

fn lhs_any_expr(lhs: &TypedAssignLhs, pred: &mut impl FnMut(&TypedExpr) -> bool) -> bool {
    match lhs {
        TypedAssignLhs::Local(..) => false,
        TypedAssignLhs::Field { receiver, .. } => expr_any(receiver, pred),
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => expr_any(receiver, pred) || indices.iter().any(|i| expr_any(i, pred)),
    }
}

fn stmt_any_expr_loop(stmt: &TypedStmt, pred: &mut impl FnMut(&TypedExpr) -> bool) -> bool {
    match &stmt.kind {
        TypedStmtKind::While {
            cond,
            invariants,
            modifies,
            body,
            ..
        } => {
            cond.as_ref().is_some_and(|c| expr_any(c, pred))
                || invariants.iter().any(|inv| expr_any(&inv.expr, pred))
                || modifies.iter().any(|e| expr_any(e, pred))
                || body
                    .as_deref()
                    .is_some_and(|ss| ss.iter().any(|s| stmt_any_expr(s, pred)))
        }
        TypedStmtKind::For {
            start,
            end,
            invariants,
            modifies,
            body,
            ..
        } => {
            expr_any(start, pred)
                || end.as_ref().is_some_and(|e| expr_any(e, pred))
                || invariants.iter().any(|inv| expr_any(&inv.expr, pred))
                || modifies.iter().any(|e| expr_any(e, pred))
                || body
                    .as_deref()
                    .is_some_and(|ss| ss.iter().any(|s| stmt_any_expr(s, pred)))
        }
        _ => false,
    }
}

fn stmt_any_expr_ctrl(stmt: &TypedStmt, pred: &mut impl FnMut(&TypedExpr) -> bool) -> bool {
    match &stmt.kind {
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            cond.as_ref().is_some_and(|c| expr_any(c, pred))
                || then_branch.iter().any(|s| stmt_any_expr(s, pred))
                || else_branch
                    .as_deref()
                    .is_some_and(|s| stmt_any_expr(s, pred))
        }
        TypedStmtKind::IfCase { cases } => cases
            .iter()
            .any(|(g, b, _)| expr_any(g, pred) || b.iter().any(|s| stmt_any_expr(s, pred))),
        TypedStmtKind::While { .. } | TypedStmtKind::For { .. } => stmt_any_expr_loop(stmt, pred),
        TypedStmtKind::Match { scrutinee, cases } => {
            expr_any(scrutinee, pred)
                || cases
                    .iter()
                    .any(|c| c.body.iter().any(|s| stmt_any_expr(s, pred)))
        }
        TypedStmtKind::Forall {
            range,
            ensures,
            body,
            ..
        } => {
            range.as_ref().is_some_and(|r| expr_any(r, pred))
                || ensures.iter().any(|e| expr_any(e, pred))
                || body
                    .as_deref()
                    .is_some_and(|ss| ss.iter().any(|s| stmt_any_expr(s, pred)))
        }
        TypedStmtKind::Calc { lines, .. } => lines.iter().any(|l| {
            expr_any(&l.expr, pred)
                || l.hints
                    .iter()
                    .any(|h| h.iter().any(|s| stmt_any_expr(s, pred)))
        }),
        TypedStmtKind::Label { stmt: inner, .. } => stmt_any_expr(inner, pred),
        TypedStmtKind::MethodCall {
            receiver,
            args,
            outs,
            ..
        } => {
            receiver.as_ref().is_some_and(|r| expr_any(r, pred))
                || args.iter().any(|a| expr_any(a, pred))
                || outs.iter().any(|o| lhs_any_expr(o, pred))
        }
        TypedStmtKind::ExprStmt(e) => expr_any(e, pred),
        TypedStmtKind::Print(es)
        | TypedStmtKind::Yield(es)
        | TypedStmtKind::Modify { frames: es, .. } => es.iter().any(|e| expr_any(e, pred)),
        TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Block(_)
        | TypedStmtKind::Opaque { .. }
        | TypedStmtKind::VarDecl { .. }
        | TypedStmtKind::Assign { .. }
        | TypedStmtKind::AssignSuchThat { .. }
        | TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Return { .. } => false,
    }
}

fn expr_any_compound(expr: &TypedExpr, pred: &mut impl FnMut(&TypedExpr) -> bool) -> bool {
    match &expr.kind {
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            expr_any(receiver, pred)
                || start.as_deref().is_some_and(|s| expr_any(s, pred))
                || end.as_ref().is_some_and(|e| expr_any(e, pred))
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => expr_any(receiver, pred) || updates.iter().any(|(_, v)| expr_any(v, pred)),
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => expr_any(cond, pred) || expr_any(then_branch, pred) || expr_any(else_branch, pred),
        TypedExprKind::Let { rhs, body, .. } => {
            rhs.iter().any(|r| expr_any(r, pred)) || expr_any(body, pred)
        }
        TypedExprKind::Match { scrutinee, cases } => {
            expr_any(scrutinee, pred) || cases.iter().any(|c| expr_any(&c.body, pred))
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            range.as_deref().is_some_and(|r| expr_any(r, pred)) || expr_any(body, pred)
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            requires.iter().any(|r| expr_any(r, pred))
                || reads.iter().any(|r| expr_any(r, pred))
                || expr_any(body, pred)
        }
        TypedExprKind::SeqComprehension { len, init } => {
            expr_any(len, pred) || expr_any(init, pred)
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => {
            range.as_deref().is_some_and(|r| expr_any(r, pred))
                || term.as_deref().is_some_and(|t| expr_any(t, pred))
                || map_val.as_deref().is_some_and(|v| expr_any(v, pred))
        }
        _ => false,
    }
}

/// True if the lowered form of `expr` can refer to `this`, directly or in a type tag.
fn expr_mentions_this(ctx: &LowerCtx<'_>, expr: &TypedExpr) -> bool {
    expr_any(expr, &mut |e| match &e.kind {
        TypedExprKind::This => true,
        TypedExprKind::IsType { target, .. } => ctx.owner_tag_mentions_this(target),
        TypedExprKind::ConstRef(id, _, _, owner_args) => {
            ctx.consts_by_id.get(id).is_some_and(|c| {
                !ctx.owner_tag_params(c.enclosing_type, c.is_static)
                    .is_empty()
            }) && owner_args.iter().any(|t| ctx.owner_tag_mentions_this(t))
        }
        TypedExprKind::FunctionCall {
            func, owner_args, ..
        } => {
            ctx.functions_by_id.get(func).is_some_and(|f| {
                !ctx.owner_tag_params(f.enclosing_datatype, f.is_static)
                    .is_empty()
            }) && owner_args.iter().any(|t| ctx.owner_tag_mentions_this(t))
        }
        _ => false,
    })
}

fn expr_mentions_heap(expr: &TypedExpr, heap_funcs: &HashSet<DefId>) -> bool {
    expr_any(expr, &mut |e| match &e.kind {
        TypedExprKind::FieldRead { .. }
        | TypedExprKind::Old { .. }
        | TypedExprKind::Fresh { .. }
        | TypedExprKind::Allocated(_)
        | TypedExprKind::Assigned(_)
        | TypedExprKind::Unchanged { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. } => true,
        TypedExprKind::Index { receiver, .. }
        | TypedExprKind::IndexUpdate { receiver, .. }
        | TypedExprKind::Slice { receiver, .. } => {
            matches!(receiver.ty.unwrap_subset_base(), Ty::Array { .. })
        }
        TypedExprKind::FunctionCall { func, .. } => heap_funcs.contains(func),
        TypedExprKind::Apply { callee, .. }
        | TypedExprKind::SeqComprehension { init: callee, .. }
        | TypedExprKind::ArrowRequires { callee, .. }
        | TypedExprKind::ArrowReads { callee, .. } => matches!(
            callee.ty.unwrap_subset_base(),
            Ty::Arrow {
                kind: ArrowKind::Total,
                ..
            }
        ),
        _ => false,
    })
}

#[allow(clippy::too_many_arguments)]
fn lower_lambda_cached(
    ctx: &LowerCtx<'_>,
    key: &crate::lower::LambdaCaptureKey,
    captured: &[(LocalId, (BoogieExpr, Ty))],
    tag_vars: &[String],
    cap_this: bool,
    cap_ly: bool,
    fuel: Option<&BoogieExpr>,
    old_heaps: &OldHeapCaps,
) -> Option<BoogieExpr> {
    let existing = ctx.lambda_handles.get(key).cloned()?;
    let mut args: Vec<BoogieExpr> = captured.iter().map(|(_, (e, _))| e.clone()).collect();
    for tname in tag_vars {
        args.push(BoogieExpr::var(tname));
    }
    if cap_this && let Some(te) = &ctx.cur_this {
        args.push(te.clone());
    }
    if cap_ly && let Some(f) = fuel {
        args.push(f.clone());
    }
    args.extend(old_heaps.args.iter().cloned());
    Some(apply_or_var(existing, args))
}

#[allow(clippy::too_many_arguments)]
fn emit_lambda_member_axioms<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    handle_fn: &str,
    params: &[VarDeclHir],
    requires: &[TypedExpr],
    reads: &[TypedExpr],
    reads_star: bool,
    body: &TypedExpr,
    cap_params: &[(String, BoogieSort)],
    axiom_env: &HashMap<LocalId, BoogieExpr, S>,
    canon_fuel: Option<&BoogieExpr>,
    base_uses: Vec<String>,
) {
    let mut qvars = cap_params.to_vec();
    // A lambda closes over its free variables and old heaps. The current
    // heap is supplied to Apply, Requires and Reads at each call.
    qvars.push(("$Heap".to_owned(), BoogieSort::Heap));
    let mut apply_args = vec![
        BoogieExpr::var("$Heap"),
        apply_or_var(handle_fn, param_vars(cap_params)),
    ];
    let mut inner_env: HashMap<LocalId, BoogieExpr> = axiom_env
        .iter()
        .map(|(lid, ev)| (*lid, ev.clone()))
        .collect();
    for (idx, p) in params.iter().enumerate() {
        let bvar_name = format!("la_{idx}");
        qvars.push((bvar_name.clone(), BoogieSort::Box));
        let bv = BoogieExpr::var(bvar_name);
        inner_env.insert(p.id, ctx.unbox_expr(bv.clone(), &p.ty));
        apply_args.push(bv);
    }

    let apply_fn = ensure_apply_decl(ctx, params.len());
    let apply_call = BoogieExpr::app(&apply_fn, apply_args.clone());
    let lbody = lower_expr(ctx, body, &inner_env, canon_fuel.cloned());
    let boxed_body = ctx.box_expr(lbody.clone(), &body.ty);
    let mut apply_uses = base_uses.clone();
    apply_uses.push(apply_fn);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars.clone(),
            vec![vec![apply_call.clone()]],
            None,
            BoogieExpr::eq(apply_call, boxed_body),
        ),
        uses: apply_uses,
    });

    let req_fn = ensure_requires_decl(ctx, params.len());
    let req_call = BoogieExpr::app(&req_fn, apply_args.clone());
    let mut req_terms: Vec<BoogieExpr> = Vec::new();
    for p in params {
        if matches!(p.ty, Ty::Nat | Ty::Subset { .. } | Ty::Newtype { .. })
            && let Some(pv) = inner_env.get(&p.id)
            && let Some(tc) = ctx.type_constraint(pv, &p.ty)
        {
            req_terms.push(tc);
        }
    }
    for r in requires {
        req_terms.push(lower_expr(ctx, r, &inner_env, canon_fuel.cloned()));
    }
    let req_expr = req_terms
        .into_iter()
        .reduce(BoogieExpr::and)
        .unwrap_or(BoogieExpr::BoolLit(true));
    let apply_call = BoogieExpr::app(ensure_apply_decl(ctx, params.len()), apply_args.clone());
    emit_lifted_can_call(
        ctx,
        handle_fn,
        cap_params,
        qvars.get(cap_params.len()..).unwrap_or_default(),
        vec![vec![apply_call], vec![req_call.clone()]],
        &BoogieExpr::implies(req_expr.clone(), lbody),
        base_uses.clone(),
    );
    let mut req_uses = base_uses.clone();
    req_uses.push(req_fn);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars.clone(),
            vec![vec![req_call.clone()]],
            None,
            BoogieExpr::implies(req_expr.clone(), req_call),
        ),
        uses: req_uses,
    });

    emit_handle_reads_axiom(
        ctx,
        params.len(),
        qvars,
        apply_args,
        &req_expr,
        reads,
        reads_star,
        &inner_env,
        canon_fuel,
        base_uses,
    );
}

/// The old heaps that a lifted expression reads. Its axiom is outside the procedure, so it takes
/// these heaps as parameters, after all others.
struct OldHeapCaps {
    params: Vec<(String, BoogieSort)>,
    args: Vec<BoogieExpr>,
    prev_old_heap: Option<BoogieExpr>,
    prev_label_heaps: Vec<(String, String)>,
}

impl OldHeapCaps {
    fn capture<'e>(ctx: &mut LowerCtx<'_>, exprs: impl IntoIterator<Item = &'e TypedExpr>) -> Self {
        let mut reads_old = false;
        let mut labels: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        for e in exprs {
            expr_any(e, &mut |sub| {
                match &sub.kind {
                    TypedExprKind::Old { at_label, .. }
                    | TypedExprKind::Fresh { at_label, .. }
                    | TypedExprKind::Unchanged { at_label, .. } => match at_label {
                        Some(l) => {
                            labels.insert(l.clone());
                        }
                        None => reads_old = true,
                    },
                    TypedExprKind::FunctionCall { func, .. } => {
                        reads_old |= ctx
                            .functions_by_id
                            .get(func)
                            .is_some_and(|f| crate::lower::decls::is_twostate_fn(f));
                    }
                    _ => {}
                }
                false
            });
        }
        let mut caps = Self {
            params: Vec::new(),
            args: Vec::new(),
            prev_old_heap: None,
            prev_label_heaps: Vec::new(),
        };
        if reads_old {
            let name = "$cap_old_heap".to_owned();
            caps.params.push((name.clone(), BoogieSort::Heap));
            let prev = std::mem::replace(&mut ctx.old_heap, BoogieExpr::var(name));
            caps.args.push(prev.clone());
            caps.prev_old_heap = Some(prev);
        }
        for label in labels {
            if let Some(prev) = ctx.label_heaps.get(&label).cloned() {
                let name = format!("$cap_lbl_{label}");
                caps.params.push((name.clone(), BoogieSort::Heap));
                caps.args.push(BoogieExpr::var(&prev));
                ctx.label_heaps.insert(label.clone(), name);
                caps.prev_label_heaps.push((label, prev));
            }
        }
        caps
    }

    fn restore(self, ctx: &mut LowerCtx<'_>) {
        if let Some(prev) = self.prev_old_heap {
            ctx.old_heap = prev;
        }
        ctx.label_heaps.extend(self.prev_label_heaps);
    }
}

struct LambdaCapsState {
    cap_params: Vec<(String, BoogieSort)>,
    cap_args: Vec<BoogieExpr>,
    axiom_env: HashMap<LocalId, BoogieExpr>,
    prev_this: Option<BoogieExpr>,
    prev_heap: Option<BoogieExpr>,
    prev_heap_in_scope: bool,
}

fn init_lambda_caps(
    ctx: &mut LowerCtx<'_>,
    captured: Vec<(LocalId, (BoogieExpr, Ty))>,
    tag_vars: Vec<String>,
    cap_this: bool,
    uses_heap: bool,
    cap_ly: bool,
    fuel: Option<&BoogieExpr>,
) -> LambdaCapsState {
    let mut cap_params = Vec::new();
    let mut cap_args = Vec::new();
    let mut axiom_env = HashMap::new();
    for (idx, (lid, (expr_val, ty))) in captured.into_iter().enumerate() {
        let cname = format!("c_{idx}");
        cap_params.push((cname.clone(), ctx.sort_of_ty(&ty)));
        cap_args.push(expr_val);
        axiom_env.insert(lid, BoogieExpr::var(cname));
    }
    for tname in tag_vars {
        cap_params.push((tname.clone(), BoogieSort::Int));
        cap_args.push(BoogieExpr::var(tname));
    }
    let prev_this = if cap_this && let Some(te) = ctx.cur_this.clone() {
        let tsort = ctx.cur_this_sort.clone().unwrap_or(BoogieSort::Ref);
        cap_params.push(("$cap_this".to_owned(), tsort));
        cap_args.push(te);
        ctx.cur_this.replace(BoogieExpr::var("$cap_this"))
    } else {
        None
    };
    let prev_heap = if uses_heap {
        Some(std::mem::replace(
            &mut ctx.cur_heap,
            BoogieExpr::var("$Heap"),
        ))
    } else {
        None
    };
    let prev_heap_in_scope = ctx.heap_in_scope;
    ctx.heap_in_scope = uses_heap;
    if cap_ly && let Some(f) = fuel {
        cap_params.push(("$cap_ly".to_owned(), BoogieSort::LayerType));
        cap_args.push(f.clone());
    }
    LambdaCapsState {
        cap_params,
        cap_args,
        axiom_env,
        prev_this,
        prev_heap,
        prev_heap_in_scope,
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_lambda_lifted<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    params: &[VarDeclHir],
    requires: &[TypedExpr],
    reads: &[TypedExpr],
    reads_star: bool,
    body: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let captured =
        crate::lower::lambda_canon::collect_captures_ordered(params, requires, reads, body, env);

    let cap_this = ctx.cur_this.is_some()
        && requires
            .iter()
            .chain(reads)
            .chain([body])
            .any(|e| expr_mentions_this(ctx, e));
    let uses_heap = requires
        .iter()
        .any(|r| expr_mentions_heap(r, &ctx.heap_funcs))
        || reads.iter().any(|r| expr_mentions_heap(r, &ctx.heap_funcs))
        || expr_mentions_heap(body, &ctx.heap_funcs);
    let cap_ly = fuel
        .as_ref()
        .is_some_and(|f| boogie_expr_mentions_var(f, "$ly"));
    let tag_vars = active_type_tag_vars(ctx);
    let key = crate::lower::lambda_canon::make_lambda_canon_key(
        ctx,
        params,
        requires,
        reads,
        body,
        &body.ty,
        &captured,
        cap_this,
        uses_heap,
        cap_ly,
        tag_vars.clone(),
    );
    let old_heaps = OldHeapCaps::capture(
        ctx,
        requires.iter().chain(reads).chain(std::iter::once(body)),
    );
    if let Some(hit) = lower_lambda_cached(
        ctx, &key, &captured, &tag_vars, cap_this, cap_ly, fuel, &old_heaps,
    ) {
        old_heaps.restore(ctx);
        return hit;
    }

    let canon_fuel = Some(if cap_ly {
        BoogieExpr::var("$cap_ly")
    } else {
        fuel.cloned().unwrap_or_else(two_fuel)
    });
    let handle_fn = ctx.fresh_var("LambdaHandle");
    ctx.lambda_handles.insert(key, handle_fn.clone());
    let mut caps = init_lambda_caps(ctx, captured, tag_vars, cap_this, uses_heap, cap_ly, fuel);
    caps.cap_params.extend(old_heaps.params.iter().cloned());
    caps.cap_args.extend(old_heaps.args.iter().cloned());

    let base_uses = vec![handle_fn.clone()];
    let handle_expr = declare_handle_symbol(
        ctx,
        &handle_fn,
        &caps.cap_params,
        caps.cap_args,
        base_uses.clone(),
    );

    emit_lambda_member_axioms(
        ctx,
        &handle_fn,
        params,
        requires,
        reads,
        reads_star,
        body,
        &caps.cap_params,
        &caps.axiom_env,
        canon_fuel.as_ref(),
        base_uses,
    );

    if let Some(pt) = caps.prev_this {
        ctx.cur_this = Some(pt);
    }
    if let Some(ph) = caps.prev_heap {
        ctx.cur_heap = ph;
    }
    ctx.heap_in_scope = caps.prev_heap_in_scope;
    old_heaps.restore(ctx);

    handle_expr
}

fn emit_seq_len_axiom(
    ctx: &mut LowerCtx<'_>,
    app: &BoogieExpr,
    qvars: Vec<(String, BoogieSort)>,
    uses: Vec<String>,
) {
    let len_var = BoogieExpr::var("n_len");
    let seq_len = BoogieExpr::app("Seq#Length", vec![app.clone()]);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars,
            vec![vec![seq_len.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), len_var.clone()),
                BoogieExpr::eq(seq_len, len_var),
            ),
        ),
        uses,
    });
}

/// `0 <= idx_i < n_len ==> Seq#Index(app, idx_i) == elem`
fn emit_seq_elem_axiom(
    ctx: &mut LowerCtx<'_>,
    app: BoogieExpr,
    mut qvars: Vec<(String, BoogieSort)>,
    elem: BoogieExpr,
    uses: Vec<String>,
) {
    let iv = BoogieExpr::var("idx_i");
    qvars.push(("idx_i".to_owned(), BoogieSort::Int));
    let seq_idx = BoogieExpr::app("Seq#Index", vec![app, iv.clone()]);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars,
            vec![vec![seq_idx.clone()]],
            None,
            BoogieExpr::implies(
                index_in_range(iv, BoogieExpr::var("n_len")),
                BoogieExpr::eq(seq_idx, elem),
            ),
        ),
        uses,
    });
}

fn lower_seq_from_handle(
    ctx: &mut LowerCtx<'_>,
    heap: BoogieExpr,
    l_len: BoogieExpr,
    l_init: BoogieExpr,
) -> BoogieExpr {
    let fn_name = "Seq#FromHandle";
    if !ctx.seq_create_emitted {
        ctx.seq_create_emitted = true;
        let apply_fn = ensure_apply_decl(ctx, 1);
        // The facts about the calls in a sequence use this function.
        ensure_requires_decl(ctx, 1);
        let uses = vec![fn_name.to_owned()];
        ctx.decls.push(BoogieDecl::Function {
            name: fn_name.to_owned(),
            params: vec![
                ("heap".to_owned(), BoogieSort::Heap),
                ("n_len".to_owned(), BoogieSort::Int),
                ("h".to_owned(), BoogieSort::Handle),
            ],
            ret: BoogieSort::Seq,
            body: None,
            uses: uses.clone(),
        });
        let h_var = BoogieExpr::var("h");
        let app = BoogieExpr::app(
            fn_name,
            vec![
                BoogieExpr::var("heap"),
                BoogieExpr::var("n_len"),
                h_var.clone(),
            ],
        );
        let qvars = vec![
            ("heap".to_owned(), BoogieSort::Heap),
            ("n_len".to_owned(), BoogieSort::Int),
            ("h".to_owned(), BoogieSort::Handle),
        ];
        emit_seq_len_axiom(ctx, &app, qvars.clone(), uses.clone());
        let elem = BoogieExpr::app(
            apply_fn,
            vec![
                BoogieExpr::var("heap"),
                h_var,
                BoogieExpr::app("Box_Int", vec![BoogieExpr::var("idx_i")]),
            ],
        );
        emit_seq_elem_axiom(ctx, app, qvars, elem, uses);
    }
    BoogieExpr::app(fn_name, vec![heap, l_len, l_init])
}

#[allow(clippy::too_many_arguments)]
fn emit_seq_gen_axioms(
    ctx: &mut LowerCtx<'_>,
    fn_name: &str,
    param_id: LocalId,
    body: &TypedExpr,
    fparams: Vec<(String, BoogieSort)>,
    qvars: Vec<(String, BoogieSort)>,
    qargs: Vec<BoogieExpr>,
    axiom_env: &mut HashMap<LocalId, BoogieExpr>,
    canon_fuel: Option<BoogieExpr>,
    uses: Vec<String>,
) {
    ctx.decls.push(BoogieDecl::Function {
        name: fn_name.to_owned(),
        params: fparams,
        ret: BoogieSort::Seq,
        body: None,
        uses: uses.clone(),
    });
    let app = BoogieExpr::app(fn_name, qargs);
    emit_seq_len_axiom(ctx, &app, qvars.clone(), uses.clone());

    axiom_env.insert(param_id, BoogieExpr::var("idx_i"));
    let elem_val = lower_expr(ctx, body, axiom_env, canon_fuel);
    let boxed_val = ctx.box_expr(elem_val, &body.ty);
    let index = BoogieExpr::var("idx_i");
    emit_lifted_can_call(
        ctx,
        fn_name,
        &qvars,
        &[("idx_i".to_owned(), BoogieSort::Int)],
        vec![vec![BoogieExpr::app(
            "Seq#Index",
            vec![app.clone(), index.clone()],
        )]],
        &BoogieExpr::implies(
            index_in_range(index, BoogieExpr::var("n_len")),
            boxed_val.clone(),
        ),
        uses.clone(),
    );
    emit_seq_elem_axiom(ctx, app, qvars, boxed_val, uses);
}

struct SeqGenCapsState {
    fparams: Vec<(String, BoogieSort)>,
    fargs: Vec<BoogieExpr>,
    qvars: Vec<(String, BoogieSort)>,
    qargs: Vec<BoogieExpr>,
    axiom_env: HashMap<LocalId, BoogieExpr>,
    prev_this: Option<BoogieExpr>,
    prev_heap: Option<BoogieExpr>,
    prev_heap_in_scope: bool,
    canon_fuel: Option<BoogieExpr>,
}

fn setup_seq_gen_caps(
    ctx: &mut LowerCtx<'_>,
    l_len: BoogieExpr,
    captured: BTreeMap<LocalId, (BoogieExpr, Ty)>,
    cap_this: bool,
    uses_heap: bool,
    cap_ly: bool,
    fuel: Option<BoogieExpr>,
) -> SeqGenCapsState {
    let mut fparams = vec![("n_len".to_owned(), BoogieSort::Int)];
    let mut fargs = vec![l_len];
    let mut axiom_env = HashMap::new();
    let mut qvars = vec![("n_len".to_owned(), BoogieSort::Int)];
    let mut qargs = vec![BoogieExpr::var("n_len")];

    for (idx, (lid, (ev, ty))) in captured.into_iter().enumerate() {
        let cname = format!("sc_{idx}");
        let sort = ctx.sort_of_ty(&ty);
        fparams.push((cname.clone(), sort.clone()));
        qvars.push((cname.clone(), sort));
        fargs.push(ev);
        qargs.push(BoogieExpr::var(&cname));
        axiom_env.insert(lid, BoogieExpr::var(cname));
    }
    for tname in active_type_tag_vars(ctx) {
        fparams.push((tname.clone(), BoogieSort::Int));
        qvars.push((tname.clone(), BoogieSort::Int));
        fargs.push(BoogieExpr::var(&tname));
        qargs.push(BoogieExpr::var(tname));
    }
    let prev_this = if cap_this && let Some(te) = ctx.cur_this.clone() {
        let tsort = ctx.cur_this_sort.clone().unwrap_or(BoogieSort::Ref);
        fparams.push(("$cap_this".to_owned(), tsort.clone()));
        qvars.push(("$cap_this".to_owned(), tsort));
        fargs.push(te);
        qargs.push(BoogieExpr::var("$cap_this"));
        ctx.cur_this.replace(BoogieExpr::var("$cap_this"))
    } else {
        None
    };
    let prev_heap = if uses_heap {
        fparams.push(("$Heap".to_owned(), BoogieSort::Heap));
        qvars.push(("$Heap".to_owned(), BoogieSort::Heap));
        fargs.push(ctx.cur_heap.clone());
        qargs.push(BoogieExpr::var("$Heap"));
        Some(std::mem::replace(
            &mut ctx.cur_heap,
            BoogieExpr::var("$Heap"),
        ))
    } else {
        None
    };
    let prev_heap_in_scope = ctx.heap_in_scope;
    ctx.heap_in_scope = uses_heap;
    let canon_fuel = if cap_ly && let Some(f) = fuel {
        fparams.push(("$cap_ly".to_owned(), BoogieSort::LayerType));
        qvars.push(("$cap_ly".to_owned(), BoogieSort::LayerType));
        fargs.push(f);
        qargs.push(BoogieExpr::var("$cap_ly"));
        Some(BoogieExpr::var("$cap_ly"))
    } else {
        Some(fuel.unwrap_or_else(two_fuel))
    };
    SeqGenCapsState {
        fparams,
        fargs,
        qvars,
        qargs,
        axiom_env,
        prev_this,
        prev_heap,
        prev_heap_in_scope,
        canon_fuel,
    }
}

fn lower_seq_comprehension<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    len: &TypedExpr,
    init: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let l_len = lower_expr(ctx, len, env, fuel.clone());
    let TypedExprKind::Lambda { params, body, .. } = &init.kind else {
        let l_init = lower_expr(ctx, init, env, fuel);
        return lower_seq_from_handle(ctx, ctx.arrow_heap(init), l_len, l_init);
    };
    if params.len() != 1 {
        let l_init = lower_expr(ctx, init, env, fuel);
        return lower_seq_from_handle(ctx, ctx.arrow_heap(init), l_len, l_init);
    }
    let p = &params[0];
    let bound = HashSet::from([p.id]);
    let mut captured = BTreeMap::new();
    collect_free_env_refs(body, &bound, env, &mut captured);

    let cap_this = ctx.cur_this.is_some() && expr_mentions_this(ctx, body);
    let uses_heap = expr_mentions_heap(body, &ctx.heap_funcs);
    let cap_ly = fuel
        .as_ref()
        .is_some_and(|f| boogie_expr_mentions_var(f, "$ly"));
    let cap_ids: Vec<LocalId> = captured.keys().copied().collect();
    let key = (init.span, cap_ids, cap_this, uses_heap, cap_ly);
    let old_heaps = OldHeapCaps::capture(ctx, [body.as_ref()]);
    if ctx.active_type_param_tags.is_empty()
        && let Some(existing) = ctx.seq_gen_handles.get(&key).cloned()
    {
        let mut fargs = vec![l_len];
        fargs.extend(captured.into_values().map(|(e, _)| e));
        if cap_this && let Some(te) = &ctx.cur_this {
            fargs.push(te.clone());
        }
        if uses_heap {
            fargs.push(ctx.cur_heap.clone());
        }
        if cap_ly && let Some(f) = &fuel {
            fargs.push(f.clone());
        }
        fargs.extend(old_heaps.args.iter().cloned());
        old_heaps.restore(ctx);
        return BoogieExpr::app(existing, fargs);
    }

    let fn_name = ctx.fresh_var("SeqGen");
    if ctx.active_type_param_tags.is_empty() {
        ctx.seq_gen_handles.insert(key, fn_name.clone());
    }
    let mut caps = setup_seq_gen_caps(ctx, l_len, captured, cap_this, uses_heap, cap_ly, fuel);
    for (name, sort) in &old_heaps.params {
        caps.fparams.push((name.clone(), sort.clone()));
        caps.qvars.push((name.clone(), sort.clone()));
        caps.qargs.push(BoogieExpr::var(name));
    }
    caps.fargs.extend(old_heaps.args.iter().cloned());
    let uses = vec![fn_name.clone()];
    emit_seq_gen_axioms(
        ctx,
        &fn_name,
        p.id,
        body,
        caps.fparams,
        caps.qvars,
        caps.qargs,
        &mut caps.axiom_env,
        caps.canon_fuel,
        uses,
    );
    if let Some(pt) = caps.prev_this {
        ctx.cur_this = Some(pt);
    }
    if let Some(ph) = caps.prev_heap {
        ctx.cur_heap = ph;
    }
    ctx.heap_in_scope = caps.prev_heap_in_scope;
    old_heaps.restore(ctx);

    BoogieExpr::app(fn_name, caps.fargs)
}

struct CompCapsState {
    fparams: Vec<(String, BoogieSort)>,
    fargs: Vec<BoogieExpr>,
    qvars: Vec<(String, BoogieSort)>,
    axiom_env: HashMap<LocalId, BoogieExpr>,
    prev_this: Option<BoogieExpr>,
    prev_heap: Option<BoogieExpr>,
    old_heaps: OldHeapCaps,
    prev_heap_in_scope: bool,
}

#[allow(clippy::too_many_lines)]
fn setup_comp_caps(
    ctx: &mut LowerCtx<'_>,
    captured: Vec<(LocalId, (BoogieExpr, Ty))>,
    tag_vars: Vec<String>,
    cap_this: bool,
    uses_heap: bool,
    cap_ly: bool,
    old_heaps: OldHeapCaps,
) -> CompCapsState {
    let mut fparams = Vec::new();
    let mut fargs = Vec::new();
    let mut qvars = Vec::new();
    let mut axiom_env = HashMap::new();
    for (idx, (lid, (ev, ty))) in captured.into_iter().enumerate() {
        let cname = format!("cc_{idx}");
        let sort = ctx.sort_of_ty(&ty);
        fparams.push((cname.clone(), sort.clone()));
        qvars.push((cname.clone(), sort));
        fargs.push(ev);
        axiom_env.insert(lid, BoogieExpr::var(cname));
    }
    for tname in tag_vars {
        fparams.push((tname.clone(), BoogieSort::Int));
        qvars.push((tname.clone(), BoogieSort::Int));
        fargs.push(BoogieExpr::var(tname));
    }
    let prev_this = if cap_this && let Some(te) = ctx.cur_this.clone() {
        let tsort = ctx.cur_this_sort.clone().unwrap_or(BoogieSort::Ref);
        fparams.push(("$cap_this".to_owned(), tsort.clone()));
        qvars.push(("$cap_this".to_owned(), tsort));
        fargs.push(te);
        ctx.cur_this.replace(BoogieExpr::var("$cap_this"))
    } else {
        None
    };
    let prev_heap = if uses_heap {
        fparams.push(("$Heap".to_owned(), BoogieSort::Heap));
        qvars.push(("$Heap".to_owned(), BoogieSort::Heap));
        fargs.push(ctx.cur_heap.clone());
        Some(std::mem::replace(
            &mut ctx.cur_heap,
            BoogieExpr::var("$Heap"),
        ))
    } else {
        None
    };
    fparams.extend(old_heaps.params.iter().cloned());
    qvars.extend(old_heaps.params.iter().cloned());
    fargs.extend(old_heaps.args.iter().cloned());
    let prev_heap_in_scope = ctx.heap_in_scope;
    ctx.heap_in_scope = uses_heap;
    if cap_ly {
        fparams.push(("$ly".to_owned(), BoogieSort::LayerType));
        qvars.push(("$ly".to_owned(), BoogieSort::LayerType));
        fargs.push(BoogieExpr::var("$ly"));
    }
    CompCapsState {
        fparams,
        fargs,
        qvars,
        axiom_env,
        prev_this,
        prev_heap,
        old_heaps,
        prev_heap_in_scope,
    }
}

#[allow(clippy::too_many_arguments)]
fn comp_cache_hit(
    ctx: &LowerCtx<'_>,
    key: &crate::lower::CompCaptureKey,
    captured: &[(LocalId, (BoogieExpr, Ty))],
    tag_vars: &[String],
    cap_this: bool,
    uses_heap: bool,
    cap_ly: bool,
) -> Option<BoogieExpr> {
    let existing = ctx.comp_handles.get(key).cloned()?;
    let mut fargs: Vec<BoogieExpr> = captured.iter().map(|(_, (e, _))| e.clone()).collect();
    for tname in tag_vars {
        fargs.push(BoogieExpr::var(tname));
    }
    if cap_this && let Some(te) = &ctx.cur_this {
        fargs.push(te.clone());
    }
    if uses_heap {
        fargs.push(ctx.cur_heap.clone());
    }
    if cap_ly {
        fargs.push(BoogieExpr::var("$ly"));
    }
    Some(apply_or_var(existing, fargs))
}

/// A lifted comprehension captures the value of a bound independent of
/// its binders. Thus `k < a.Length` and `k < n` have the same function
/// symbol, with different arguments. The VC must still prove `n == a.Length`.
/// Only lift pure size and arithmetic expressions, leaving function calls
/// and their well-formedness obligations in the comprehension.
fn capture_range_bounds<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    binders: &[VarDeclHir],
    range: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> Option<(TypedExpr, HashMap<LocalId, BoogieExpr, S>)> {
    fn visit(e: &mut TypedExpr, bound: &mut impl FnMut(&mut TypedExpr)) {
        match &mut e.kind {
            TypedExprKind::Binary {
                op: BinOp::And | BinOp::Or,
                left,
                right,
            } => {
                visit(left, bound);
                visit(right, bound);
            }
            TypedExprKind::Binary {
                op: BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge,
                left,
                right,
            } => {
                bound(left);
                bound(right);
            }
            TypedExprKind::ChainedRel { first, ops } => {
                bound(first);
                for (_, operand) in ops {
                    bound(operand);
                }
            }
            _ => {}
        }
    }
    if !expr_any(range, &mut |e| {
        matches!(
            e.kind,
            TypedExprKind::ArrayLength { .. }
                | TypedExprKind::Cardinality(_)
                | TypedExprKind::Binary {
                    op: BinOp::Add | BinOp::Sub | BinOp::Mul,
                    ..
                }
        )
    }) {
        return None;
    }
    let mut copy = range.clone();
    let mut extended = None;
    visit(&mut copy, &mut |e| {
        if !matches!(e.ty, Ty::Int | Ty::Nat)
            || matches!(e.kind, TypedExprKind::Local(..) | TypedExprKind::IntLit(_))
            || expr_any(e, &mut |part| match &part.kind {
                TypedExprKind::Local(id, _) => {
                    !env.contains_key(id) || binders.iter().any(|b| b.id == *id)
                }
                TypedExprKind::IntLit(_)
                | TypedExprKind::ArrayLength { .. }
                | TypedExprKind::Cardinality(_)
                | TypedExprKind::Binary {
                    op: BinOp::Add | BinOp::Sub | BinOp::Mul,
                    ..
                } => false,
                _ => true,
            })
        {
            return;
        }
        let values = extended.get_or_insert_with(|| env.clone());
        let Some(id) = (0..=u32::MAX)
            .rev()
            .map(LocalId)
            .find(|id| !values.contains_key(id) && !binders.iter().any(|b| b.id == *id))
        else {
            return;
        };
        values.insert(id, lower_expr(ctx, e, env, fuel.cloned()));
        e.kind = TypedExprKind::Local(id, String::new());
    });
    extended.map(|values| (copy, values))
}

#[allow(clippy::too_many_arguments)]
fn lower_set_or_map_comprehension<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    kind: CompKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: Option<&TypedExpr>,
    map_val: Option<&TypedExpr>,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let lifted = range.and_then(|r| capture_range_bounds(ctx, binders, r, env, fuel.as_ref()));
    let (range, env) = lifted.as_ref().map_or((range, env), |(r, e)| (Some(r), e));
    let exprs = [range, term, map_val];
    let captured = crate::lower::lambda_canon::collect_comp_captures_ordered(binders, exprs, env);
    let tag_vars = active_type_tag_vars(ctx);
    let cap_this = ctx.cur_this.is_some()
        && exprs
            .into_iter()
            .flatten()
            .any(|e| expr_mentions_this(ctx, e));
    let uses_heap = exprs
        .into_iter()
        .flatten()
        .any(|e| expr_mentions_heap(e, &ctx.heap_funcs))
        || (ctx.heap_in_scope
            && binders.iter().any(|b| {
                ctx.binder_alloc_constraint(&BoogieExpr::var("$x"), &b.ty, &ctx.cur_heap)
                    .is_some()
            }));
    let cap_ly = fuel
        .as_ref()
        .is_some_and(|f| boogie_expr_mentions_var(f, "$ly"));
    let old_heaps = OldHeapCaps::capture(ctx, exprs.into_iter().flatten());
    let cacheable = old_heaps.params.is_empty()
        && (fuel.is_none() || cap_ly || fuel.as_ref() == Some(&two_fuel()));
    let cache_key = cacheable.then(|| {
        crate::lower::lambda_canon::make_comp_canon_key(
            ctx,
            kind,
            binders,
            range,
            term,
            map_val,
            &captured,
            cap_this,
            uses_heap,
            cap_ly,
            tag_vars.clone(),
        )
    });
    if let Some(key) = cache_key.as_ref()
        && let Some(hit) =
            comp_cache_hit(ctx, key, &captured, &tag_vars, cap_this, uses_heap, cap_ly)
    {
        old_heaps.restore(ctx);
        return hit;
    }

    let fn_name = ctx.fresh_var("Comp");
    if let Some(key) = cache_key {
        ctx.comp_handles.insert(key, fn_name.clone());
    }
    let ret_sort = match kind {
        CompKind::Set | CompKind::Iset => BoogieSort::Set,
        CompKind::Map | CompKind::Imap => BoogieSort::Map,
    };
    let caps = setup_comp_caps(
        ctx, captured, tag_vars, cap_this, uses_heap, cap_ly, old_heaps,
    );
    let base_uses = vec![fn_name.clone()];
    let coll_expr = declare_comp_symbol(
        ctx,
        &fn_name,
        ret_sort,
        caps.fparams,
        &caps.qvars,
        base_uses.clone(),
    );

    emit_comp_kind_axioms(
        ctx,
        kind,
        binders,
        range,
        term,
        map_val,
        &coll_expr,
        &caps.qvars,
        &caps.axiom_env,
        fuel,
        base_uses,
    );

    if let Some(pt) = caps.prev_this {
        ctx.cur_this = Some(pt);
    }
    if let Some(ph) = caps.prev_heap {
        ctx.cur_heap = ph;
    }
    caps.old_heaps.restore(ctx);
    ctx.heap_in_scope = caps.prev_heap_in_scope;

    apply_or_var(fn_name, caps.fargs)
}

fn declare_comp_symbol(
    ctx: &mut LowerCtx<'_>,
    fn_name: &str,
    ret_sort: BoogieSort,
    fparams: Vec<(String, BoogieSort)>,
    qvars: &[(String, BoogieSort)],
    uses: Vec<String>,
) -> BoogieExpr {
    if qvars.is_empty() {
        ctx.decls.push(BoogieDecl::Const {
            name: fn_name.to_owned(),
            sort: ret_sort,
            unique: false,
            uses,
        });
        BoogieExpr::var(fn_name)
    } else {
        ctx.decls.push(BoogieDecl::Function {
            name: fn_name.to_owned(),
            params: fparams,
            ret: ret_sort,
            body: None,
            uses,
        });
        BoogieExpr::app(fn_name, param_vars(qvars))
    }
}

fn bind_comp_binders(
    ctx: &LowerCtx<'_>,
    binders: &[VarDeclHir],
    single_name: &str,
    axiom_env: &mut HashMap<LocalId, BoogieExpr>,
) -> (Vec<(String, BoogieSort)>, Vec<BoogieExpr>) {
    let mut bx_vars = Vec::with_capacity(binders.len());
    let mut tcs = Vec::new();
    for (i, b) in binders.iter().enumerate() {
        let bname = if binders.len() == 1 {
            single_name.to_owned()
        } else {
            format!("{single_name}_{i}")
        };
        let bvar = BoogieExpr::var(&bname);
        tcs.extend(ctx.box_sort_guard(&bvar, &b.ty));
        let unboxed = ctx.unbox_expr(bvar, &b.ty);
        if let Some(tc) = ctx.type_constraint(&unboxed, &b.ty) {
            tcs.push(tc);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&unboxed, &b.ty, &ctx.cur_heap)
        {
            tcs.push(ac);
        }
        axiom_env.insert(b.id, unboxed);
        bx_vars.push((bname, BoogieSort::Box));
    }
    (bx_vars, tcs)
}

fn emit_is_map_comp_axiom(
    ctx: &mut LowerCtx<'_>,
    coll_expr: &BoogieExpr,
    qvars: &[(String, BoogieSort)],
    base_uses: &[String],
) {
    let is_map_expr = BoogieExpr::app("$IsMap", vec![coll_expr.clone()]);
    let ax_expr = if qvars.is_empty() {
        is_map_expr
    } else {
        BoogieExpr::forall(
            qvars.to_vec(),
            vec![vec![coll_expr.clone()]],
            None,
            is_map_expr,
        )
    };
    ctx.decls.push(BoogieDecl::Axiom {
        expr: ax_expr,
        uses: base_uses.to_vec(),
    });
}

#[allow(clippy::too_many_arguments)]
fn emit_comp_kind_axioms<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    kind: CompKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: Option<&TypedExpr>,
    map_val: Option<&TypedExpr>,
    coll_expr: &BoogieExpr,
    qvars: &[(String, BoogieSort)],
    axiom_env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
    base_uses: Vec<String>,
) {
    if binders.is_empty() {
        return;
    }
    if matches!(kind, CompKind::Map | CompKind::Imap) {
        emit_is_map_comp_axiom(ctx, coll_expr, qvars, &base_uses);
    }
    let mut env_copy: HashMap<LocalId, BoogieExpr> =
        axiom_env.iter().map(|(k, v)| (*k, v.clone())).collect();
    if matches!(kind, CompKind::Set | CompKind::Iset) && binders.len() == 1 {
        let b = &binders[0];
        let (bound_var, cx_sort) = if term.is_some() && ctx.sort_of_ty(&b.ty) != BoogieSort::Box {
            (BoogieExpr::var("cx"), ctx.sort_of_ty(&b.ty))
        } else {
            (
                ctx.unbox_expr(BoogieExpr::var("cx"), &b.ty),
                BoogieSort::Box,
            )
        };
        env_copy.insert(b.id, bound_var.clone());
        let mut cond = range.map_or(BoogieExpr::BoolLit(true), |r| {
            lower_expr(ctx, r, &env_copy, fuel.clone())
        });
        if cx_sort == BoogieSort::Box
            && let Some(guard) = ctx.box_sort_guard(&BoogieExpr::var("cx"), &b.ty)
        {
            cond = BoogieExpr::and(guard, cond);
        }
        if let Some(tc) = ctx.type_constraint(&bound_var, &b.ty) {
            cond = BoogieExpr::and(tc, cond);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&bound_var, &b.ty, &ctx.cur_heap)
        {
            cond = BoogieExpr::and(ac, cond);
        }
        emit_set_comp_axioms(
            ctx, coll_expr, qvars, cx_sort, cond, term, &env_copy, fuel, base_uses,
        );
        return;
    }
    let (bx_vars, tcs) = bind_comp_binders(ctx, binders, "cx", &mut env_copy);
    let mut cond = range.map_or(BoogieExpr::BoolLit(true), |r| {
        lower_expr(ctx, r, &env_copy, fuel.clone())
    });
    if let Some(tc) = tcs.into_iter().reduce(BoogieExpr::and) {
        cond = BoogieExpr::and(tc, cond);
    }
    let tuple_box = |ctx: &mut LowerCtx<'_>| -> BoogieExpr {
        ctx.ensure_tuple_arity(binders.len());
        let tup_args: Vec<BoogieExpr> = bx_vars.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
        BoogieExpr::app(
            "Box_Dt",
            vec![BoogieExpr::app(
                format!("#_System._tuple#{n}._#Make{n}", n = binders.len()),
                tup_args,
            )],
        )
    };
    match kind {
        CompKind::Set | CompKind::Iset => {
            let bt = if let Some(t_expr) = term {
                let lt = lower_expr(ctx, t_expr, &env_copy, fuel);
                ctx.box_expr(lt, &t_expr.ty)
            } else {
                tuple_box(ctx)
            };
            emit_multi_set_comp_axioms(ctx, coll_expr, qvars, &bx_vars, &cond, &bt, base_uses);
        }
        CompKind::Map | CompKind::Imap => {
            let is_identity_single = binders.len() == 1
                && (term.is_none()
                    || matches!(term.map(|t| &t.kind), Some(TypedExprKind::Local(id, _)) if *id == binders[0].id));
            let boxed_key = if is_identity_single {
                None
            } else if let Some(t_expr) = term {
                let lt = lower_expr(ctx, t_expr, &env_copy, fuel.clone());
                Some(ctx.box_expr(lt, &t_expr.ty))
            } else if binders.len() >= 2 {
                Some(tuple_box(ctx))
            } else {
                None
            };
            let boxed_val = map_val.map(|mv| {
                let lv = lower_expr(ctx, mv, &env_copy, fuel);
                ctx.box_expr(lv, &mv.ty)
            });
            emit_map_comp_axioms(
                ctx,
                coll_expr,
                qvars,
                &bx_vars,
                &cond,
                boxed_key.as_ref(),
                boxed_val.as_ref(),
                base_uses,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_map_comp_axioms(
    ctx: &mut LowerCtx<'_>,
    coll_expr: &BoogieExpr,
    qvars: &[(String, BoogieSort)],
    bx_vars: &[(String, BoogieSort)],
    cond: &BoogieExpr,
    boxed_key: Option<&BoogieExpr>,
    boxed_val: Option<&BoogieExpr>,
    map_uses: Vec<String>,
) {
    let dom = BoogieExpr::app("Map#Domain", vec![coll_expr.clone()]);
    let elts = BoogieExpr::app("Map#Elements", vec![coll_expr.clone()]);
    let binder = [("cx".to_owned(), BoogieSort::Box)];
    let (key, key_vars) = boxed_key.map_or_else(
        || (BoogieExpr::var("cx"), binder.as_slice()),
        |key| (key.clone(), bx_vars),
    );
    let in_dom = BoogieExpr::Select(Box::new(dom.clone()), Box::new(key.clone()));
    let element = BoogieExpr::Select(Box::new(elts.clone()), Box::new(key.clone()));
    let entry = boxed_val.map_or_else(
        || key.clone(),
        |value| BoogieExpr::eq(key.clone(), value.clone()),
    );
    emit_lifted_can_call(
        ctx,
        lifted_name(coll_expr),
        qvars,
        key_vars,
        vec![vec![in_dom], vec![element]],
        &BoogieExpr::implies(cond.clone(), entry),
        map_uses.clone(),
    );
    if let Some(bk) = boxed_key {
        let ky = BoogieExpr::var("cy");
        let in_dom_y = BoogieExpr::Select(Box::new(dom.clone()), Box::new(ky.clone()));
        let mut aq_y = qvars.to_vec();
        aq_y.push(("cy".to_owned(), BoogieSort::Box));
        let ex_body = BoogieExpr::and(cond.clone(), BoogieExpr::eq(bk.clone(), ky));
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                aq_y,
                vec![vec![in_dom_y.clone()]],
                None,
                BoogieExpr::bin(
                    BBinOp::Equiv,
                    in_dom_y,
                    BoogieExpr::Quant {
                        is_forall: false,
                        vars: bx_vars.to_vec(),
                        triggers: Vec::new(),
                        weight: None,
                        body: Box::new(ex_body),
                    },
                ),
            ),
            uses: map_uses.clone(),
        });
        let in_dom_bk = BoogieExpr::Select(Box::new(dom), Box::new(bk.clone()));
        let mut aq_x = qvars.to_vec();
        aq_x.extend_from_slice(bx_vars);
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                aq_x.clone(),
                vec![vec![in_dom_bk.clone()]],
                None,
                BoogieExpr::implies(cond.clone(), in_dom_bk),
            ),
            uses: map_uses.clone(),
        });
        if let Some(bv) = boxed_val {
            let get_v = BoogieExpr::Select(Box::new(elts), Box::new(bk.clone()));
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    aq_x,
                    vec![vec![get_v.clone()]],
                    None,
                    BoogieExpr::implies(cond.clone(), BoogieExpr::eq(get_v, bv.clone())),
                ),
                uses: map_uses,
            });
        }
    } else {
        let xvar = BoogieExpr::var("cx");
        let in_dom = BoogieExpr::Select(Box::new(dom), Box::new(xvar.clone()));
        let mut aq = qvars.to_vec();
        aq.push(("cx".to_owned(), BoogieSort::Box));
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                aq.clone(),
                vec![vec![in_dom.clone()]],
                None,
                BoogieExpr::bin(BBinOp::Equiv, in_dom.clone(), cond.clone()),
            ),
            uses: map_uses.clone(),
        });
        if let Some(bv) = boxed_val {
            let get_v = BoogieExpr::Select(Box::new(elts), Box::new(xvar));
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    aq,
                    vec![vec![get_v.clone()]],
                    None,
                    BoogieExpr::implies(in_dom, BoogieExpr::eq(get_v, bv.clone())),
                ),
                uses: map_uses,
            });
        }
    }
}

fn is_safe_comp_trigger_expr(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::Var(_) | BoogieExpr::BoolLit(_) | BoogieExpr::IntLit(_) => true,
        BoogieExpr::App(func, args) => {
            !func.starts_with('$')
                && !func.starts_with("Box_")
                && !func.starts_with("Unbox_")
                && !func.contains('#')
                && args.iter().all(is_safe_comp_trigger_expr)
        }
        _ => false,
    }
}

fn collect_comp_fn_triggers(expr: &BoogieExpr, target: &str, out: &mut Vec<Vec<BoogieExpr>>) {
    match expr {
        BoogieExpr::Binary(_, l, r) => {
            collect_comp_fn_triggers(l, target, out);
            collect_comp_fn_triggers(r, target, out);
        }
        BoogieExpr::Unary(_, inner) | BoogieExpr::Select(inner, _) => {
            collect_comp_fn_triggers(inner, target, out);
        }
        BoogieExpr::App(func, args) => {
            if !func.starts_with('$')
                && !func.starts_with("Box_")
                && !func.starts_with("Unbox_")
                && !func.contains('#')
                && !matches!(
                    func.as_str(),
                    "Lit"
                        | "LitInt"
                        | "LitBool"
                        | "LitReal"
                        | "LitChar"
                        | "LitSeq"
                        | "LitSet"
                        | "LitMultiSet"
                        | "LitMap"
                        | "read"
                        | "update"
                        | "dtype"
                )
                && args.iter().all(is_safe_comp_trigger_expr)
                && args.iter().any(|a| boogie_expr_mentions_var(a, target))
            {
                let pat = vec![expr.clone()];
                if !out.contains(&pat) {
                    out.push(pat);
                }
            }
            for a in args {
                collect_comp_fn_triggers(a, target, out);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_set_comp_axioms<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    coll_expr: &BoogieExpr,
    qvars: &[(String, BoogieSort)],
    cx_sort: BoogieSort,
    cond: BoogieExpr,
    term: Option<&TypedExpr>,
    axiom_env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
    set_uses: Vec<String>,
) {
    if let Some(t_expr) = term {
        let lt = lower_expr(ctx, t_expr, axiom_env, fuel);
        let bt = ctx.box_expr(lt, &t_expr.ty);
        let cy = BoogieExpr::var("cy");
        let mem_y = BoogieExpr::Select(Box::new(coll_expr.clone()), Box::new(cy.clone()));
        let mut aq_y = qvars.to_vec();
        aq_y.push(("cy".to_owned(), BoogieSort::Box));
        let ex_body = BoogieExpr::and(cond.clone(), BoogieExpr::eq(bt.clone(), cy));
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                aq_y,
                vec![vec![mem_y.clone()]],
                None,
                BoogieExpr::bin(
                    BBinOp::Equiv,
                    mem_y,
                    BoogieExpr::Quant {
                        is_forall: false,
                        vars: vec![("cx".to_owned(), cx_sort.clone())],
                        triggers: Vec::new(),
                        weight: None,
                        body: Box::new(ex_body),
                    },
                ),
            ),
            uses: set_uses.clone(),
        });
        let mem_bt = BoogieExpr::Select(Box::new(coll_expr.clone()), Box::new(bt));
        let mut aq_x = qvars.to_vec();
        let binder = ("cx".to_owned(), cx_sort);
        aq_x.push(binder.clone());
        let mut fwd_trigs = vec![vec![mem_bt.clone()]];
        collect_comp_fn_triggers(&cond, "cx", &mut fwd_trigs);
        emit_lifted_can_call(
            ctx,
            lifted_name(coll_expr),
            qvars,
            &[binder],
            fwd_trigs.clone(),
            &BoogieExpr::implies(cond.clone(), mem_bt.clone()),
            set_uses.clone(),
        );
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(aq_x, fwd_trigs, None, BoogieExpr::implies(cond, mem_bt)),
            uses: set_uses,
        });
    } else {
        let mem = BoogieExpr::Select(Box::new(coll_expr.clone()), Box::new(BoogieExpr::var("cx")));
        let mut aq = qvars.to_vec();
        let binder = ("cx".to_owned(), BoogieSort::Box);
        aq.push(binder.clone());
        emit_lifted_can_call(
            ctx,
            lifted_name(coll_expr),
            qvars,
            &[binder],
            vec![vec![mem.clone()]],
            &cond,
            set_uses.clone(),
        );
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                aq,
                vec![vec![mem.clone()]],
                None,
                BoogieExpr::bin(BBinOp::Equiv, mem, cond),
            ),
            uses: set_uses,
        });
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_multi_set_comp_axioms(
    ctx: &mut LowerCtx<'_>,
    coll_expr: &BoogieExpr,
    qvars: &[(String, BoogieSort)],
    bx_vars: &[(String, BoogieSort)],
    cond: &BoogieExpr,
    bt: &BoogieExpr,
    set_uses: Vec<String>,
) {
    let cy = BoogieExpr::var("cy");
    let mem_y = BoogieExpr::Select(Box::new(coll_expr.clone()), Box::new(cy.clone()));
    let mut aq_y = qvars.to_vec();
    aq_y.push(("cy".to_owned(), BoogieSort::Box));
    let ex_body = BoogieExpr::and(cond.clone(), BoogieExpr::eq(bt.clone(), cy));
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            aq_y,
            vec![vec![mem_y.clone()]],
            None,
            BoogieExpr::bin(
                BBinOp::Equiv,
                mem_y,
                BoogieExpr::Quant {
                    is_forall: false,
                    vars: bx_vars.to_vec(),
                    triggers: Vec::new(),
                    weight: None,
                    body: Box::new(ex_body),
                },
            ),
        ),
        uses: set_uses.clone(),
    });
    let mem_bt = BoogieExpr::Select(Box::new(coll_expr.clone()), Box::new(bt.clone()));
    let mut aq_x = qvars.to_vec();
    aq_x.extend_from_slice(bx_vars);
    let triggers = if aq_x
        .iter()
        .all(|(n, _)| boogie_expr_mentions_var(&mem_bt, n))
    {
        vec![vec![mem_bt.clone()]]
    } else {
        Vec::new()
    };
    emit_lifted_can_call(
        ctx,
        lifted_name(coll_expr),
        qvars,
        bx_vars,
        triggers.clone(),
        &BoogieExpr::implies(cond.clone(), mem_bt.clone()),
        set_uses.clone(),
    );
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            aq_x,
            triggers,
            None,
            BoogieExpr::implies(cond.clone(), mem_bt),
        ),
        uses: set_uses,
    });
}

#[must_use]
pub(crate) fn boogie_expr_mentions_var(expr: &BoogieExpr, name: &str) -> bool {
    match expr {
        BoogieExpr::Var(v) => v == name,
        BoogieExpr::App(_, args) => args.iter().any(|a| boogie_expr_mentions_var(a, name)),
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => boogie_expr_mentions_var(e, name),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            boogie_expr_mentions_var(l, name) || boogie_expr_mentions_var(r, name)
        }
        BoogieExpr::Store(m, k, v) | BoogieExpr::Ite(m, k, v) => {
            boogie_expr_mentions_var(m, name)
                || boogie_expr_mentions_var(k, name)
                || boogie_expr_mentions_var(v, name)
        }
        BoogieExpr::Quant {
            vars,
            triggers,
            body,
            ..
        } => {
            !vars.iter().any(|(v, _)| v == name)
                && (boogie_expr_mentions_var(body, name)
                    || triggers
                        .iter()
                        .flatten()
                        .any(|term| boogie_expr_mentions_var(term, name)))
        }
        BoogieExpr::Let(bindings, body) => {
            bindings
                .iter()
                .any(|(_, e)| boogie_expr_mentions_var(e, name))
                || (!bindings.iter().any(|(v, _)| v == name)
                    && boogie_expr_mentions_var(body, name))
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(_, _) => false,
    }
}

#[must_use]
pub(crate) fn obj_in_lowered_frames(
    ctx: &LowerCtx<'_>,
    obj: &BoogieExpr,
    frames: &[(BoogieExpr, Ty)],
) -> BoogieExpr {
    let mut acc = BoogieExpr::BoolLit(false);
    for (lme, ty) in frames {
        let item = match ty.unwrap_subset_base() {
            Ty::Set(_) | Ty::ISet(_) => BoogieExpr::Select(
                Box::new(lme.clone()),
                Box::new(BoogieExpr::app("Box_Ref", vec![obj.clone()])),
            ),
            Ty::Seq(_) => BoogieExpr::app(
                "Seq#Contains",
                vec![lme.clone(), BoogieExpr::app("Box_Ref", vec![obj.clone()])],
            ),
            Ty::MultiSet(_) => BoogieExpr::bin(
                BBinOp::Lt,
                BoogieExpr::int(0),
                BoogieExpr::Select(
                    Box::new(lme.clone()),
                    Box::new(BoogieExpr::app("Box_Ref", vec![obj.clone()])),
                ),
            ),
            Ty::Arrow { .. } => BoogieExpr::BoolLit(true),
            _ => BoogieExpr::eq(obj.clone(), ctx.coerce_to_ref(lme.clone(), ty)),
        };
        acc = BoogieExpr::or(acc, item);
    }
    acc
}

fn returns_codatatype(ctx: &LowerCtx<'_>, ty: &Ty) -> bool {
    matches!(
        ty.unwrap_subset_base(),
        Ty::Datatype { id, .. }
            if ctx.datatypes_by_id.get(id).is_some_and(|d| d.is_codatatype)
    )
}

fn ty_contains_codatatype(
    ctx: &LowerCtx<'_>,
    ty: &Ty,
    visited: &mut std::collections::HashSet<bayleaf_resolve::DefId>,
) -> bool {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Ghost(inner) => ty_contains_codatatype(ctx, inner, visited),
        Ty::Datatype { id, args, .. } => {
            let Some(d) = ctx.datatypes_by_id.get(id) else {
                return false;
            };
            if d.is_codatatype {
                return true;
            }
            if args.iter().any(|a| ty_contains_codatatype(ctx, a, visited)) {
                return true;
            }
            if !visited.insert(*id) {
                return false;
            }
            d.ctors.iter().any(|c| {
                c.params
                    .iter()
                    .any(|p| ty_contains_codatatype(ctx, &p.ty, visited))
            })
        }
        Ty::Tuple(es) => es.iter().any(|e| ty_contains_codatatype(ctx, e, visited)),
        _ => false,
    }
}

fn returns_codatatype_or_co_dt(ctx: &LowerCtx<'_>, ty: &Ty) -> bool {
    let mut visited = std::collections::HashSet::new();
    ty_contains_codatatype(ctx, ty, &mut visited)
}

fn guard_with(guard: Option<&BoogieExpr>, g: BoogieExpr) -> BoogieExpr {
    match guard {
        Some(cond) => BoogieExpr::implies(cond.clone(), g),
        None => g,
    }
}

/// Guards `g`, then universally closes it over `qvars` (if any).
fn close_over(
    qvars: &[(String, BoogieSort)],
    guard: Option<&BoogieExpr>,
    g: BoogieExpr,
) -> BoogieExpr {
    let guarded = guard_with(guard, g);
    if qvars.is_empty() {
        guarded
    } else {
        BoogieExpr::forall(qvars.to_vec(), Vec::new(), None, guarded)
    }
}

/// Moves the checks for an expression below the binder of `qvars` out of its scope. A fact about the
/// bound variables, such as "the argument is allocated", holds only for the checks after it in the
/// scope. Outside, it would say the same about all values.
pub(super) fn close_wf_items(
    items: Vec<WfItem>,
    qvars: &[(String, BoogieSort)],
    guard: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    close_wf_items_scoped(items, qvars, guard, false, out);
}

fn close_wf_items_scoped(
    items: Vec<WfItem>,
    qvars: &[(String, BoogieSort)],
    guard: Option<&BoogieExpr>,
    inhabited: bool,
    out: &mut Vec<WfItem>,
) {
    let close = |expr: BoogieExpr| {
        // After the existence check, an obligation independent of the
        // selected witnesses must hold outright.
        if inhabited
            && qvars
                .iter()
                .all(|(name, _)| !boogie_expr_mentions_var(&expr, name))
        {
            expr
        } else {
            close_over(qvars, guard, expr)
        }
    };
    let mut checks = Vec::new();
    fold_isolated_wf_items(items, &mut checks);
    // In a comprehension Dafny checks later reads at the same arbitrary
    // values of the bound variables. Carry the earlier guarded assignment
    // obligations pointwise, before closing over those variables. A check
    // outside this binder (for example a return) gets none of these facts.
    let mut flattened = Vec::with_capacity(checks.len());
    for item in checks {
        item.push_mapped(&std::convert::identity, &mut flattened);
    }
    let mut earlier = None;
    for check in flattened {
        if let WfItem::Assigned(at, message, fact) = check {
            let reached = guard_with(earlier.as_ref(), fact.clone());
            out.push(WfItem::Assert(at, message, close(reached)));
            earlier = Some(match earlier {
                None => fact,
                Some(previous) => BoogieExpr::and(previous, fact),
            });
        } else {
            check.push_mapped(&close, out);
        }
    }
}

/// Well-formedness of `expr`, with every obligation conditional on `guard`.
fn wf_expr_guarded<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    guard: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let mut obs = Vec::new();
    wf_expr_inner(ctx, expr, env, current_fn, fuel, &mut obs);
    if obs.is_empty() {
        return;
    }
    if let Some(g) = guard {
        out.push(WfItem::Guarded(g.clone(), obs));
    } else {
        out.extend(obs);
    }
}

/// Binds each var to a `{prefix}_{id}` variable in `q_env`; returns those
/// variables and the conjunction of their type and allocation constraints.
fn wf_bind_vars<S: BuildHasher + Clone>(
    ctx: &LowerCtx<'_>,
    vars: &[VarDeclHir],
    prefix: &str,
    q_env: &mut HashMap<LocalId, BoogieExpr, S>,
) -> (Vec<(String, BoogieSort)>, Option<BoogieExpr>) {
    let mut qvars = Vec::with_capacity(vars.len());
    let mut guards = Vec::new();
    for v in vars {
        let name = format!("{prefix}_{}", v.id.0);
        let bv = BoogieExpr::var(&name);
        if let Some(tc) = ctx.type_constraint(&bv, &v.ty) {
            guards.push(tc);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&bv, &v.ty, &ctx.cur_heap)
        {
            guards.push(ac);
        }
        qvars.push((name, ctx.sort_of_ty(&v.ty)));
        q_env.insert(v.id, bv);
    }
    (qvars, guards.into_iter().reduce(BoogieExpr::and))
}

/// Declares an arbitrary value for a local and assumes what its type guarantees.
fn wf_havoc_local(
    ctx: &mut LowerCtx<'_>,
    prefix: &str,
    ty: &Ty,
    out: &mut Vec<WfItem>,
) -> BoogieExpr {
    let cv = fresh_const(ctx, prefix, ty);
    if let Some(tc) = ctx.type_constraint(&cv, ty) {
        out.push(WfItem::Assume(tc));
    }
    if ctx.heap_in_scope
        && let Some(ac) = ctx.binder_alloc_constraint(&cv, ty, &ctx.cur_heap)
    {
        out.push(WfItem::Assume(ac));
    }
    cv
}

/// Where Dafny reports the index with the number `d` of the element at `at`: at the bracket if there
/// is one index, otherwise at the index.
fn index_check_span(indices: &[TypedExpr], d: usize, at: Span) -> Span {
    match indices {
        [_] => at,
        _ => indices.get(d).map_or(at, |i| i.span),
    }
}

fn wf_non_null_assert(sp: Span, obj: BoogieExpr, out: &mut Vec<WfItem>) {
    out.push(WfItem::Assert(
        sp,
        "target object could not be proved to be non-null".to_owned(),
        BoogieExpr::neq(obj, BoogieExpr::var("null")),
    ));
}

#[allow(clippy::too_many_arguments)]
fn wf_lambda<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    params: &[VarDeclHir],
    requires: &[TypedExpr],
    reads: &[TypedExpr],
    reads_star: bool,
    body: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let mut q_env = env.clone();
    // A callback can run now or after later writes. Check its frame,
    // preconditions and body in every such heap, as in Dafny's lambda WF.
    let prev_heap = ctx.cur_heap.clone();
    let call_heap = ctx.heap_in_scope.then(|| {
        let name = ctx.fresh_var("$lambdaHeap");
        ctx.cur_heap = BoogieExpr::var(&name);
        name
    });
    let (mut qvars, mut guard) = wf_bind_vars(ctx, params, "wlam", &mut q_env);
    if let Some(name) = call_heap {
        let heap = ctx.cur_heap.clone();
        qvars.push((name, BoogieSort::Heap));
        let same_or_succ = BoogieExpr::or(
            BoogieExpr::eq(prev_heap.clone(), heap.clone()),
            BoogieExpr::app("$HeapSucc", vec![prev_heap.clone(), heap.clone()]),
        );
        let reachable = BoogieExpr::and(BoogieExpr::app("$IsGoodHeap", vec![heap]), same_or_succ);
        guard = Some(BoogieExpr::and(
            reachable,
            guard.unwrap_or(BoogieExpr::BoolLit(true)),
        ));
    }
    let prev_frames = ctx.cur_reads_frames.clone();
    if reads_star {
        ctx.cur_reads_frames = Some(Rc::new(ReadsFrame::all()));
    } else {
        let frame = ReadsFrame::of_lambda(ctx, reads, &q_env, fuel);
        ctx.cur_reads_frames = Some(Rc::new(frame));
    }
    // The clause covers what it reads itself.
    let mut inner_obs = Vec::new();
    for rd in reads {
        wf_expr_inner(ctx, rd, &q_env, current_fn, fuel, &mut inner_obs);
    }
    let mut reads_checks = Vec::new();
    postpone_reads_checks(&mut inner_obs, &mut reads_checks);
    inner_obs.extend(reads_checks);
    let mut req_guard: Option<BoogieExpr> = None;
    for req in requires {
        wf_expr_guarded(
            ctx,
            req,
            &q_env,
            current_fn,
            fuel,
            req_guard.as_ref(),
            &mut inner_obs,
        );
        let cond = lower_expr(ctx, req, &q_env, fuel.cloned());
        req_guard = Some(match req_guard {
            Some(prev) => BoogieExpr::and(prev, cond),
            None => cond,
        });
    }
    wf_expr_guarded(
        ctx,
        body,
        &q_env,
        current_fn,
        fuel,
        req_guard.as_ref(),
        &mut inner_obs,
    );
    ctx.cur_reads_frames = prev_frames;
    ctx.cur_heap = prev_heap;
    mark_isolated(&mut inner_obs, 0);
    // The lambda body is checked in a separate branch ending in
    // assume false. A failed decrease there cannot discharge the
    // conversion of the closure at its creation site.
    let mut closed = Vec::new();
    close_wf_items(inner_obs, &qvars, guard.as_ref(), &mut closed);
    if !closed.is_empty() {
        // A universally closed decrease check can be inconsistent even
        // though many individual calls decrease. It cannot be used to
        // prove the frame of the same call.
        let closed = closed
            .into_iter()
            .map(|item| match item {
                WfItem::Termination(..) => WfItem::Isolated(vec![item]),
                _ => item,
            })
            .collect();
        out.push(WfItem::Isolated(closed));
    }
}

#[allow(clippy::too_many_lines)]
fn lower_let_such_that<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    vars: &[VarDeclHir],
    rhs: &[TypedExpr],
    body: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    if vars.is_empty() {
        return lower_expr(ctx, body, env, fuel);
    }
    let bound: HashSet<LocalId> = vars.iter().map(|v| v.id).collect();
    let mut captured = BTreeMap::new();
    for r in rhs {
        collect_free_env_refs(r, &bound, env, &mut captured);
    }
    collect_free_env_refs(body, &bound, env, &mut captured);

    let mut fargs = Vec::new();
    let mut qvars = Vec::new();
    let mut cap_env = HashMap::new();
    for (idx, (lid, (ev, ty))) in captured.into_iter().enumerate() {
        let cname = format!("lc_{idx}");
        let sort = ctx.sort_of_ty(&ty);
        qvars.push((cname.clone(), sort));
        fargs.push(ev);
        cap_env.insert(lid, BoogieExpr::var(cname));
    }
    for tname in active_type_tag_vars(ctx) {
        qvars.push((tname.clone(), BoogieSort::Int));
        fargs.push(BoogieExpr::var(tname));
    }

    let cap_this =
        ctx.cur_this.is_some() && rhs.iter().chain([body]).any(|e| expr_mentions_this(ctx, e));
    let uses_heap = rhs.iter().any(|r| expr_mentions_heap(r, &ctx.heap_funcs))
        || expr_mentions_heap(body, &ctx.heap_funcs);

    let prev_this = if cap_this && let Some(te) = ctx.cur_this.clone() {
        let tsort = ctx.cur_this_sort.clone().unwrap_or(BoogieSort::Ref);
        qvars.push(("$cap_this".to_owned(), tsort));
        fargs.push(te);
        ctx.cur_this.replace(BoogieExpr::var("$cap_this"))
    } else {
        None
    };
    let prev_heap = if uses_heap {
        qvars.push(("$Heap".to_owned(), BoogieSort::Heap));
        fargs.push(ctx.cur_heap.clone());
        Some(std::mem::replace(
            &mut ctx.cur_heap,
            BoogieExpr::var("$Heap"),
        ))
    } else {
        None
    };
    let pred_uses_fuel = rhs.iter().any(|r| {
        expr_any(r, &mut |e| match &e.kind {
            TypedExprKind::FunctionCall { func, prefix_k, .. } => {
                prefix_k.is_some()
                    || ctx.functions_by_id.get(func).is_some_and(|f| {
                        f.is_recursive
                            || matches!(
                                f.kind,
                                bayleaf_syntax::FunctionKind::GreatestPredicate
                                    | bayleaf_syntax::FunctionKind::LeastPredicate
                            )
                    })
            }
            TypedExprKind::PrefixEq { .. } => true,
            _ => false,
        })
    });
    let eff_fuel = fuel.as_ref().filter(|_| pred_uses_fuel);
    if eff_fuel.is_some_and(|f| boogie_expr_mentions_var(f, "$ly")) {
        qvars.push(("$ly".to_owned(), BoogieSort::LayerType));
        fargs.push(BoogieExpr::var("$ly"));
    }

    let old_heaps = OldHeapCaps::capture(ctx, rhs.iter().chain(std::iter::once(body)));
    qvars.extend(old_heaps.params.iter().cloned());
    fargs.extend(old_heaps.args.iter().cloned());

    let cache_key = (
        vars.iter().map(|v| v.id).collect::<Vec<_>>(),
        qvars.clone(),
        vars.iter()
            .map(|v| ctx.sort_of_ty(&v.ty))
            .collect::<Vec<_>>(),
    );
    let mut caller_calls = Vec::with_capacity(vars.len());
    if let Some(cached_names) = ctx.let_st_handles.get(&cache_key).cloned() {
        for sk_name in &cached_names {
            if qvars.is_empty() {
                caller_calls.push(BoogieExpr::var(sk_name));
            } else {
                caller_calls.push(BoogieExpr::app(sk_name, fargs.clone()));
            }
        }
        old_heaps.restore(ctx);
        if let Some(pt) = prev_this {
            ctx.cur_this = Some(pt);
        }
        if let Some(ph) = prev_heap {
            ctx.cur_heap = ph;
        }
        let mut inner_env = env.clone();
        for (v, call) in vars.iter().zip(caller_calls) {
            inner_env.insert(v.id, call);
        }
        return lower_expr(ctx, body, &inner_env, fuel);
    }

    let sk_names: Vec<String> = (0..vars.len()).map(|_| ctx.fresh_var("LetST")).collect();
    ctx.let_st_handles.insert(cache_key, sk_names.clone());
    let ax_uses = sk_names.clone();

    let mut sk_calls = Vec::with_capacity(vars.len());
    for (sk_name, v) in sk_names.iter().zip(vars.iter()) {
        let ret_sort = ctx.sort_of_ty(&v.ty);
        if qvars.is_empty() {
            ctx.decls.push(BoogieDecl::Const {
                name: sk_name.clone(),
                sort: ret_sort,
                unique: false,
                uses: ax_uses.clone(),
            });
            sk_calls.push(BoogieExpr::var(sk_name));
            caller_calls.push(BoogieExpr::var(sk_name));
        } else {
            ctx.decls.push(BoogieDecl::Function {
                name: sk_name.clone(),
                params: qvars.clone(),
                ret: ret_sort,
                body: None,
                uses: ax_uses.clone(),
            });
            sk_calls.push(BoogieExpr::app(sk_name, param_vars(&qvars)));
            caller_calls.push(BoogieExpr::app(sk_name, fargs.clone()));
        }
    }

    let prev_heap_in_scope = ctx.heap_in_scope;
    ctx.heap_in_scope = uses_heap;
    if let Some(pred) = rhs.first() {
        emit_let_such_that_axiom(
            ctx, vars, pred, &cap_env, &sk_calls, qvars, ax_uses, eff_fuel,
        );
    }
    ctx.heap_in_scope = prev_heap_in_scope;
    old_heaps.restore(ctx);

    if let Some(pt) = prev_this {
        ctx.cur_this = Some(pt);
    }
    if let Some(ph) = prev_heap {
        ctx.cur_heap = ph;
    }

    let mut inner_env = env.clone();
    for (v, call) in vars.iter().zip(caller_calls) {
        inner_env.insert(v.id, call);
    }
    lower_expr(ctx, body, &inner_env, fuel)
}

#[allow(clippy::too_many_arguments)]
fn emit_let_such_that_axiom<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    vars: &[VarDeclHir],
    pred: &TypedExpr,
    cap_env: &HashMap<LocalId, BoogieExpr, S>,
    sk_calls: &[BoogieExpr],
    qvars: Vec<(String, BoogieSort)>,
    ax_uses: Vec<String>,
    fuel: Option<&BoogieExpr>,
) {
    // A let-such-that has one guard for all its witnesses. The separate
    // well-formedness check proves existence in the original proof context,
    // including preceding lemma calls. Callers see only the guarded choice.
    let Some(first) = sk_calls.first() else {
        return;
    };
    let mut skolem_env = cap_env.clone();
    for (v, sk_call) in vars.iter().zip(sk_calls) {
        skolem_env.insert(v.id, sk_call.clone());
    }
    let mut sk_fact = lower_expr(ctx, pred, &skolem_env, fuel.cloned());
    for (v, sk_call) in vars.iter().zip(sk_calls) {
        if let Some(tc) = ctx.type_constraint(sk_call, &v.ty) {
            sk_fact = BoogieExpr::and(tc, sk_fact);
        }
    }
    // Collect the predicate's own call guards before registering the witnesses.
    if let Some(calls) = ctx.can_call.lifted_assumption(&sk_fact) {
        sk_fact = BoogieExpr::and(calls, sk_fact);
    }
    let guard = format!("${}#canCall", lifted_name(first));
    declare_lifted_guard(ctx, &guard, &qvars, &ax_uses);
    for sk_call in sk_calls {
        ctx.can_call.insert(lifted_name(sk_call), guard.clone(), 0);
    }
    let imp = BoogieExpr::implies(apply_or_var(guard, param_vars(&qvars)), sk_fact);
    let triggers = sk_calls.iter().cloned().map(|c| vec![c]).collect();
    let ax_expr = if qvars.is_empty() {
        imp
    } else {
        BoogieExpr::forall(qvars, triggers, None, imp)
    };
    ctx.decls.push(BoogieDecl::Axiom {
        expr: ax_expr,
        uses: ax_uses,
    });
}

fn expr_mentions_local(expr: &TypedExpr, target: LocalId) -> bool {
    expr_any(
        expr,
        &mut |e| matches!(e.kind, TypedExprKind::Local(id, _) if id == target),
    )
}

#[allow(clippy::too_many_arguments)]
fn collect_cands_from_rel<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    var: &VarDeclHir,
    op: BinOp,
    left: &TypedExpr,
    right: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieExpr>,
) {
    let is_var = |e: &TypedExpr| matches!(&e.kind, TypedExprKind::Local(id, _) if *id == var.id);
    let mut left_is_var = expr_mentions_local(left, var.id);
    if left_is_var == expr_mentions_local(right, var.id) {
        return;
    }
    // A display bounds a membership witness to its elements, or to its
    // keys for a map. Each guess still has to satisfy the entire predicate,
    // including type constraints and other conjuncts.
    if op == BinOp::In && is_var(left) {
        let mut candidate = |element: &TypedExpr| {
            let value = lower_expr(ctx, element, env, fuel.cloned());
            out.push(ctx.coerce_to_expected_sort(value, &element.ty, &var.ty));
        };
        match &right.kind {
            TypedExprKind::SetDisplay { elems, .. }
            | TypedExprKind::MultiSetDisplay(elems)
            | TypedExprKind::SeqDisplay(elems) => elems.iter().rev().for_each(candidate),
            TypedExprKind::MapDisplay { entries, .. } => {
                for (key, _) in entries.iter().rev() {
                    candidate(key);
                }
            }
            _ => {}
        }
        return;
    }
    let (mut side, other) = if left_is_var {
        (left, right)
    } else {
        (right, left)
    };
    let mut lo = lower_expr(ctx, other, env, fuel.cloned());
    // As in Dafny, `var + e < other` gives the bound `other - e`.
    while let TypedExprKind::Binary {
        op: sum @ (BinOp::Add | BinOp::Sub),
        left: a,
        right: b,
    } = &side.kind
    {
        let in_a = expr_mentions_local(a, var.id);
        if in_a == expr_mentions_local(b, var.id)
            || !matches!(side.ty.unwrap_newtype_and_subset_base(), Ty::Int | Ty::Nat)
        {
            return;
        }
        let rest = lower_expr(ctx, if in_a { b } else { a }, env, fuel.cloned());
        lo = match (sum, in_a) {
            (BinOp::Add, _) => BoogieExpr::bin(BBinOp::Sub, lo, rest),
            (_, true) => BoogieExpr::bin(BBinOp::Add, lo, rest),
            (_, false) => {
                left_is_var = !left_is_var;
                BoogieExpr::bin(BBinOp::Sub, rest, lo)
            }
        };
        side = if in_a { a } else { b };
    }
    if !is_var(side) {
        return;
    }
    match op {
        BinOp::Eq => out.push(ctx.coerce_to_expected_sort(lo, &other.ty, &var.ty)),
        BinOp::Lt | BinOp::Gt
            if matches!(var.ty.unwrap_newtype_and_subset_base(), Ty::Int | Ty::Nat) =>
        {
            let lower_bound = (!left_is_var && op == BinOp::Lt) || (left_is_var && op == BinOp::Gt);
            let cand = if lower_bound {
                BoogieExpr::bin(BBinOp::Add, lo, BoogieExpr::int(1))
            } else {
                BoogieExpr::bin(BBinOp::Sub, lo, BoogieExpr::int(1))
            };
            out.push(cand);
        }
        BinOp::Le | BinOp::Ge
            if matches!(var.ty.unwrap_newtype_and_subset_base(), Ty::Int | Ty::Nat) =>
        {
            out.push(lo);
        }
        // The bounds of `var <= set` and `set <= var`.
        BinOp::Le | BinOp::Ge if matches!(var.ty.unwrap_subset_base(), Ty::Set(_)) => {
            out.push(lo);
        }
        _ => {}
    }
}

fn collect_cands_in_conjunct<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    var: &VarDeclHir,
    pred: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieExpr>,
) {
    match &pred.kind {
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            collect_cands_in_conjunct(ctx, var, left, env, fuel, out);
            collect_cands_in_conjunct(ctx, var, right, env, fuel, out);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            let mut lhs_cur = first.as_ref();
            for (op, rhs) in ops {
                collect_cands_from_rel(ctx, var, *op, lhs_cur, rhs, env, fuel, out);
                lhs_cur = rhs;
            }
        }
        TypedExprKind::Binary { op, left, right } => {
            collect_cands_from_rel(ctx, var, *op, left, right, env, fuel, out);
        }
        _ => {}
    }
}

pub(crate) fn collect_such_that_candidates<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    var: &VarDeclHir,
    pred: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> Vec<BoogieExpr> {
    let mut out = Vec::new();
    collect_cands_in_conjunct(ctx, var, pred, env, fuel, &mut out);
    let empty = |ctx: &mut LowerCtx<'_>, kind| {
        let display = TypedExpr {
            kind,
            ty: var.ty.clone(),
            span: var.span,
        };
        lower_expr(ctx, &display, env, None)
    };
    match var.ty.unwrap_newtype_and_subset_base() {
        Ty::Bool => {
            out.push(BoogieExpr::BoolLit(false));
            out.push(BoogieExpr::BoolLit(true));
        }
        Ty::Int | Ty::Nat => {
            let zero = BoogieExpr::int(0);
            if !out.contains(&zero) {
                out.push(zero);
            }
        }
        Ty::Real => out.push(BoogieExpr::RealLit("0.0".to_owned())),
        Ty::Class { nullable: true, .. }
        | Ty::Trait { nullable: true, .. }
        | Ty::Object { nullable: true }
        | Ty::Array { nullable: true, .. } => out.push(BoogieExpr::var("null")),
        Ty::Set(_) | Ty::ISet(_) => {
            let elems = Vec::new();
            let is_iset = matches!(var.ty.unwrap_newtype_and_subset_base(), Ty::ISet(_));
            out.push(empty(ctx, TypedExprKind::SetDisplay { is_iset, elems }));
        }
        Ty::MultiSet(_) => out.push(empty(ctx, TypedExprKind::MultiSetDisplay(Vec::new()))),
        Ty::Seq(_) => out.push(empty(ctx, TypedExprKind::SeqDisplay(Vec::new()))),
        Ty::Datatype { id, .. } => {
            // A nullary constructor is a closed candidate for a choice, even
            // if no constructor occurs in the predicate. Never synthesize a
            // payload. The resulting disjunct must still satisfy the type
            // constraints of each binder and the full predicate.
            if let Some(dt) = ctx.datatypes_by_id.get(id).copied() {
                for (idx, ctor) in dt.ctors.iter().enumerate() {
                    if ctor.params.is_empty() {
                        let term = lower_datatype_ctor_expr(ctx, *id, idx, &[], env, fuel);
                        out.push(term);
                    }
                }
            }
        }
        Ty::BitVec(w) if *w > 0 => out.push(BoogieExpr::BvLit("0".to_owned(), *w)),
        _ => {}
    }
    out
}

pub(super) fn choice_error(ctx: &LowerCtx<'_>, pred: &TypedExpr) -> String {
    const NOTE: &str = ". Note, no trigger was found for the such-that predicate, which may be the reason the proof failed. To give a trigger explicitly, use the {:trigger} attribute. For more information, see the section on quantifier instantiation rules in the reference manual.";
    let mut message =
        "cannot establish the existence of LHS values that satisfy the such-that predicate"
            .to_owned();
    if ctx
        .prog
        .program
        .missing_choice_triggers
        .contains(&pred.span)
    {
        message.push_str(NOTE);
    }
    message
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_exists_with_witness_candidates<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    vars: &[VarDeclHir],
    pred: &TypedExpr,
    base_env: &HashMap<LocalId, BoogieExpr, S>,
    qvars: Vec<(String, BoogieSort)>,
    exists_body: BoogieExpr,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let names = qvars.clone();
    let mut disj = if qvars.is_empty() {
        exists_body
    } else {
        let triggers = if ctx.opts.manual_triggers {
            Vec::new()
        } else {
            let groups = bayleaf_rewrite::triggers::choice_triggers(vars, pred);
            let mut env = base_env.clone();
            for (var, (name, _)) in vars.iter().zip(&qvars) {
                env.insert(var.id, BoogieExpr::var(name));
            }
            // Patterns must use the same recursive layer as the quantified
            // predicate. A concrete witness can use the caller's fuel.
            let layer = super::stmt::quantifier_fuel(ctx, fuel);
            lower_triggers(ctx, &groups, &env, layer.as_ref())
        };
        BoogieExpr::Quant {
            is_forall: false,
            vars: qvars,
            triggers,
            weight: None,
            body: Box::new(exists_body),
        }
    };
    let guesses = guess_witnesses(ctx, vars, pred, base_env, &names, fuel);
    for guess in guesses.into_iter().rev() {
        let mut env = base_env.clone();
        for ((var, (name, _)), value) in vars.iter().zip(&names).zip(&guess) {
            // The value of a single variable replaces it. Other values can depend on variables.
            let value = value.as_ref().filter(|_| vars.len() == 1);
            let value = value.cloned().unwrap_or_else(|| BoogieExpr::var(name));
            env.insert(var.id, value);
        }
        let mut check = lower_expr(ctx, pred, &env, fuel.cloned());
        for (var, (name, sort)) in vars.iter().zip(&names).rev() {
            let v = env
                .get(&var.id)
                .cloned()
                .unwrap_or_else(|| BoogieExpr::var(name));
            if let Some(tc) = ctx.type_constraint(&v, &var.ty) {
                check = BoogieExpr::and(tc, check);
            }
            let value = guess[names.iter().position(|(n, _)| n == name).unwrap_or(0)].clone();
            check = match value {
                Some(_) if vars.len() == 1 => check,
                Some(value) => BoogieExpr::Let(vec![(name.clone(), value)], Box::new(check)),
                None => {
                    if ctx.heap_in_scope
                        && let Some(ac) = ctx.binder_alloc_constraint(&v, &var.ty, &ctx.cur_heap)
                    {
                        check = BoogieExpr::and(ac, check);
                    }
                    BoogieExpr::Quant {
                        is_forall: false,
                        vars: vec![(name.clone(), sort.clone())],
                        triggers: Vec::new(),
                        weight: None,
                        body: Box::new(check),
                    }
                }
            };
        }
        disj = BoogieExpr::or(check, disj);
    }
    disj
}

/// The limit for the number of guesses for a predicate with more than one variable.
const MAX_GUESSES: usize = 32;

/// The witnesses that Dafny tries for a such-that predicate, from the last variable to the first.
/// `None` in a guess leaves the variable under a quantifier. A value can depend on the variables
/// before it, by their names in `names`. The guess with only `None` is not in the result.
fn guess_witnesses<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    vars: &[VarDeclHir],
    pred: &TypedExpr,
    base_env: &HashMap<LocalId, BoogieExpr, S>,
    names: &[(String, BoogieSort)],
    fuel: Option<&BoogieExpr>,
) -> Vec<Vec<Option<BoogieExpr>>> {
    if names.len() != vars.len() {
        return Vec::new();
    }
    let mut guesses: Vec<Vec<Option<BoogieExpr>>> = vec![vec![None; vars.len()]];
    for (i, var) in vars.iter().enumerate().rev() {
        let mut next = Vec::new();
        for guess in &guesses {
            let mut env = base_env.clone();
            for ((v, (name, _)), value) in vars.iter().zip(names).zip(guess) {
                let value = value.clone().unwrap_or_else(|| BoogieExpr::var(name));
                env.insert(v.id, value);
            }
            let values = collect_such_that_candidates(ctx, var, pred, &env, fuel);
            // A value can use only the variables before this one.
            let is_known = |value: &BoogieExpr| {
                let mut unknown = names.iter().skip(i);
                !unknown.any(|(name, _)| boogie_expr_mentions_var(value, name))
            };
            let mut with = |value| {
                let mut guess = guess.clone();
                guess[i] = value;
                next.push(guess);
            };
            values
                .into_iter()
                .filter(is_known)
                .for_each(|v| with(Some(v)));
            with(None);
        }
        if vars.len() > 1 {
            next.truncate(MAX_GUESSES);
        }
        guesses = next;
    }
    guesses.retain(|g| g.iter().any(Option::is_some));
    guesses
}

#[allow(clippy::too_many_lines)]
fn collect_free_env_refs<S1: BuildHasher + Clone, S2: BuildHasher>(
    expr: &TypedExpr,
    bound: &HashSet<LocalId, S1>,
    env: &HashMap<LocalId, BoogieExpr, S2>,
    out: &mut BTreeMap<LocalId, (BoogieExpr, Ty)>,
) {
    match &expr.kind {
        TypedExprKind::Local(id, _) => {
            if !bound.contains(id)
                && let Some(ev) = env.get(id)
            {
                out.insert(*id, (ev.clone(), expr.ty.clone()));
            }
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Assigned(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ConstRef(_, _, Some(e), _)
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            collect_free_env_refs(e, bound, env, out);
        }
        TypedExprKind::StmtExpr { stmt, expr: e } => {
            let mut stmt_bound: HashSet<LocalId> = bound.iter().copied().collect();
            collect_free_env_refs_stmt(stmt, &mut stmt_bound, env, out);
            collect_free_env_refs(e, &stmt_bound, env, out);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                collect_free_env_refs(r, bound, env, out);
            }
            for i in indices {
                collect_free_env_refs(i, bound, env, out);
            }
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_free_env_refs(first, bound, env, out);
            for (_, r) in ops {
                collect_free_env_refs(r, bound, env, out);
            }
        }
        TypedExprKind::Unchanged { exprs, .. } | TypedExprKind::NewObject { args: exprs, .. } => {
            for e in exprs {
                collect_free_env_refs(e, bound, env, out);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                collect_free_env_refs(d, bound, env, out);
            }
            if let Some(i) = init {
                collect_free_env_refs(i, bound, env, out);
            }
        }
        TypedExprKind::Binary { left, right, .. } => {
            collect_free_env_refs(left, bound, env, out);
            collect_free_env_refs(right, bound, env, out);
        }
        TypedExprKind::FpBuiltin(_, _, args) => {
            for a in args {
                collect_free_env_refs(a, bound, env, out);
            }
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_free_env_refs(k, bound, env, out);
            collect_free_env_refs(left, bound, env, out);
            collect_free_env_refs(right, bound, env, out);
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => {
            for x in xs {
                collect_free_env_refs(x, bound, env, out);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_free_env_refs(k, bound, env, out);
                collect_free_env_refs(v, bound, env, out);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                collect_free_env_refs(k, bound, env, out);
            }
            if let Some(r) = receiver {
                collect_free_env_refs(r, bound, env, out);
            }
            for a in args {
                collect_free_env_refs(a, bound, env, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_free_env_refs(callee, bound, env, out);
            for a in args {
                collect_free_env_refs(a, bound, env, out);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_free_env_refs(receiver, bound, env, out);
            for i in indices {
                collect_free_env_refs(i, bound, env, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            collect_free_env_refs(receiver, bound, env, out);
            collect_free_env_refs(index, bound, env, out);
            collect_free_env_refs(value, bound, env, out);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_free_env_refs(receiver, bound, env, out);
            if let Some(s) = start {
                collect_free_env_refs(s, bound, env, out);
            }
            if let Some(e) = end {
                collect_free_env_refs(e, bound, env, out);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_free_env_refs(receiver, bound, env, out);
            for (_, v) in updates {
                collect_free_env_refs(v, bound, env, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_free_env_refs(cond, bound, env, out);
            collect_free_env_refs(then_branch, bound, env, out);
            collect_free_env_refs(else_branch, bound, env, out);
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for r in rhs {
                collect_free_env_refs(r, bound, env, out);
            }
            let mut inner = bound.clone();
            for v in vars {
                inner.insert(v.id);
            }
            collect_free_env_refs(body, &inner, env, out);
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            let mut inner = bound.clone();
            for p in params {
                inner.insert(p.id);
            }
            for r in requires {
                collect_free_env_refs(r, &inner, env, out);
            }
            for r in reads {
                collect_free_env_refs(r, &inner, env, out);
            }
            collect_free_env_refs(body, &inner, env, out);
        }
        TypedExprKind::SeqComprehension { len, init } => {
            collect_free_env_refs(len, bound, env, out);
            collect_free_env_refs(init, bound, env, out);
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            ..
        } => {
            let mut inner = bound.clone();
            for b in binders {
                inner.insert(b.id);
            }
            if let Some(r) = range {
                collect_free_env_refs(r, &inner, env, out);
            }
            if let Some(t) = term {
                collect_free_env_refs(t, &inner, env, out);
            }
            if let Some(v) = map_val {
                collect_free_env_refs(v, &inner, env, out);
            }
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            ..
        } => {
            let mut inner = bound.clone();
            for b in binders {
                inner.insert(b.id);
            }
            if let Some(r) = range {
                collect_free_env_refs(r, &inner, env, out);
            }
            collect_free_env_refs(body, &inner, env, out);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_free_env_refs(scrutinee, bound, env, out);
            for c in cases {
                let mut inner: HashSet<LocalId> = bound.iter().copied().collect();
                collect_pat_locals(&c.pattern, &mut inner);
                collect_free_env_refs(&c.body, &inner, env, out);
            }
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(_, _)
        | TypedExprKind::CharLit(_, _)
        | TypedExprKind::StringLit(_, _)
        | TypedExprKind::ConstRef(_, _, _, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
}

fn collect_free_env_refs_lhs<S2: BuildHasher>(
    lhs: &TypedAssignLhs,
    bound: &HashSet<LocalId>,
    env: &HashMap<LocalId, BoogieExpr, S2>,
    out: &mut BTreeMap<LocalId, (BoogieExpr, Ty)>,
) {
    match lhs {
        TypedAssignLhs::Local(id, _, ty, _) => {
            if !bound.contains(id)
                && let Some(ev) = env.get(id)
            {
                out.insert(*id, (ev.clone(), ty.clone()));
            }
        }
        TypedAssignLhs::Field { receiver, .. } => {
            collect_free_env_refs(receiver, bound, env, out);
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            collect_free_env_refs(receiver, bound, env, out);
            for i in indices {
                collect_free_env_refs(i, bound, env, out);
            }
        }
    }
}

fn collect_free_env_refs_rhs<S2: BuildHasher>(
    rhs: &TypedAssignRhs,
    bound: &HashSet<LocalId>,
    env: &HashMap<LocalId, BoogieExpr, S2>,
    out: &mut BTreeMap<LocalId, (BoogieExpr, Ty)>,
) {
    match rhs {
        TypedAssignRhs::Expr(e) => collect_free_env_refs(e, bound, env, out),
        TypedAssignRhs::Havoc(_) => {}
    }
}

fn collect_free_env_refs_stmt<S2: BuildHasher>(
    stmt: &TypedStmt,
    bound: &mut HashSet<LocalId>,
    env: &HashMap<LocalId, BoogieExpr, S2>,
    out: &mut BTreeMap<LocalId, (BoogieExpr, Ty)>,
) {
    match &stmt.kind {
        TypedStmtKind::Block(ss) | TypedStmtKind::Opaque { body: ss, .. } => {
            let mut inner = bound.clone();
            for s in ss {
                collect_free_env_refs_stmt(s, &mut inner, env, out);
            }
        }
        TypedStmtKind::VarDecl { vars, init } => {
            if let Some(TypedVarInit::Assign(rhs)) = init {
                for r in rhs {
                    collect_free_env_refs_rhs(r, bound, env, out);
                }
            }
            for v in vars {
                bound.insert(v.id);
            }
            if let Some(TypedVarInit::SuchThat { predicate: e, .. }) = init {
                collect_free_env_refs(e, bound, env, out);
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                collect_free_env_refs_lhs(l, bound, env, out);
            }
            for r in rhs {
                collect_free_env_refs_rhs(r, bound, env, out);
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                collect_free_env_refs_lhs(l, bound, env, out);
            }
            collect_free_env_refs(predicate, bound, env, out);
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            collect_free_env_refs(expr, bound, env, out);
            if let Some(ss) = by_block {
                let mut inner = bound.clone();
                for s in ss {
                    collect_free_env_refs_stmt(s, &mut inner, env, out);
                }
            }
        }
        TypedStmtKind::Assume { expr, .. }
        | TypedStmtKind::AssumeWf { expr }
        | TypedStmtKind::Expect { expr, .. } => {
            collect_free_env_refs(expr, bound, env, out);
        }
        TypedStmtKind::Return { values } => {
            for e in values {
                collect_free_env_refs(e, bound, env, out);
            }
        }
        TypedStmtKind::If { .. }
        | TypedStmtKind::IfCase { .. }
        | TypedStmtKind::While { .. }
        | TypedStmtKind::For { .. }
        | TypedStmtKind::Match { .. }
        | TypedStmtKind::Forall { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Label { .. }
        | TypedStmtKind::MethodCall { .. }
        | TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::Print(_)
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::Yield(_)
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. } => collect_free_env_refs_stmt_ctrl(stmt, bound, env, out),
    }
}

fn collect_free_env_refs_stmt_loop<S2: BuildHasher>(
    stmt: &TypedStmt,
    bound: &HashSet<LocalId>,
    env: &HashMap<LocalId, BoogieExpr, S2>,
    out: &mut BTreeMap<LocalId, (BoogieExpr, Ty)>,
) {
    match &stmt.kind {
        TypedStmtKind::While {
            cond,
            invariants,
            modifies,
            body,
            ..
        } => {
            if let Some(c) = cond {
                collect_free_env_refs(c, bound, env, out);
            }
            for inv in invariants {
                collect_free_env_refs(&inv.expr, bound, env, out);
            }
            for e in modifies {
                collect_free_env_refs(e, bound, env, out);
            }
            if let Some(stmts) = body {
                let mut inner = bound.clone();
                for s in stmts {
                    collect_free_env_refs_stmt(s, &mut inner, env, out);
                }
            }
        }
        TypedStmtKind::For {
            var,
            start,
            end,
            invariants,
            modifies,
            body,
            ..
        } => {
            collect_free_env_refs(start, bound, env, out);
            if let Some(e) = end {
                collect_free_env_refs(e, bound, env, out);
            }
            let mut inner = bound.clone();
            inner.insert(var.id);
            for inv in invariants {
                collect_free_env_refs(&inv.expr, &inner, env, out);
            }
            for e in modifies {
                collect_free_env_refs(e, &inner, env, out);
            }
            if let Some(stmts) = body {
                for s in stmts {
                    collect_free_env_refs_stmt(s, &mut inner, env, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_free_env_refs_stmt_ctrl<S2: BuildHasher>(
    stmt: &TypedStmt,
    bound: &mut HashSet<LocalId>,
    env: &HashMap<LocalId, BoogieExpr, S2>,
    out: &mut BTreeMap<LocalId, (BoogieExpr, Ty)>,
) {
    match &stmt.kind {
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                collect_free_env_refs(c, bound, env, out);
            }
            let mut inner = bound.clone();
            for s in then_branch {
                collect_free_env_refs_stmt(s, &mut inner, env, out);
            }
            if let Some(eb) = else_branch {
                let mut e_inner = bound.clone();
                collect_free_env_refs_stmt(eb, &mut e_inner, env, out);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                collect_free_env_refs(g, bound, env, out);
                let mut inner = bound.clone();
                for s in b {
                    collect_free_env_refs_stmt(s, &mut inner, env, out);
                }
            }
        }
        TypedStmtKind::While { .. } | TypedStmtKind::For { .. } => {
            collect_free_env_refs_stmt_loop(stmt, bound, env, out);
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            collect_free_env_refs(scrutinee, bound, env, out);
            for c in cases {
                let mut inner = bound.clone();
                collect_pat_locals(&c.pattern, &mut inner);
                for s in &c.body {
                    collect_free_env_refs_stmt(s, &mut inner, env, out);
                }
            }
        }
        TypedStmtKind::Forall { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Label { .. }
        | TypedStmtKind::MethodCall { .. }
        | TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::Print(_)
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::Yield(_) => {
            collect_free_env_refs_stmt_spec(stmt, bound, env, out);
        }
        TypedStmtKind::Block(_)
        | TypedStmtKind::Opaque { .. }
        | TypedStmtKind::VarDecl { .. }
        | TypedStmtKind::Assign { .. }
        | TypedStmtKind::AssignSuchThat { .. }
        | TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. } => {}
    }
}

fn collect_free_env_refs_stmt_spec<S2: BuildHasher>(
    stmt: &TypedStmt,
    bound: &mut HashSet<LocalId>,
    env: &HashMap<LocalId, BoogieExpr, S2>,
    out: &mut BTreeMap<LocalId, (BoogieExpr, Ty)>,
) {
    match &stmt.kind {
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            let mut inner = bound.clone();
            for v in binders {
                inner.insert(v.id);
            }
            if let Some(r) = range {
                collect_free_env_refs(r, &inner, env, out);
            }
            for e in ensures {
                collect_free_env_refs(e, &inner, env, out);
            }
            if let Some(stmts) = body {
                for s in stmts {
                    collect_free_env_refs_stmt(s, &mut inner, env, out);
                }
            }
        }
        TypedStmtKind::Calc { lines, .. } => {
            for l in lines {
                collect_free_env_refs(&l.expr, bound, env, out);
                let mut inner = bound.clone();
                for h in &l.hints {
                    for s in h {
                        collect_free_env_refs_stmt(s, &mut inner, env, out);
                    }
                }
            }
        }
        TypedStmtKind::Label { stmt: inner_s, .. } => {
            collect_free_env_refs_stmt(inner_s, bound, env, out);
        }
        TypedStmtKind::MethodCall {
            receiver,
            args,
            outs,
            ..
        } => {
            if let Some(r) = receiver {
                collect_free_env_refs(r, bound, env, out);
            }
            for a in args {
                collect_free_env_refs(a, bound, env, out);
            }
            for o in outs {
                collect_free_env_refs_lhs(o, bound, env, out);
            }
        }
        TypedStmtKind::ExprStmt(e) => collect_free_env_refs(e, bound, env, out),
        TypedStmtKind::Print(es)
        | TypedStmtKind::Yield(es)
        | TypedStmtKind::Modify { frames: es, .. } => {
            for e in es {
                collect_free_env_refs(e, bound, env, out);
            }
        }
        _ => {}
    }
}

fn collect_pat_locals(pat: &TypedPattern, out: &mut HashSet<LocalId>) {
    match pat {
        TypedPattern::Var(v) => {
            out.insert(v.id);
        }
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                collect_pat_locals(a, out);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            collect_pat_locals(left, out);
            collect_pat_locals(right, out);
        }
        TypedPattern::Lit(_) | TypedPattern::Wildcard(..) => {}
    }
}

// Keep products in the same form in quantified patterns and their instances.
// SMT simplification distributes (n - 1) * 2 and loses the match for i * 2.
// Only literal recursive unfolding needs arithmetic evaluated immediately.
fn lower_int_mul(lhs: BoogieExpr, rhs: BoogieExpr, in_lit_unroll: bool) -> BoogieExpr {
    if in_lit_unroll {
        BoogieExpr::bin(BBinOp::Mul, unwrap_lit_int(lhs), unwrap_lit_int(rhs))
    } else {
        BoogieExpr::app("Mul", vec![lhs, rhs])
    }
}

// Use the same prelude functions for literal and symbolic divisors. A
// ground term such as Div(30, 5) is a trigger for a quantified Div(30, k).
// Rewriting only the ground term to SMT div loses the supplied witness.
fn lower_int_div(lhs: BoogieExpr, rhs: BoogieExpr, in_lit_unroll: bool) -> BoogieExpr {
    if in_lit_unroll {
        BoogieExpr::bin(BBinOp::Div, lhs, rhs)
    } else {
        BoogieExpr::app("Div", vec![lhs, rhs])
    }
}

fn lower_int_mod(lhs: BoogieExpr, rhs: BoogieExpr, in_lit_unroll: bool) -> BoogieExpr {
    if in_lit_unroll {
        BoogieExpr::bin(BBinOp::Mod, lhs, rhs)
    } else {
        BoogieExpr::app("Mod", vec![lhs, rhs])
    }
}

fn unwrap_lit_int(expr: BoogieExpr) -> BoogieExpr {
    unwrap_lit_if(expr, |name| name == "LitInt")
}

fn is_lit_real(expr: &BoogieExpr) -> bool {
    matches!(expr, BoogieExpr::App(name, _) if name == "LitReal")
}

fn unwrap_lit_real(expr: BoogieExpr) -> BoogieExpr {
    unwrap_lit_if(expr, |name| name == "LitReal")
}

// TranslateBinaryExpr lifts the literal marker to the result only when
// both operands are marked. This preserves the all-literal recursive
// definition trigger at a call without marking symbolic arithmetic.
fn real_arithmetic(op: BBinOp, lhs: BoogieExpr, rhs: BoogieExpr) -> BoogieExpr {
    let literal = is_lit_real(&lhs) && is_lit_real(&rhs);
    let value = BoogieExpr::bin(op, unwrap_lit_real(lhs), unwrap_lit_real(rhs));
    if literal {
        BoogieExpr::app("LitReal", vec![value])
    } else {
        value
    }
}

fn unwrap_lit_if(mut expr: BoogieExpr, matches_wrapper: impl FnOnce(&str) -> bool) -> BoogieExpr {
    if let BoogieExpr::App(ref name, ref mut args) = expr
        && matches_wrapper(name)
        && args.len() == 1
        && let Some(inner) = args.pop()
    {
        return inner;
    }
    expr
}

fn is_lit_wrapper_name(name: &str) -> bool {
    matches!(
        name,
        "LitInt"
            | "LitBool"
            | "LitChar"
            | "LitReal"
            | "LitSeq"
            | "LitSet"
            | "LitMultiSet"
            | "LitMap"
            | "LitDt"
            | "LitBox"
    )
}

fn is_valid_trigger_atom(expr: &BoogieExpr) -> bool {
    matches!(
        expr,
        BoogieExpr::App(_, _) | BoogieExpr::Select(_, _) | BoogieExpr::Store(_, _, _)
    )
}

fn strip_trigger_wrappers(mut expr: BoogieExpr) -> BoogieExpr {
    loop {
        match expr {
            BoogieExpr::Binary(BBinOp::Lt, ref lhs, ref mut rhs)
                if matches!(lhs.as_ref(), BoogieExpr::IntLit(s) if s == "0")
                    && matches!(rhs.as_ref(), BoogieExpr::Select(..)) =>
            {
                let inner = std::mem::replace(rhs.as_mut(), BoogieExpr::BoolLit(true));
                expr = inner;
            }
            BoogieExpr::App(ref name, ref mut args)
                if args.len() == 1
                    && (name.starts_with("Unbox_") || is_lit_wrapper_name(name))
                    && is_valid_trigger_atom(&args[0]) =>
            {
                if let Some(inner) = args.pop() {
                    expr = inner;
                } else {
                    break;
                }
            }
            // `x in m` of a multiset is `0 < m[x]`; only the multiplicity can be a trigger.
            BoogieExpr::Binary(BBinOp::Lt, zero, multiplicity)
                if matches!(&*zero, BoogieExpr::IntLit(n) if n == "0")
                    && matches!(*multiplicity, BoogieExpr::Select(..)) =>
            {
                expr = *multiplicity;
            }
            _ => break,
        }
    }
    expr
}

pub(crate) fn ty_contains_type_param(ty: &Ty) -> bool {
    match ty {
        Ty::TypeParam { .. } => true,
        Ty::Seq(inner)
        | Ty::Set(inner)
        | Ty::ISet(inner)
        | Ty::MultiSet(inner)
        | Ty::Array { elem: inner, .. } => ty_contains_type_param(inner),
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_contains_type_param(k) || ty_contains_type_param(v),
        Ty::Datatype { args, .. }
        | Ty::Opaque { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. } => args.iter().any(ty_contains_type_param),
        Ty::Tuple(ts) => ts.iter().any(ty_contains_type_param),
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(ty_contains_type_param) || ty_contains_type_param(ret)
        }
        Ty::Subset { base, args, .. } => {
            ty_contains_type_param(base) || args.iter().any(ty_contains_type_param)
        }
        Ty::Newtype { base, .. } => ty_contains_type_param(base),
        _ => false,
    }
}

const CALL_PRECONDITION_ERROR: &str = "a precondition for this call could not be proved";

#[derive(Debug, Clone)]
pub struct TerminationSite {
    pub call: Span,
    pub clause: Option<Span>,
    pub message: String,
    pub forced: bool,
}

#[derive(Debug, Clone)]
pub enum WfItem {
    /// A recursive call can have several bounds, each with its own location.
    Termination(TerminationSite, BoogieExpr),
    Assert(Span, String, BoogieExpr),
    /// Well-formedness check with Boogie subsumption disabled.
    AssertOnly(Span, String, BoogieExpr),
    /// A variable must be initialized before it can be read.
    Assigned(Span, String, BoogieExpr),
    /// A value has a type.
    AssertType(Span, String, BoogieExpr),
    /// Conversion of a newly constructed closure, prior to any application.
    LambdaType(Span, String, BoogieExpr),
    /// A check that stays when the code comes from a refined module.
    Forced(Span, String, BoogieExpr),
    /// A check of a proposition, which Dafny makes for each part. The last field tells if the
    /// proposition is a fact of its own after the checks of its parts.
    Goal(Goal, &'static str, bool),
    /// A check of the `reads` clause.
    Reads(Span, String, BoogieExpr),
    /// A check of the `reads` clause that is not a fact after the check.
    ReadsOnly(Span, String, BoogieExpr),
    /// A `#canCall`-guarded return-type fact. It is emitted as an assumption without folding into
    /// the guard of later checks inside a binder.
    TypeFact(BoogieExpr),
    Assume(BoogieExpr),
    /// Obligations guarded by a single condition (emitted as `if (cond) { ... }` to avoid
    /// duplicating the guard across every leaf obligation).
    Guarded(BoogieExpr, Vec<Self>),
    /// Obligations checked inside `if (*) { ...; assume false; }` so their facts do not leak
    /// to sibling checks (used for per-quantifier reads checks matching Dafny's `b$reqreads#i`).
    Isolated(Vec<Self>),
    Reveal(RevealCmd),
}

impl WfItem {
    pub(super) fn push_mapped(self, f: &dyn Fn(BoogieExpr) -> BoogieExpr, out: &mut Vec<Self>) {
        match self {
            Self::Assert(sp, msg, g) => out.push(Self::Assert(sp, msg, f(g))),
            Self::AssertOnly(sp, msg, g) => out.push(Self::AssertOnly(sp, msg, f(g))),
            Self::Assigned(sp, msg, g) => out.push(Self::Assigned(sp, msg, f(g))),
            Self::LambdaType(sp, msg, g) => out.push(Self::LambdaType(sp, msg, f(g))),
            Self::AssertType(sp, msg, g) => out.push(Self::AssertType(sp, msg, f(g))),
            Self::Termination(site, g) => out.push(Self::Termination(site, f(g))),
            Self::Forced(sp, msg, g) => out.push(Self::Forced(sp, msg, f(g))),
            Self::Goal(mut goal, msg, is_fact) => {
                goal.whole = f(goal.whole);
                for part in &mut goal.parts {
                    part.cond = f(std::mem::replace(&mut part.cond, BoogieExpr::BoolLit(true)));
                }
                out.push(Self::Goal(goal, msg, is_fact));
            }
            Self::Reads(sp, msg, g) => out.push(Self::Reads(sp, msg, f(g))),
            Self::ReadsOnly(sp, msg, g) => out.push(Self::ReadsOnly(sp, msg, f(g))),
            Self::TypeFact(g) => out.push(Self::TypeFact(f(g))),
            Self::Assume(g) => out.push(Self::Assume(f(g))),
            Self::Reveal(cmd) => out.push(Self::Reveal(cmd)),
            Self::Guarded(cond, items) => {
                let mut inner = Vec::with_capacity(items.len());
                for item in items {
                    item.push_mapped(&|g| BoogieExpr::implies(cond.clone(), g), &mut inner);
                }
                for item in inner {
                    item.push_mapped(f, out);
                }
            }
            Self::Isolated(items) => {
                let mut inner = Vec::with_capacity(items.len());
                for item in items {
                    item.push_mapped(f, &mut inner);
                }
                out.push(Self::Isolated(inner));
            }
        }
    }

    pub(super) fn push_with_let(self, binds: &[(String, BoogieExpr)], out: &mut Vec<Self>) {
        if binds.is_empty() {
            out.push(self);
            return;
        }
        match self {
            Self::Assert(sp, msg, g) => {
                out.push(Self::Assert(
                    sp,
                    msg,
                    BoogieExpr::Let(binds.to_vec(), Box::new(g)),
                ));
            }
            Self::AssertOnly(sp, msg, g) => {
                out.push(Self::AssertOnly(
                    sp,
                    msg,
                    BoogieExpr::Let(binds.to_vec(), Box::new(g)),
                ));
            }
            Self::LambdaType(sp, msg, g) => out.push(Self::LambdaType(
                sp,
                msg,
                BoogieExpr::Let(binds.to_vec(), Box::new(g)),
            )),
            Self::AssertType(sp, msg, g) => {
                out.push(Self::AssertType(
                    sp,
                    msg,
                    BoogieExpr::Let(binds.to_vec(), Box::new(g)),
                ));
            }
            Self::Assigned(sp, msg, g) => out.push(Self::Assigned(
                sp,
                msg,
                BoogieExpr::Let(binds.to_vec(), Box::new(g)),
            )),
            Self::Termination(site, g) => out.push(Self::Termination(
                site,
                BoogieExpr::Let(binds.to_vec(), Box::new(g)),
            )),
            Self::Forced(sp, msg, g) => {
                out.push(Self::Forced(
                    sp,
                    msg,
                    BoogieExpr::Let(binds.to_vec(), Box::new(g)),
                ));
            }
            Self::Goal(mut goal, msg, is_fact) => {
                goal.whole = BoogieExpr::Let(binds.to_vec(), Box::new(goal.whole));
                for part in &mut goal.parts {
                    let prev = std::mem::replace(&mut part.cond, BoogieExpr::BoolLit(true));
                    part.cond = BoogieExpr::Let(binds.to_vec(), Box::new(prev));
                }
                out.push(Self::Goal(goal, msg, is_fact));
            }
            Self::Reads(sp, msg, g) => {
                out.push(Self::Reads(
                    sp,
                    msg,
                    BoogieExpr::Let(binds.to_vec(), Box::new(g)),
                ));
            }
            Self::ReadsOnly(sp, msg, g) => {
                out.push(Self::ReadsOnly(
                    sp,
                    msg,
                    BoogieExpr::Let(binds.to_vec(), Box::new(g)),
                ));
            }
            Self::TypeFact(g) => {
                out.push(Self::TypeFact(BoogieExpr::Let(binds.to_vec(), Box::new(g))));
            }
            Self::Assume(g) => {
                out.push(Self::Assume(BoogieExpr::Let(binds.to_vec(), Box::new(g))));
            }
            Self::Reveal(cmd) => out.push(Self::Reveal(cmd)),
            Self::Guarded(cond, items) => {
                let mut inner = Vec::with_capacity(items.len());
                for item in items {
                    item.push_with_let(binds, &mut inner);
                }
                out.push(Self::Guarded(
                    BoogieExpr::Let(binds.to_vec(), Box::new(cond)),
                    inner,
                ));
            }
            Self::Isolated(items) => {
                let mut inner = Vec::with_capacity(items.len());
                for item in items {
                    item.push_with_let(binds, &mut inner);
                }
                out.push(Self::Isolated(inner));
            }
        }
    }

    pub(super) fn into_assumed(self, out: &mut Vec<Self>) {
        match self {
            Self::Assert(_, _, g)
            | Self::Assigned(_, _, g)
            | Self::LambdaType(_, _, g)
            | Self::AssertType(_, _, g)
            | Self::Termination(_, g)
            | Self::Forced(_, _, g)
            | Self::Goal(Goal { whole: g, .. }, ..)
            | Self::Assume(g)
            | Self::TypeFact(g) => out.push(Self::Assume(g)),
            Self::Reveal(cmd) => out.push(Self::Reveal(cmd)),
            Self::AssertOnly(..) | Self::Reads(..) | Self::ReadsOnly(..) | Self::Isolated(_) => {}
            Self::Guarded(cond, items) => {
                let mut inner = Vec::new();
                for item in items {
                    item.into_assumed(&mut inner);
                }
                if !inner.is_empty() {
                    out.push(Self::Guarded(cond, inner));
                }
            }
        }
    }

    pub(super) fn unforce_mut(&mut self) {
        match self {
            Self::Termination(site, _) => site.forced = false,
            Self::Forced(at, message, goal) => {
                *self = Self::Assert(*at, std::mem::take(message), goal.clone());
            }
            Self::Guarded(_, items) => {
                for item in items {
                    item.unforce_mut();
                }
            }
            _ => {}
        }
    }
}

fn item_has_reveal(item: &WfItem) -> bool {
    match item {
        WfItem::Reveal(_) => true,
        WfItem::Guarded(_, inner) | WfItem::Isolated(inner) => inner.iter().any(item_has_reveal),
        _ => false,
    }
}

fn item_has_reads_check(item: &WfItem) -> bool {
    match item {
        WfItem::Reads(..) | WfItem::ReadsOnly(..) => true,
        WfItem::Guarded(_, inner) | WfItem::Isolated(inner) => {
            inner.iter().any(item_has_reads_check)
        }
        _ => false,
    }
}

/// Moves the checks of the `reads` clause from `items` to `postponed`. Dafny does these checks after
/// all clauses of the same kind, so they can use the facts of the later clauses.
pub(super) fn postpone_reads_checks(items: &mut Vec<WfItem>, postponed: &mut Vec<WfItem>) {
    let mut others = Vec::with_capacity(items.len());
    for item in std::mem::take(items) {
        match item {
            WfItem::Reads(..) | WfItem::ReadsOnly(..) => postponed.push(item),
            WfItem::Isolated(mut inner) => {
                let mut inner_reads = Vec::new();
                postpone_reads_checks(&mut inner, &mut inner_reads);
                if !inner_reads.is_empty() {
                    postponed.push(WfItem::Isolated(inner_reads));
                }
                if !inner.is_empty() {
                    others.push(WfItem::Isolated(inner));
                }
            }
            WfItem::Guarded(cond, mut inner) => {
                let mut inner_reads = Vec::new();
                postpone_reads_checks(&mut inner, &mut inner_reads);
                if !inner_reads.is_empty() {
                    postponed.push(WfItem::Guarded(cond.clone(), inner_reads));
                }
                if !inner.is_empty() {
                    others.push(WfItem::Guarded(cond, inner));
                }
            }
            other => others.push(other),
        }
    }
    *items = others;
}

/// Makes the reads checks in the condition of a statement no facts. Dafny gives the checks of
/// such a condition the attribute `{:subsumption 0}`.
pub(super) fn forget_reads_checks(items: &mut [WfItem]) {
    for item in items {
        match item {
            WfItem::Reads(sp, msg, goal) => {
                *item = WfItem::ReadsOnly(*sp, std::mem::take(msg), goal.clone());
            }
            WfItem::Guarded(_, inner) | WfItem::Isolated(inner) => forget_reads_checks(inner),
            _ => {}
        }
    }
}

/// Marks the items from `start` as a branch, and those from `other` as the other branch. Only
/// `hide` and `reveal` need to know the branches; the conditions of the items have the rest.
fn mark_branches(out: &mut Vec<WfItem>, start: usize, other: usize) {
    if out.iter().skip(start).any(item_has_reveal) {
        out.insert(other, WfItem::Reveal(RevealCmd::Else));
        out.insert(start, WfItem::Reveal(RevealCmd::Fork));
        out.push(WfItem::Reveal(RevealCmd::Join));
    }
}

/// Marks the items from `start` as a branch, without items in the other one.
pub(super) fn mark_branch(out: &mut Vec<WfItem>, start: usize) {
    mark_branches(out, start, out.len());
}

/// Marks the items from `start` as a branch that has no way to the items after it.
fn mark_isolated(out: &mut Vec<WfItem>, start: usize) {
    if out.iter().skip(start).any(item_has_reveal) {
        out.push(WfItem::Reveal(RevealCmd::Stop));
        mark_branch(out, start);
    }
}

/// Marks each of the parts that start at `starts` as one of several branches.
fn mark_cases(out: &mut Vec<WfItem>, starts: &[usize]) {
    for pair in starts.windows(2).rev() {
        mark_branches(out, pair[0], pair[1]);
    }
}

/// A separate proof path whose local assumptions cannot escape to its caller.
fn emit_isolated_wf_cmds(
    ctx: &mut LowerCtx<'_>,
    inner: Vec<WfItem>,
    out: &mut Vec<crate::ir::ast::BoogieCmd>,
) {
    let mut then_cmds = Vec::new();
    emit_wf_cmds(ctx, inner, &mut then_cmds);
    if !then_cmds.is_empty() {
        then_cmds.push(crate::ir::ast::BoogieCmd::Assume(BoogieExpr::BoolLit(
            false,
        )));
        out.push(crate::ir::ast::BoogieCmd::If {
            cond: None,
            then_cmds,
            else_cmds: Vec::new(),
        });
    }
}

pub fn emit_wf_cmds(
    ctx: &mut LowerCtx<'_>,
    items: Vec<WfItem>,
    out: &mut Vec<crate::ir::ast::BoogieCmd>,
) {
    for mut item in items {
        if let WfItem::Reads(_, _, check) | WfItem::ReadsOnly(_, _, check) = &mut item
            && holds_by_form(check)
        {
            // It needs no proof, but it counts, and it is in the log.
            *check = BoogieExpr::BoolLit(true);
            ctx.has_call = true;
        }
        let is_forced = matches!(item, WfItem::Forced(..));
        match item {
            WfItem::Termination(site, g) => {
                let mut meta = ctx.alloc_assert(
                    site.call,
                    site.clause,
                    site.message,
                    "termination violation",
                );
                meta.is_forced = site.forced;
                out.push(crate::ir::ast::BoogieCmd::Assert(meta, g));
            }
            WfItem::Assert(sp, msg, g)
            | WfItem::Assigned(sp, msg, g)
            | WfItem::Forced(sp, msg, g) => {
                let mut meta = ctx.alloc_assert(sp, None, msg, "well-formedness");
                meta.is_forced = is_forced;
                out.push(crate::ir::ast::BoogieCmd::Assert(meta, g));
            }
            WfItem::AssertOnly(sp, msg, g) => {
                let meta =
                    ctx.alloc_assert(sp, None, msg, crate::ir::ast::AssertMeta::WF_CHECK_ONLY);
                out.push(crate::ir::ast::BoogieCmd::Assert(meta, g));
            }
            WfItem::LambdaType(sp, msg, g) => {
                let meta =
                    ctx.alloc_assert(sp, None, msg, crate::ir::ast::AssertMeta::LAMBDA_TYPE_CHECK);
                out.push(crate::ir::ast::BoogieCmd::Assert(meta, g));
            }
            WfItem::AssertType(sp, msg, g) => {
                let meta = ctx.alloc_assert(sp, None, msg, crate::ir::ast::AssertMeta::TYPE_CHECK);
                out.push(crate::ir::ast::BoogieCmd::Assert(meta, g));
            }
            WfItem::Goal(goal, message, is_fact) => {
                let mut parts = Vec::with_capacity(goal.parts.len() + 1);
                for part in goal.parts {
                    let mut meta = ctx.alloc_assert(part.at, None, message, "well-formedness");
                    meta.error_message = part.error_message;
                    meta.nested = part.nested;
                    parts.push(crate::ir::ast::BoogieCmd::Assert(meta, part.cond));
                }
                if is_fact && parts.len() > 1 {
                    parts.push(crate::ir::ast::BoogieCmd::Assume(goal.whole.clone()));
                }
                push_goal(ctx, goal.whole, parts, out);
            }
            WfItem::Reads(sp, msg, g) => {
                let meta = ctx.alloc_assert(sp, None, msg, crate::ir::ast::AssertMeta::READS_CHECK);
                out.push(crate::ir::ast::BoogieCmd::Assert(meta, g));
            }
            WfItem::ReadsOnly(sp, msg, g) => {
                let kind = crate::ir::ast::AssertMeta::READS_CHECK_ONLY;
                let meta = ctx.alloc_assert(sp, None, msg, kind);
                out.push(crate::ir::ast::BoogieCmd::Assert(meta, g));
            }
            WfItem::Assume(g) | WfItem::TypeFact(g) => {
                out.push(crate::ir::ast::BoogieCmd::Assume(g));
            }
            WfItem::Reveal(cmd) => out.push(crate::ir::ast::BoogieCmd::Reveal(cmd)),
            WfItem::Isolated(inner) => emit_isolated_wf_cmds(ctx, inner, out),
            WfItem::Guarded(cond, inner) => {
                let single_leaf = inner
                    .iter()
                    .filter(|i| !matches!(i, WfItem::Assume(_) | WfItem::TypeFact(_)))
                    .count()
                    <= 1
                    && !inner
                        .iter()
                        .any(|i| matches!(i, WfItem::Guarded(..)) || item_has_reveal(i));
                if single_leaf {
                    let mut flattened = Vec::with_capacity(inner.len());
                    for sub in inner {
                        sub.push_mapped(&|g| BoogieExpr::implies(cond.clone(), g), &mut flattened);
                    }
                    emit_wf_cmds(ctx, flattened, out);
                } else {
                    let mut then_cmds = Vec::new();
                    emit_wf_cmds(ctx, inner, &mut then_cmds);
                    if !then_cmds.is_empty() {
                        out.push(crate::ir::ast::BoogieCmd::If {
                            cond: Some(cond),
                            then_cmds,
                            else_cmds: Vec::new(),
                        });
                    }
                }
            }
        }
    }
}

pub fn wf_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    wf_expr_inner(ctx, expr, env, None, fuel, out);
}

/// Well-formedness of a precondition. Its reads checks come after all preconditions, where Dafny
/// also knows each part of a clause that it assumed on the path to the check: the operand of a
/// connective, the condition of an `if`, and the body of a quantifier for the same bound variables.
pub(super) fn wf_precondition<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    ctx.in_precondition = true;
    wf_expr_inner(ctx, expr, env, None, fuel, out);
    ctx.in_precondition = false;
}

/// Gives the reads checks in `items` the fact `known`.
fn assume_in_reads_checks(items: &mut [WfItem], known: &BoogieExpr) {
    for item in items {
        match item {
            WfItem::Reads(_, _, check) | WfItem::ReadsOnly(_, _, check) => {
                let goal = std::mem::replace(check, BoogieExpr::BoolLit(true));
                *check = BoogieExpr::implies(known.clone(), goal);
            }
            WfItem::Guarded(_, inner) | WfItem::Isolated(inner) => {
                assume_in_reads_checks(inner, known);
            }
            _ => {}
        }
    }
}

pub fn wf_expr_with_callee_decreases<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(bayleaf_resolve::DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    wf_expr_inner(ctx, expr, env, current_fn, fuel, out);
}

#[allow(clippy::too_many_arguments)]
fn wf_method_call_in_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    stmt_span: Span,
    method: DefId,
    owner_args: &[Ty],
    type_args: &[Ty],
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    if let Some(r) = receiver {
        wf_expr_inner(ctx, r, env, current_fn, fuel, out);
    }
    let Some(callee) = ctx.methods_by_id.get(&method).copied() else {
        return;
    };
    for (i, a) in args.iter().enumerate() {
        if !(callee.params.get(i)).is_some_and(|p| p.is_default_argument(a)) {
            wf_expr_inner(ctx, a, env, current_fn, fuel, out);
        }
    }
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    let mut c_env = HashMap::new();
    let mut next_this: Option<(BoogieExpr, BoogieSort)> = None;
    if let Some(r) = receiver {
        let lr = lower_expr(ctx, r, env, None);
        if let Some(tp) = &callee.this_param {
            let coerced = ctx.coerce_to_expected_sort(lr, &r.ty, &tp.ty);
            c_env.insert(tp.id, coerced.clone());
            next_this = Some((coerced, ctx.sort_of_ty(&tp.ty)));
        }
    } else if let Some(tp) = &callee.this_param
        && let Some(t_e) = prev_this.clone()
    {
        c_env.insert(tp.id, t_e);
    }
    let mapping = ctx.call_type_args(
        callee.enclosing_datatype,
        owner_args,
        &callee.type_params,
        type_args,
    );
    for (p, a) in callee.params.iter().zip(args.iter()) {
        let la = lower_expr(ctx, a, env, None);
        if !p.is_default_argument(a) {
            wf_argument_type(ctx, a, &la, &p.ty, &mapping, out);
        }
        c_env.insert(p.id, ctx.coerce_to_expected_sort(la, &a.ty, &p.ty));
    }
    let owner_tags = ctx.callee_owner_tags(callee.enclosing_datatype, owner_args);
    if let Some((ct, cts)) = next_this {
        ctx.cur_this = Some(ct);
        ctx.cur_this_sort = Some(cts);
    }
    let prev_tp_tags = ctx.active_type_param_tags.clone();
    let prev_tp_tys = ctx.active_type_param_tys.clone();
    let bound_tp_tags: Vec<(u32, BoogieExpr, Ty)> = callee
        .type_params
        .iter()
        .enumerate()
        .map(|(i, tp)| {
            let ta = type_args.get(i).cloned().unwrap_or(Ty::Int);
            (tp.id, ctx.type_tag_expr(&ta), ta)
        })
        .collect();
    ctx.bind_owner_tags(callee.enclosing_datatype, owner_tags);
    for (tp_id, tag, arg) in bound_tp_tags {
        ctx.active_type_param_tags.insert(tp_id, tag);
        ctx.active_type_param_tys.insert(tp_id, arg);
    }
    for req in &callee.requires {
        let cond = lower_expr(ctx, &req.expr, &c_env, fuel.cloned());
        let message = CALL_PRECONDITION_ERROR.to_owned();
        out.push(if ctx.is_refining_callee(callee, stmt_span) {
            WfItem::Forced(stmt_span, message, cond)
        } else {
            WfItem::Assert(stmt_span, message, cond)
        });
    }
    crate::lower::stmt::method_call_termination(ctx, callee, &c_env, None, stmt_span, out);
    for ens in &callee.ensures {
        out.push(WfItem::Assume(lower_expr(
            ctx,
            &ens.expr,
            &c_env,
            fuel.cloned(),
        )));
    }
    ctx.active_type_param_tags = prev_tp_tags;
    ctx.active_type_param_tys = prev_tp_tys;
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
}

fn fold_isolated_wf_items(items: Vec<WfItem>, out: &mut Vec<WfItem>) {
    let mut guard: Option<BoogieExpr> = None;
    for item in items {
        match item {
            WfItem::Assume(a) => {
                guard = Some(match guard {
                    Some(prev) => BoogieExpr::and(prev, a),
                    None => a,
                });
            }
            WfItem::TypeFact(f) => out.push(WfItem::TypeFact(f)),
            WfItem::Reveal(cmd) => out.push(WfItem::Reveal(cmd)),
            check => match &guard {
                Some(p) => {
                    if let Some(WfItem::Guarded(prev_cond, prev_items)) = out.last_mut()
                        && prev_cond == p
                    {
                        prev_items.push(check);
                    } else {
                        out.push(WfItem::Guarded(p.clone(), vec![check]));
                    }
                }
                None => out.push(check),
            },
        }
    }
}

fn wf_var_decl_such_that<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    decl: (Span, &[VarDeclHir], &TypedExpr, bool),
    env: &mut HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let (stmt_span, vars, pred, has_assume) = decl;
    let mut q_env = env.clone();
    let (qvars, type_guard) = wf_bind_vars(ctx, vars, "wst_st", &mut q_env);
    let mut pred_obs = Vec::new();
    wf_expr_inner(ctx, pred, &q_env, current_fn, fuel, &mut pred_obs);
    mark_branch(&mut pred_obs, 0);
    close_wf_items(pred_obs, &qvars, type_guard.as_ref(), out);
    if !has_assume {
        let lp = lower_expr(ctx, pred, &q_env, None);
        let exists_body = match type_guard {
            Some(t) => BoogieExpr::and(t, lp),
            None => lp,
        };
        let ex_assert =
            build_exists_with_witness_candidates(ctx, vars, pred, env, qvars, exists_body, fuel);
        out.push(WfItem::Assert(
            stmt_span,
            choice_error(ctx, pred),
            ex_assert,
        ));
    }
    for v in vars {
        let cv = wf_havoc_local(ctx, "wf_st", &v.ty, out);
        env.insert(v.id, cv);
    }
    out.push(WfItem::Assume(lower_expr(ctx, pred, env, fuel.cloned())));
}

fn wf_var_decl_in_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    decl: (Span, &[VarDeclHir], Option<&TypedVarInit>),
    env: &mut HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let (stmt_span, vars, init) = decl;
    match init {
        Some(TypedVarInit::Assign(rhs)) => {
            for (v, r) in vars.iter().zip(rhs.iter()) {
                if let TypedAssignRhs::Expr(e) = r {
                    wf_expr_inner(ctx, e, env, current_fn, fuel, out);
                    let le = lower_expr(ctx, e, env, fuel.cloned());
                    env.insert(v.id, le);
                }
            }
        }
        Some(TypedVarInit::SuchThat {
            predicate: pred,
            has_assume,
        }) => {
            wf_var_decl_such_that(
                ctx,
                (stmt_span, vars, pred, *has_assume),
                env,
                current_fn,
                fuel,
                out,
            );
        }
        None => {
            for v in vars {
                let cv = wf_havoc_local(ctx, "wf_var", &v.ty, out);
                env.insert(v.id, cv);
            }
        }
    }
}

fn wf_branch_stmts_in_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    stmts: &[TypedStmt],
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    guard: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let mut b_env = env.clone();
    let mut items = Vec::new();
    wf_stmts_in_expr(ctx, stmts, &mut b_env, current_fn, fuel, &mut items);
    let mut asserts = Vec::new();
    fold_isolated_wf_items(items, &mut asserts);
    if let Some(g) = guard {
        if !asserts.is_empty() {
            out.push(WfItem::Guarded(g.clone(), asserts));
        }
    } else {
        out.extend(asserts);
    }
}

fn wf_assign_lhs_targets<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    lhs: &[TypedAssignLhs],
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    for target in lhs {
        match target {
            TypedAssignLhs::Local(..) => {}
            TypedAssignLhs::Field { receiver, span, .. } => {
                wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
                let lr = lower_expr(ctx, receiver, env, fuel.cloned());
                wf_non_null_assert(*span, lr, out);
            }
            TypedAssignLhs::Index {
                receiver,
                indices,
                span,
                ..
            } => {
                wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
                for i in indices {
                    wf_expr_inner(ctx, i, env, current_fn, fuel, out);
                }
                let lr = lower_expr(ctx, receiver, env, fuel.cloned());
                wf_non_null_assert(receiver.span, lr.clone(), out);
                if let Ty::Array { dims, .. } = receiver.ty.unwrap_subset_base() {
                    for (d, idx_e) in indices.iter().enumerate() {
                        let li = lower_expr(ctx, idx_e, env, fuel.cloned());
                        let len = BoogieExpr::app(array_dim_length_fn(*dims, d), vec![lr.clone()]);
                        out.push(WfItem::Assert(
                            index_check_span(indices, d, *span),
                            "index out of range".to_owned(),
                            index_in_range(li, len),
                        ));
                    }
                }
            }
        }
    }
}

fn wf_assign_such_that_in_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    stmt: &TypedStmt,
    env: &mut HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let TypedStmtKind::AssignSuchThat { lhs, predicate } = &stmt.kind else {
        return;
    };
    wf_assign_lhs_targets(ctx, lhs, env, current_fn, fuel, out);
    let lhs_vars: Vec<VarDeclHir> = lhs
        .iter()
        .filter_map(|l| {
            if let TypedAssignLhs::Local(id, name, ty, sp) = l {
                Some(VarDeclHir {
                    id: *id,
                    name: name.clone(),
                    ty: ty.clone(),
                    is_ghost: true,
                    is_assumption: false,
                    is_new: false,
                    is_older: false,
                    default: None,
                    span: *sp,
                })
            } else {
                None
            }
        })
        .collect();
    let init_st = TypedVarInit::SuchThat {
        predicate: predicate.clone(),
        has_assume: false,
    };
    wf_var_decl_in_expr(
        ctx,
        (stmt.span, &lhs_vars, Some(&init_st)),
        env,
        current_fn,
        fuel,
        out,
    );
}

/// Well-formedness of `expr` with every obligation assumed instead of checked.
fn wf_expr_assumed<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let mut obs = Vec::new();
    wf_expr_inner(ctx, expr, env, current_fn, fuel, &mut obs);
    for item in obs {
        item.into_assumed(out);
    }
}

/// The checks for the condition of a statement in an expression.
fn wf_condition_in_stmt<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    condition: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let mut items = Vec::new();
    wf_expr_inner(ctx, condition, env, current_fn, fuel, &mut items);
    forget_reads_checks(&mut items);
    out.append(&mut items);
}

/// Well-formedness assertions for a statement condition do not establish
/// facts for the following statements or the result expression.
fn forget_condition_checks(items: &mut [WfItem]) {
    for item in items {
        match item {
            WfItem::Assert(sp, msg, goal) => {
                *item = WfItem::AssertOnly(*sp, std::mem::take(msg), goal.clone());
            }
            WfItem::Reads(sp, msg, goal) => {
                *item = WfItem::ReadsOnly(*sp, std::mem::take(msg), goal.clone());
            }
            WfItem::Guarded(_, inner) | WfItem::Isolated(inner) => forget_condition_checks(inner),
            _ => {}
        }
    }
}

/// Like `wf_stmt_in_expr` for each statement, with the proof that a marker holds for the next one.
fn wf_stmts_in_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    stmts: &[TypedStmt],
    env: &mut HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let mut next_proof = None;
    for stmt in stmts {
        if let TypedStmtKind::Assert {
            label: Some(label),
            by_block: Some(proof),
            ..
        } = &stmt.kind
            && label == NEXT_STMT_PROOF
        {
            next_proof = Some(proof);
            continue;
        }
        let own_proof = match &stmt.kind {
            TypedStmtKind::MethodCall { by_block, .. } => by_block.as_ref(),
            _ => None,
        };
        let Some(proof) = next_proof.take().or(own_proof) else {
            wf_stmt_in_expr(ctx, stmt, env, current_fn, fuel, out);
            continue;
        };
        let mut checked = Vec::new();
        wf_stmts_in_expr(ctx, proof, &mut env.clone(), current_fn, fuel, &mut checked);
        let mut items = Vec::new();
        wf_stmt_in_expr(ctx, stmt, env, current_fn, fuel, &mut items);
        checked.extend(items.iter().cloned());
        let start = out.len();
        fold_isolated_wf_items(checked, out);
        mark_isolated(out, start);
        // As for a statement outside an expression, the precondition of a call stays unknown.
        let label_guard = match &stmt.kind {
            TypedStmtKind::Assert {
                label: Some(lbl), ..
            } => Some(BoogieExpr::var(format!("$reveal_lbl_{lbl}"))),
            _ => None,
        };
        for item in items {
            assume_non_precond(item, label_guard.as_ref(), out);
        }
    }
}

fn assume_non_precond(item: WfItem, label_guard: Option<&BoogieExpr>, out: &mut Vec<WfItem>) {
    match item {
        WfItem::Assert(_, msg, _) | WfItem::Forced(_, msg, _) if msg == CALL_PRECONDITION_ERROR => {
        }
        WfItem::AssertOnly(..) | WfItem::Reads(..) | WfItem::ReadsOnly(..) => {}
        WfItem::Reveal(cmd) => out.push(WfItem::Reveal(cmd)),
        WfItem::Assert(_, _, cond)
        | WfItem::Assigned(_, _, cond)
        | WfItem::Termination(_, cond)
        | WfItem::Forced(_, _, cond)
        | WfItem::LambdaType(_, _, cond)
        | WfItem::AssertType(_, _, cond)
        | WfItem::Goal(Goal { whole: cond, .. }, ..)
        | WfItem::Assume(cond)
        | WfItem::TypeFact(cond) => {
            let guarded = match label_guard {
                Some(flag) => BoogieExpr::implies(flag.clone(), cond),
                None => cond,
            };
            out.push(WfItem::Assume(guarded));
        }
        WfItem::Isolated(inner) => {
            let mut mapped = Vec::new();
            for sub in inner {
                assume_non_precond(sub, label_guard, &mut mapped);
            }
            if !mapped.is_empty() {
                out.push(WfItem::Isolated(mapped));
            }
        }
        WfItem::Guarded(cond, inner) => {
            let mut mapped = Vec::new();
            for sub in inner {
                assume_non_precond(sub, label_guard, &mut mapped);
            }
            if !mapped.is_empty() {
                out.push(WfItem::Guarded(cond, mapped));
            }
        }
    }
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn wf_stmt_in_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    stmt: &TypedStmt,
    env: &mut HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    match &stmt.kind {
        TypedStmtKind::Assert {
            expr: e,
            label,
            by_block: Some(_),
            ..
        } => {
            let start = out.len();
            wf_condition_in_stmt(ctx, e, env, current_fn, fuel, out);
            forget_condition_checks(&mut out[start..]);
            let assume_lc = lower_expr(ctx, e, env, fuel.cloned());
            let assume_lc = match label {
                Some(lbl) => {
                    BoogieExpr::implies(BoogieExpr::var(format!("$reveal_lbl_{lbl}")), assume_lc)
                }
                None => assume_lc,
            };
            out.push(WfItem::Assume(assume_lc));
        }
        TypedStmtKind::Assert {
            expr: e,
            label,
            error_message,
            ..
        } => {
            let start = out.len();
            wf_condition_in_stmt(ctx, e, env, current_fn, fuel, out);
            forget_condition_checks(&mut out[start..]);
            let assert_lc = lower_assert_expr(ctx, e, env, None);
            let assume_lc = lower_expr(ctx, e, env, None);
            let mut goal = split_goal(ctx, e, assert_lc).with_error(error_message.as_deref());
            for part in &mut goal.parts {
                if !goal.is_split {
                    part.at = stmt.span;
                }
                part.nested.clear();
            }
            out.push(WfItem::Goal(goal, "assertion could not be proved", false));
            let assume_lc = match label {
                Some(lbl) => {
                    BoogieExpr::implies(BoogieExpr::var(format!("$reveal_lbl_{lbl}")), assume_lc)
                }
                None => assume_lc,
            };
            out.push(WfItem::Assume(assume_lc));
        }
        TypedStmtKind::AssumeWf { expr: e } => {
            wf_expr_assumed(ctx, e, env, current_fn, fuel, out);
        }
        TypedStmtKind::Assume {
            expr: e, assume_wf, ..
        } => {
            if *assume_wf {
                wf_expr_assumed(ctx, e, env, current_fn, fuel, out);
            } else {
                wf_condition_in_stmt(ctx, e, env, current_fn, fuel, out);
            }
            out.push(WfItem::Assume(lower_expr(ctx, e, env, fuel.cloned())));
        }
        TypedStmtKind::Expect { expr: e, .. } => {
            wf_condition_in_stmt(ctx, e, env, current_fn, fuel, out);
        }
        TypedStmtKind::Block(stmts) | TypedStmtKind::Opaque { body: stmts, .. } => {
            let mut block_env = env.clone();
            wf_stmts_in_expr(ctx, stmts, &mut block_env, current_fn, fuel, out);
        }
        TypedStmtKind::Label { stmt: inner_s, .. } => {
            wf_stmt_in_expr(ctx, inner_s, env, current_fn, fuel, out);
        }
        TypedStmtKind::VarDecl { vars, init } => wf_var_decl_in_expr(
            ctx,
            (stmt.span, vars, init.as_ref()),
            env,
            current_fn,
            fuel,
            out,
        ),
        TypedStmtKind::Assign { lhs, rhs } => {
            wf_assign_lhs_targets(ctx, lhs, env, current_fn, fuel, out);
            for (idx, r) in rhs.iter().enumerate() {
                if let TypedAssignRhs::Expr(e) = r {
                    wf_expr_inner(ctx, e, env, current_fn, fuel, out);
                    if let Some(TypedAssignLhs::Local(id, ..)) = lhs.get(idx) {
                        let le = lower_expr(ctx, e, env, fuel.cloned());
                        env.insert(*id, le);
                    }
                }
            }
        }
        TypedStmtKind::AssignSuchThat { .. } => {
            wf_assign_such_that_in_expr(ctx, stmt, env, current_fn, fuel, out);
        }
        TypedStmtKind::While {
            cond,
            invariants,
            body,
            ..
        } => wf_while_in_expr(
            ctx,
            cond.as_ref(),
            invariants,
            body.as_deref(),
            env,
            current_fn,
            fuel,
            out,
        ),
        TypedStmtKind::If { .. }
        | TypedStmtKind::MethodCall { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::IfCase { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Print(_)
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::Yield(_)
        | TypedStmtKind::Match { .. }
        | TypedStmtKind::For { .. }
        | TypedStmtKind::Forall { .. }
        | TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {
            wf_stmt_ctrl_in_expr(ctx, stmt, env, current_fn, fuel, out);
        }
    }
}

fn collect_assigned_local_tys(stmts: &[TypedStmt], out: &mut Vec<(LocalId, Ty)>) {
    for stmt in stmts {
        match &stmt.kind {
            TypedStmtKind::Assign { lhs, .. } | TypedStmtKind::AssignSuchThat { lhs, .. } => {
                for l in lhs {
                    if let TypedAssignLhs::Local(id, _, ty, _) = l
                        && !out.iter().any(|(prev, _)| prev == id)
                    {
                        out.push((*id, ty.clone()));
                    }
                }
            }
            TypedStmtKind::Block(inner) | TypedStmtKind::Opaque { body: inner, .. } => {
                collect_assigned_local_tys(inner, out);
            }
            TypedStmtKind::Label { stmt: inner, .. } => {
                collect_assigned_local_tys(std::slice::from_ref(inner.as_ref()), out);
            }
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_assigned_local_tys(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_assigned_local_tys(std::slice::from_ref(eb.as_ref()), out);
                }
            }
            TypedStmtKind::Match { cases, .. } => {
                for c in cases {
                    collect_assigned_local_tys(&c.body, out);
                }
            }
            TypedStmtKind::While {
                body: Some(inner), ..
            }
            | TypedStmtKind::For {
                body: Some(inner), ..
            }
            | TypedStmtKind::Forall {
                body: Some(inner), ..
            } => collect_assigned_local_tys(inner, out),
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn wf_while_in_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    cond: Option<&TypedExpr>,
    invariants: &[bayleaf_resolve::SpecClauseHir],
    body: Option<&[TypedStmt]>,
    env: &mut HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    if let Some(c) = cond {
        wf_expr_inner(ctx, c, env, current_fn, fuel, out);
    }
    for inv in invariants {
        wf_condition_in_stmt(ctx, &inv.expr, env, current_fn, fuel, out);
        let cond_expr = lower_assert_expr(ctx, &inv.expr, env, fuel.cloned());
        let mut goal = split_goal(ctx, &inv.expr, cond_expr);
        for part in &mut goal.parts {
            part.nested.clear();
        }
        out.push(WfItem::Goal(
            goal,
            "this loop invariant could not be proved on entry",
            false,
        ));
    }
    let mut assigned = Vec::new();
    if let Some(b) = body {
        collect_assigned_local_tys(b, &mut assigned);
    }
    for (id, ty) in assigned {
        if env.contains_key(&id) {
            let cv = fresh_const(ctx, "wwhile", &ty);
            if let Some(tc) = ctx.type_constraint(&cv, &ty) {
                out.push(WfItem::Assume(tc));
            }
            env.insert(id, cv);
        }
    }
    for inv in invariants {
        out.push(WfItem::Assume(lower_expr(
            ctx,
            &inv.expr,
            env,
            fuel.cloned(),
        )));
    }
    if let Some(c) = cond {
        wf_expr_inner(ctx, c, env, current_fn, fuel, out);
    }
    if let Some(b) = body {
        let mut body_env = env.clone();
        let mut body_items = Vec::new();
        if let Some(c) = cond {
            body_items.push(WfItem::Assume(lower_expr(ctx, c, &body_env, fuel.cloned())));
        }
        wf_stmts_in_expr(ctx, b, &mut body_env, current_fn, fuel, &mut body_items);
        for inv in invariants {
            wf_condition_in_stmt(ctx, &inv.expr, &body_env, current_fn, fuel, &mut body_items);
            let cond_expr = lower_assert_expr(ctx, &inv.expr, &body_env, fuel.cloned());
            let mut goal = split_goal(ctx, &inv.expr, cond_expr);
            for part in &mut goal.parts {
                part.nested.clear();
            }
            body_items.push(WfItem::Goal(
                goal,
                "this loop invariant could not be proved to be maintained by the loop",
                false,
            ));
        }
        out.push(WfItem::Isolated(body_items));
    }
    if let Some(c) = cond {
        let not_c = BoogieExpr::not(lower_expr(ctx, c, env, fuel.cloned()));
        out.push(WfItem::Assume(not_c));
    }
}

fn wf_calc_or_match_in_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    stmt: &TypedStmt,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    match &stmt.kind {
        TypedStmtKind::Calc { lines, .. } => {
            for line in lines {
                let mut hint_env = env.clone();
                for hint_blk in &line.hints {
                    wf_stmts_in_expr(ctx, hint_blk, &mut hint_env, current_fn, fuel, out);
                }
                wf_condition_in_stmt(ctx, &line.expr, env, current_fn, fuel, out);
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            wf_expr_inner(ctx, scrutinee, env, current_fn, fuel, out);
            // The variables of the patterns take their types from the scrutinee.
            if ctx.mentions_reference(&scrutinee.ty, 0) && !ctx.has_checked_type(scrutinee) {
                wf_element_type(ctx, scrutinee, &scrutinee.ty, env, out);
            }
            let mut starts = Vec::with_capacity(cases.len());
            for c in cases {
                starts.push(out.len());
                let mut c_env = env.clone();
                wf_bind_pat_locals(ctx, &c.pattern, &mut c_env, out);
                wf_stmts_in_expr(ctx, &c.body, &mut c_env, current_fn, fuel, out);
            }
            mark_cases(out, &starts);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn wf_stmt_ctrl_in_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    stmt: &TypedStmt,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    match &stmt.kind {
        TypedStmtKind::ExprStmt(e) => wf_expr_inner(ctx, e, env, current_fn, fuel, out),
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cond_expr = cond.as_ref().map(|c| {
                wf_expr_inner(ctx, c, env, current_fn, fuel, out);
                lower_expr(ctx, c, env, fuel.cloned())
            });
            let start = out.len();
            wf_branch_stmts_in_expr(
                ctx,
                then_branch,
                env,
                current_fn,
                fuel,
                cond_expr.as_ref(),
                out,
            );
            let ends = then_branch.last().is_some_and(|last| {
                matches!(&last.kind, TypedStmtKind::Assume { expr, .. }
                    if matches!(expr.kind, TypedExprKind::BoolLit(false)))
            });
            if ends
                && out
                    .iter()
                    .skip(start)
                    .any(|item| matches!(item, WfItem::Reveal(_)))
            {
                out.push(WfItem::Reveal(RevealCmd::Stop));
            }
            let other = out.len();
            if let Some(eb) = else_branch {
                let not_cond = cond_expr.map(BoogieExpr::not);
                wf_branch_stmts_in_expr(
                    ctx,
                    std::slice::from_ref(eb.as_ref()),
                    env,
                    current_fn,
                    fuel,
                    not_cond.as_ref(),
                    out,
                );
            }
            mark_branches(out, start, other);
        }
        TypedStmtKind::MethodCall {
            method,
            owner_args,
            type_args,
            receiver,
            args,
            ..
        } => {
            ctx.has_call = true;
            wf_method_call_in_expr(
                ctx,
                ctx.call_token(stmt.span),
                *method,
                owner_args,
                type_args,
                receiver.as_ref(),
                args,
                env,
                current_fn,
                fuel,
                out,
            );
        }
        TypedStmtKind::Reveal {
            targets,
            consts,
            labels,
        } => {
            out.extend(ctx.reveal_cmds(&stmt.kind).into_iter().map(WfItem::Reveal));
            for flag in targets.iter().filter_map(|t| ctx.reveal_flag(*t)) {
                out.push(WfItem::Assume(BoogieExpr::var(flag)));
            }
            for e in consts {
                if let Some(def) = const_definition_at(ctx, e, env, fuel.cloned()) {
                    wf_expr_inner(ctx, e, env, current_fn, fuel, out);
                    out.push(WfItem::Assume(def));
                }
            }
            for lbl in labels.iter().filter(|lbl| !lbl.starts_with('$')) {
                out.push(WfItem::Assume(BoogieExpr::var(format!(
                    "$reveal_lbl_{lbl}"
                ))));
            }
        }
        TypedStmtKind::Hide { .. } => {
            out.extend(ctx.reveal_cmds(&stmt.kind).into_iter().map(WfItem::Reveal));
        }
        TypedStmtKind::Calc { .. } | TypedStmtKind::Match { .. } => {
            wf_calc_or_match_in_expr(ctx, stmt, env, current_fn, fuel, out);
        }
        TypedStmtKind::IfCase { cases } => {
            let mut starts = Vec::with_capacity(cases.len());
            for (guard, body, _) in cases {
                starts.push(out.len());
                wf_expr_inner(ctx, guard, env, current_fn, fuel, out);
                let g_boogie = lower_expr(ctx, guard, env, fuel.cloned());
                wf_branch_stmts_in_expr(ctx, body, env, current_fn, fuel, Some(&g_boogie), out);
            }
            mark_cases(out, &starts);
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Modify { frames: values, .. }
        | TypedStmtKind::Yield(values) => {
            for e in values {
                wf_expr_inner(ctx, e, env, current_fn, fuel, out);
            }
        }
        _ => {}
    }
}

fn wf_bind_pat_locals<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    pat: &TypedPattern,
    env: &mut HashMap<LocalId, BoogieExpr, S>,
    out: &mut Vec<WfItem>,
) {
    match pat {
        TypedPattern::Var(v) => {
            let cv = fresh_const(ctx, "wpat", &v.ty);
            if let Some(tc) = ctx.type_constraint(&cv, &v.ty) {
                out.push(WfItem::Assume(tc));
            }
            env.insert(v.id, cv);
        }
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                wf_bind_pat_locals(ctx, a, env, out);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            wf_bind_pat_locals(ctx, left, env, out);
            wf_bind_pat_locals(ctx, right, env, out);
        }
        TypedPattern::Lit(_) | TypedPattern::Wildcard(..) => {}
    }
}

fn pow2_decimal(w: u32) -> String {
    let mut digits: Vec<u8> = vec![1];
    for _ in 0..w {
        let mut carry = 0_u16;
        for d in &mut digits {
            let v = u16::from(*d) * 2 + carry;
            *d = (v % 10) as u8;
            carry = v / 10;
        }
        while carry > 0 {
            digits.push((carry % 10) as u8);
            carry /= 10;
        }
    }
    digits.iter().rev().map(|d| char::from(b'0' + *d)).collect()
}

/// The operands of a short-circuit connective in evaluation order.
const fn connective_operands<'e>(
    op: BinOp,
    left: &'e TypedExpr,
    right: &'e TypedExpr,
) -> Option<(&'e TypedExpr, &'e TypedExpr)> {
    match op {
        BinOp::And | BinOp::Or | BinOp::Implies => Some((left, right)),
        BinOp::Explies => Some((right, left)),
        _ => None,
    }
}

/// A lowered expression. `is_repeatable` means that lowering the expression again gives the same
/// result and leaves `LowerCtx` unchanged.
pub(super) struct LoweredOperand {
    pub(super) expr: BoogieExpr,
    pub(super) is_repeatable: bool,
}

/// Runs `lower` and records whether it took a fresh name or emitted a declaration.
///
/// All other `LowerCtx` state that `lower_expr` writes is restored before it returns, or is a
/// table that returns the same entry on the next lookup.
pub(super) fn lower_observed(
    ctx: &mut LowerCtx<'_>,
    lower: impl FnOnce(&mut LowerCtx<'_>) -> BoogieExpr,
) -> LoweredOperand {
    let mark = ctx.emission_mark();
    let expr = lower(ctx);
    LoweredOperand {
        expr,
        is_repeatable: ctx.emission_mark() == mark,
    }
}

/// Well-formedness of a short-circuit connective: the second operand is checked under a guard
/// from the first. Returns the lowered first operand.
#[allow(clippy::too_many_arguments)]
fn wf_connective<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    op: BinOp,
    left: &TypedExpr,
    right: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) -> Option<LoweredOperand> {
    let (first, second) = connective_operands(op, left, right)?;
    let start = out.len();
    let mut lowered = wf_and_lower_operand(ctx, first, env, current_fn, fuel, out);
    if ctx.in_precondition && op != BinOp::And {
        assume_in_reads_checks(out.get_mut(start..).unwrap_or_default(), &lowered.expr);
    }
    if op == BinOp::Or {
        lowered.expr = BoogieExpr::not(lowered.expr);
    }
    // The first operand has to be well typed before evaluation can reach
    // the second. Keep this fact inside the current branch: closing each
    // check over a quantifier separately would otherwise lose the guard.
    let mut when_reached = lowered.expr.clone();
    for item in &out[start..] {
        if let WfItem::AssertType(_, _, valid) = item {
            when_reached = BoogieExpr::and(valid.clone(), when_reached);
        }
    }
    let start = out.len();
    wf_expr_guarded(ctx, second, env, current_fn, fuel, Some(&when_reached), out);
    mark_branch(out, start);
    if op == BinOp::Or
        && let BoogieExpr::Unary(BUnOp::Not, inner) = lowered.expr
    {
        lowered.expr = *inner;
    }
    Some(lowered)
}

/// Well-formedness of `expr`, then its lowering with no fuel.
///
/// For a chain of connectives this extends the guard of the inner node instead of lowering the
/// whole prefix again. An inner operand that takes fresh names or emits declarations is lowered
/// again, because the repeat is visible in the output.
fn wf_and_lower_operand<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) -> LoweredOperand {
    if let TypedExprKind::Binary { op, left, right } = &expr.kind
        && let Some((_, second)) = connective_operands(*op, left, right)
    {
        // The caller is a connective, so `in_codatatype_ctor` is already false here.
        if let Some(LoweredOperand {
            expr: lowered_first,
            is_repeatable: true,
        }) = wf_connective(ctx, *op, left, right, env, current_fn, fuel, out)
        {
            return lower_observed(ctx, |ctx| {
                let lowered_second = lower_expr(ctx, second, env, None);
                let (ll, lr) = if *op == BinOp::Explies {
                    (lowered_second, lowered_first)
                } else {
                    (lowered_first, lowered_second)
                };
                combine_binary(ctx, *op, ll, lr, &left.ty, &right.ty)
            });
        }
    } else {
        wf_expr_inner(ctx, expr, env, current_fn, fuel, out);
    }
    lower_observed(ctx, |ctx| lower_expr(ctx, expr, env, None))
}

#[allow(clippy::too_many_lines)]
fn wf_binary_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let TypedExprKind::Binary { op, left, right } = &expr.kind else {
        return;
    };
    let op = *op;
    let sp = expr.span;
    match op {
        BinOp::And | BinOp::Implies | BinOp::Or | BinOp::Explies => {
            wf_connective(ctx, op, left, right, env, current_fn, fuel, out);
        }
        _ => {
            wf_expr_inner(ctx, left, env, current_fn, fuel, out);
            wf_expr_inner(ctx, right, env, current_fn, fuel, out);
            let base_lty = left.ty.unwrap_newtype_and_subset_base();
            if let Some(prefix) = fp_prefix(base_lty)
                && matches!(
                    op,
                    BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::Div
                        | BinOp::Lt
                        | BinOp::Le
                        | BinOp::Gt
                        | BinOp::Ge
                        | BinOp::Eq
                        | BinOp::Neq
                )
            {
                let ll = lower_expr(ctx, left, env, None);
                let lr = lower_expr(ctx, right, env, None);
                wf_fp_binary(sp, op, prefix, &ll, &lr, ctx.in_ghost_wf, out);
            } else if matches!(op, BinOp::Div | BinOp::Mod) {
                let lr = lower_expr(ctx, right, env, None);
                let zero = match base_lty {
                    Ty::Real => BoogieExpr::RealLit("0.0".to_owned()),
                    Ty::BitVec(w) if *w > 0 => BoogieExpr::BvLit("0".to_owned(), *w),
                    _ => BoogieExpr::int(0),
                };
                out.push(WfItem::Assert(
                    sp,
                    "possible division by zero".to_owned(),
                    BoogieExpr::bin(BBinOp::Neq, lr, zero),
                ));
            } else if op == BinOp::Sub && matches!(base_lty, Ty::Ordinal) {
                let ll = lower_expr(ctx, left, env, None);
                let lr = lower_expr(ctx, right, env, None);
                out.push(WfItem::Assert(
                    sp,
                    "ordinal subtraction requires right-hand side to be natural".to_owned(),
                    BoogieExpr::app("ORD#IsNat", vec![lr.clone()]),
                ));
                out.push(WfItem::Assert(
                    sp,
                    "ordinal subtraction underflow".to_owned(),
                    BoogieExpr::bin(
                        BBinOp::Le,
                        BoogieExpr::app("ORD#Offset", vec![lr]),
                        BoogieExpr::app("ORD#Offset", vec![ll]),
                    ),
                ));
            } else if matches!(op, BinOp::ShiftLeft | BinOp::ShiftRight)
                && let Ty::BitVec(w) = base_lty
            {
                let lr = lower_expr(ctx, right, env, None);
                wf_shift_amount(ctx, sp, *w, right, lr, out);
            } else if matches!(op, BinOp::BvRotateLeft | BinOp::BvRotateRight)
                && let Ty::BitVec(w) = base_lty
            {
                let lr = lower_expr(ctx, right, env, None);
                let rhs_base = right.ty.unwrap_newtype_and_subset_base();
                match rhs_base {
                    Ty::BitVec(rw) if *rw > 0 => {
                        out.push(WfItem::Assert(
                            sp,
                            format!("rotate amount must not exceed the width of the result ({w})"),
                            BoogieExpr::bin(
                                BBinOp::BvULe,
                                lr,
                                BoogieExpr::BvLit(w.to_string(), *rw),
                            ),
                        ));
                    }
                    _ => {
                        out.push(WfItem::Assert(
                            sp,
                            "rotate amount must be non-negative".to_owned(),
                            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), lr.clone()),
                        ));
                        out.push(WfItem::Assert(
                            sp,
                            format!("rotate amount must not exceed the width of the result ({w})"),
                            BoogieExpr::bin(BBinOp::Le, lr, BoogieExpr::int(i64::from(*w))),
                        ));
                    }
                }
            } else if matches!(op, BinOp::Eq | BinOp::Neq) && !ctx.in_ghost_wf {
                wf_check_no_fp_eq(ctx, sp, &left.ty, &right.ty, out);
                if let Ty::Datatype { id, .. } = base_lty
                    && let Some(dt) = ctx.datatypes_by_id.get(id)
                    && dt.ctors.iter().any(|c| c.is_ghost)
                {
                    let bname = dt.boogie_name.clone();
                    let ghost_names: Vec<String> = dt
                        .ctors
                        .iter()
                        .filter(|c| c.is_ghost)
                        .map(|c| c.name.clone())
                        .collect();
                    let ll = lower_expr(ctx, left, env, None);
                    let lr = lower_expr(ctx, right, env, None);
                    for cn in ghost_names {
                        let disc = format!("is#{bname}.{cn}");
                        out.push(WfItem::Assert(
                            sp,
                            "cannot compare a ghost datatype variant in compiled code".to_owned(),
                            BoogieExpr::and(
                                BoogieExpr::not(BoogieExpr::app(&disc, vec![ll.clone()])),
                                BoogieExpr::not(BoogieExpr::app(&disc, vec![lr.clone()])),
                            ),
                        ));
                    }
                }
            } else if matches!(op, BinOp::Add | BinOp::Sub) && matches!(base_lty, Ty::Char) {
                let ll = lower_expr(ctx, left, env, None);
                let lr = lower_expr(ctx, right, env, None);
                let bop = if op == BinOp::Add {
                    BBinOp::Add
                } else {
                    BBinOp::Sub
                };
                out.push(WfItem::Assert(
                    sp,
                    "char arithmetic result is not guaranteed to be a char".to_owned(),
                    BoogieExpr::app(
                        "char#IsChar",
                        vec![BoogieExpr::bin(
                            bop,
                            BoogieExpr::app("char#ToInt", vec![ll]),
                            BoogieExpr::app("char#ToInt", vec![lr]),
                        )],
                    ),
                ));
            }
            if matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod
            ) && matches!(expr.ty.unwrap_subset_base(), Ty::Newtype { .. })
                && !ctx.map_removal_preserves_type(expr)
            {
                let le = lower_expr(ctx, expr, env, fuel.cloned());
                if let Some(tc) = ctx.type_constraint(&le, &expr.ty) {
                    out.push(WfItem::Assert(
                        sp,
                        format!(
                            "result of operation could not be proved to satisfy newtype constraint for '{}'",
                            expr.ty
                        ),
                        tc,
                    ));
                }
            }
        }
    }
}

fn wf_quantifier_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let TypedExprKind::Quantifier {
        binders,
        range,
        body,
        ..
    } = &expr.kind
    else {
        return;
    };
    // An equation added for trigger selection can move arithmetic out of
    // the branch that guards it. Check the original term at its use site
    // before relying on the type of a fresh variable for the proposition.
    let original = binders.iter().enumerate().find_map(|(index, var)| {
        ctx.prog
            .unlifted_bodies
            .get(&var.id)
            .map(|original| (&binders[..index], &original.body))
    });
    let (binders, body) = original.unwrap_or((binders, body));
    let range = range.as_deref();
    let mut q_env = env.clone();
    let (qvars, tg) = wf_bind_vars(ctx, binders, "wq", &mut q_env);
    let mut inner_obs = Vec::new();
    if let Some(r) = range {
        wf_expr_inner(ctx, r, &q_env, current_fn, fuel, &mut inner_obs);
    }
    let range_guard = range.map(|r| lower_expr(ctx, r, &q_env, None));
    let start = inner_obs.len();
    wf_expr_guarded(
        ctx,
        body,
        &q_env,
        current_fn,
        fuel,
        range_guard.as_ref(),
        &mut inner_obs,
    );
    if ctx.in_precondition && inner_obs.iter().any(item_has_reads_check) {
        let body = lower_expr(ctx, body, &q_env, None);
        let known = match range_guard {
            Some(range) => BoogieExpr::and(range, body),
            None => body,
        };
        assume_in_reads_checks(&mut inner_obs, &known);
    }
    mark_branch(&mut inner_obs, start);
    mark_branch(&mut inner_obs, 0);
    let mut closed = Vec::new();
    close_wf_items(inner_obs, &qvars, tg.as_ref(), &mut closed);
    // Dafny checks result conversions at a fresh choice of the bound variables.
    // A universally closed conversion check must not become a hypothesis for a
    // following expression outside the quantifier.
    if closed
        .iter()
        .any(|item| matches!(item, WfItem::AssertType(..)))
    {
        out.push(WfItem::Isolated(closed));
    } else {
        out.extend(closed);
    }
}

#[allow(clippy::too_many_arguments)]
fn wf_let_such_that_uniqueness<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    sp: Span,
    vars: &[VarDeclHir],
    pred: &TypedExpr,
    body: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    q_env: &HashMap<LocalId, BoogieExpr, S>,
    qvars: &[(String, BoogieSort)],
    exists_body: &BoogieExpr,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let mut q_env2 = env.clone();
    let (qvars2, type_guard2) = wf_bind_vars(ctx, vars, "wst2", &mut q_env2);
    let lp2 = lower_expr(ctx, pred, &q_env2, None);
    let exists_body2 = match type_guard2 {
        Some(t) => BoogieExpr::and(t, lp2),
        None => lp2,
    };
    let body1 = lower_expr(ctx, body, q_env, fuel.cloned());
    let body2 = lower_expr(ctx, body, &q_env2, fuel.cloned());
    let mut all_qvars = qvars.to_vec();
    all_qvars.extend(qvars2);
    out.push(WfItem::Assert(
        sp,
        "to be compilable, the value of a let-such-that expression must be uniquely determined"
            .to_owned(),
        BoogieExpr::forall(
            all_qvars,
            Vec::new(),
            None,
            BoogieExpr::implies(
                BoogieExpr::and(exists_body.clone(), exists_body2),
                ctx.eq_expr(body1, body2, &body.ty),
            ),
        ),
    ));
}

#[allow(clippy::too_many_arguments)]
fn wf_let_such_that<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    sp: Span,
    is_ghost: bool,
    vars: &[VarDeclHir],
    pred: Option<&TypedExpr>,
    body: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    ctx.in_codatatype_ctor = false;
    let mut q_env = env.clone();
    let (qvars, type_guard) = wf_bind_vars(ctx, vars, "wst", &mut q_env);
    let Some(pred) = pred else {
        wf_expr_inner(ctx, body, &q_env, current_fn, fuel, out);
        return;
    };
    let mut pred_obs = Vec::new();
    wf_expr_inner(ctx, pred, &q_env, current_fn, fuel, &mut pred_obs);
    let lp = lower_expr(ctx, pred, &q_env, None);
    // In a function, the reads checks come after the body, where the predicate is known.
    assume_in_reads_checks(&mut pred_obs, &lp);
    mark_branch(&mut pred_obs, 0);
    close_wf_items(pred_obs, &qvars, type_guard.as_ref(), out);
    let exists_body = match type_guard {
        Some(t) => BoogieExpr::and(t, lp),
        None => lp,
    };
    let ex_assert = build_exists_with_witness_candidates(
        ctx,
        vars,
        pred,
        env,
        qvars.clone(),
        exists_body.clone(),
        fuel,
    );
    out.push(WfItem::Assert(
        sp,
        choice_error(ctx, pred),
        ex_assert.clone(),
    ));
    out.push(WfItem::Assume(ex_assert));
    if !is_ghost && !ctx.in_ghost_wf && !qvars.is_empty() {
        wf_let_such_that_uniqueness(
            ctx,
            sp,
            vars,
            pred,
            body,
            env,
            &q_env,
            &qvars,
            &exists_body,
            fuel,
            out,
        );
    }
    let mut b_obs = Vec::new();
    wf_expr_inner(ctx, body, &q_env, current_fn, fuel, &mut b_obs);
    close_wf_items_scoped(b_obs, &qvars, Some(&exists_body), true, out);
}

fn wf_let_tuple<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    tup_let: (&[VarDeclHir], &TypedExpr, &TypedExpr),
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let (vars, r0, body) = tup_let;
    let was_co = ctx.in_codatatype_ctor;
    ctx.in_codatatype_ctor = false;
    wf_expr_inner(ctx, r0, env, current_fn, fuel, out);
    ctx.in_codatatype_ctor = was_co;
    ctx.ensure_tuple_arity(vars.len());
    let lr = lower_expr(ctx, r0, env, None);
    let tup_name = format!("wtup_{}", vars[0].id.0);
    let tup_expr = BoogieExpr::var(&tup_name);
    let mut l_env = env.clone();
    let mut elem_binds = Vec::with_capacity(vars.len());
    for (idx, v) in vars.iter().enumerate() {
        let vname = format!("wlet_{}", v.id.0);
        let proj = BoogieExpr::app(
            format!("_System.Tuple{}._{idx}", vars.len()),
            vec![tup_expr.clone()],
        );
        let unboxed = ctx.unbox_expr(proj, &v.ty);
        if let Some(tc) = ctx.type_constraint(&unboxed, &v.ty) {
            out.push(WfItem::AssertType(
                r0.span,
                ctx.type_check_message(&v.ty, &v.ty),
                BoogieExpr::Let(vec![(tup_name.clone(), lr.clone())], Box::new(tc)),
            ));
        }
        elem_binds.push((vname.clone(), unboxed));
        l_env.insert(v.id, BoogieExpr::var(vname));
    }
    let mut b_obs = Vec::new();
    wf_expr_inner(ctx, body, &l_env, current_fn, fuel, &mut b_obs);
    let outer_binds = [(tup_name, lr)];
    for item in b_obs {
        let mut wrapped = Vec::with_capacity(1);
        item.push_with_let(&elem_binds, &mut wrapped);
        for w in wrapped {
            w.push_with_let(&outer_binds, out);
        }
    }
}

fn wf_let_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let TypedExprKind::Let {
        is_ghost,
        vars,
        is_such_that,
        rhs,
        body,
    } = &expr.kind
    else {
        return;
    };
    if *is_such_that {
        wf_let_such_that(
            ctx,
            expr.span,
            *is_ghost,
            vars,
            rhs.first(),
            body,
            env,
            current_fn,
            fuel,
            out,
        );
        return;
    }
    if vars.len() >= 2
        && rhs.len() == 1
        && let Some(r0) = rhs.first()
    {
        wf_let_tuple(ctx, (vars, r0, body), env, current_fn, fuel, out);
        return;
    }
    let was_co = ctx.in_codatatype_ctor;
    ctx.in_codatatype_ctor = false;
    for r in rhs {
        wf_expr_inner(ctx, r, env, current_fn, fuel, out);
    }
    ctx.in_codatatype_ctor = was_co;
    let mut l_env = env.clone();
    let mut binds = Vec::with_capacity(vars.len());
    for (idx, v) in vars.iter().enumerate() {
        let vname = format!("wlet_{}", v.id.0);
        if let Some(r) = rhs.get(idx) {
            let lr = lower_expr(ctx, r, env, None);
            let coerced = ctx.coerce_to_expected_sort(lr, &r.ty, &v.ty);
            if let Some(tc) = ctx.value_constraint(&coerced, r, &v.ty) {
                out.push(WfItem::AssertType(
                    r.span,
                    ctx.type_check_message(&ctx.own_type(r), &v.ty),
                    tc,
                ));
            }
            out.extend((ctx.widened_arrow_fact(&coerced, r, &v.ty)).map(WfItem::Assume));
            binds.push((vname.clone(), coerced));
            l_env.insert(v.id, BoogieExpr::var(vname));
        } else {
            l_env.insert(v.id, fresh_const(ctx, "wlet_missing", &v.ty));
        }
    }
    let mut b_obs = Vec::new();
    wf_expr_inner(ctx, body, &l_env, current_fn, fuel, &mut b_obs);
    for item in b_obs {
        item.push_with_let(&binds, out);
    }
}

#[allow(clippy::too_many_lines)]
fn wf_index_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let TypedExprKind::Index { receiver, indices } = &expr.kind else {
        return;
    };
    wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
    for i in indices {
        wf_expr_inner(ctx, i, env, current_fn, fuel, out);
    }
    let lr = lower_expr(ctx, receiver, env, None);
    match receiver.ty.unwrap_newtype_and_subset_base() {
        Ty::Seq(_) => {
            if let Some(idx_e) = indices.first() {
                let li = lower_expr(ctx, idx_e, env, None);
                out.push(WfItem::Assert(
                    expr.span,
                    "index out of range".to_owned(),
                    index_in_range(li, BoogieExpr::app("Seq#Length", vec![lr])),
                ));
            }
        }
        Ty::Map(k_ty, _) | Ty::IMap(k_ty, _) => {
            if let Some(idx_e) = indices.first() {
                let li = lower_expr(ctx, idx_e, env, None);
                let dom = BoogieExpr::app("Map#Domain", vec![lr]);
                out.push(WfItem::Assert(
                    expr.span,
                    "element could not be proved to be in domain".to_owned(),
                    BoogieExpr::Select(Box::new(dom), Box::new(ctx.box_expr(li, k_ty))),
                ));
            }
        }
        Ty::MultiSet(_) => {
            if matches!(expr.ty.unwrap_subset_base(), Ty::Newtype { .. }) {
                let le = lower_expr(ctx, expr, env, fuel.cloned());
                if let Some(tc) = ctx.type_constraint(&le, &expr.ty) {
                    out.push(WfItem::Assert(
                        expr.span,
                        format!(
                            "result of operation could not be proved to satisfy newtype constraint for '{}'",
                            expr.ty
                        ),
                        tc,
                    ));
                }
            }
        }
        Ty::Array { dims, elem, .. } => {
            wf_non_null_assert(receiver.span, lr.clone(), out);
            if ctx.in_old_wf {
                wf_ref_allocated_assert(
                    ctx,
                    receiver.span,
                    "target object could not be proved to be allocated in the old state",
                    &lr,
                    out,
                );
            }
            let mut all_bounds = BoogieExpr::BoolLit(true);
            for (d, idx_e) in indices.iter().enumerate() {
                let li = lower_expr(ctx, idx_e, env, None);
                let len = BoogieExpr::app(array_dim_length_fn(*dims, d), vec![lr.clone()]);
                let bounds_d = index_in_range(li, len);
                out.push(WfItem::Assert(
                    index_check_span(indices, d, expr.span),
                    array_index_error(*dims, d),
                    bounds_d.clone(),
                ));
                all_bounds = BoogieExpr::and(all_bounds, bounds_d);
            }
            if let Some(frame) = ctx.cur_reads_frames.clone() {
                out.push(WfItem::Reads(
                    expr.span,
                    frame.access_error(expr),
                    frame.includes(ctx, &lr, FrameTarget::WholeObject),
                ));
            }
            let val = lower_expr(ctx, expr, env, fuel.cloned());
            let mut guard = BoogieExpr::and(
                BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
                all_bounds,
            );
            let ac_fact = if ctx.heap_in_scope {
                ctx.alloc_constraint(&val, elem, &ctx.cur_heap)
            } else {
                None
            };
            if ac_fact.is_some()
                && let Some(recv_ac) = ctx.alloc_constraint(&lr, &receiver.ty, &ctx.cur_heap)
            {
                guard = BoogieExpr::and(guard, recv_ac);
            }
            if let Some(conj) = ctx
                .slot_constraint_at(&val, elem, 0)
                .into_iter()
                .chain(ac_fact)
                .reduce(BoogieExpr::and)
            {
                out.push(WfItem::Assume(BoogieExpr::implies(guard, conj)));
            }
        }
        _ => {}
    }
}

fn wf_slice_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let TypedExprKind::Slice {
        receiver,
        start,
        end,
    } = &expr.kind
    else {
        return;
    };
    let start = start.as_deref();
    let end = end.as_deref();
    wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
    let lr = lower_expr(ctx, receiver, env, None);
    let array = matches!(receiver.ty.unwrap_subset_base(), Ty::Array { .. });
    let len = if array {
        wf_non_null_assert(receiver.span, lr.clone(), out);
        BoogieExpr::app("_System.array.Length", vec![lr.clone()])
    } else {
        BoogieExpr::app("Seq#Length", vec![lr.clone()])
    };
    let lower = start.map_or_else(
        || BoogieExpr::int(0),
        |lo| {
            wf_expr_inner(ctx, lo, env, current_fn, fuel, out);
            let l_lo = lower_expr(ctx, lo, env, None);
            out.push(WfItem::Assert(
                expr.span,
                "lower bound out of range".to_owned(),
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), l_lo.clone()),
                    BoogieExpr::bin(BBinOp::Le, l_lo.clone(), len.clone()),
                ),
            ));
            l_lo
        },
    );
    let upper = if let Some(hi) = end {
        wf_expr_inner(ctx, hi, env, current_fn, fuel, out);
        let l_hi = lower_expr(ctx, hi, env, None);
        let what = if array { "array" } else { "sequence" };
        out.push(WfItem::Assert(
            expr.span,
            format!("upper bound below lower bound or above length of {what}"),
            BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, lower.clone(), l_hi.clone()),
                BoogieExpr::bin(BBinOp::Le, l_hi.clone(), len),
            ),
        ));
        l_hi
    } else {
        len
    };
    if array && let Some(frame) = ctx.cur_reads_frames.clone() {
        // Every index in [lower, upper) must be readable. For a whole-array
        // frame this reduces to membership whenever the range is non-empty.
        out.push(WfItem::Reads(
            expr.span,
            frame.access_error(expr),
            BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Lt, lower, upper),
                frame.includes(ctx, &lr, FrameTarget::WholeObject),
            ),
        ));
    }
}

fn constructor_choices(names: &[&str]) -> String {
    match names {
        [first @ .., last] if first.len() > 1 => {
            format!("'{}', or '{last}'", first.join("', '"))
        }
        _ => format!("'{}'", names.join("' or '")),
    }
}

fn wf_destructor_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let TypedExprKind::DatatypeDestructor {
        receiver,
        datatype,
        field_name,
    } = &expr.kind
    else {
        return;
    };
    let datatype = *datatype;
    wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
    let Some(dt) = ctx.datatypes_by_id.get(&datatype).copied() else {
        return;
    };
    let valid_ctors: Vec<&str> = dt
        .ctors
        .iter()
        .filter(|c| c.params.iter().any(|p| p.name == *field_name))
        .map(|c| c.name.as_str())
        .collect();
    let partial = valid_ctors.len() < dt.ctors.len() && !valid_ctors.is_empty();
    let guard = if partial {
        let lr = lower_expr(ctx, receiver, env, None);
        let mut cond = BoogieExpr::BoolLit(false);
        for cn in &valid_ctors {
            cond = BoogieExpr::or(
                cond,
                BoogieExpr::app(format!("is#{}.{}", dt.boogie_name, cn), vec![lr.clone()]),
            );
        }
        // A pattern reads the field only after the test of the constructor.
        if !ctx.prog.program.ctor_patterns.contains(&expr.span) {
            let names = constructor_choices(&valid_ctors);
            out.push(WfItem::Assert(
                expr.span,
                format!(
                    "destructor '{field_name}' can only be applied to datatype values constructed by {names}"
                ),
                cond.clone(),
            ));
        }
        Some(cond)
    } else {
        None
    };
    if !dt.type_params.is_empty() {
        let val = lower_expr(ctx, expr, env, fuel.cloned());
        if let Some(tc) = ctx.slot_constraint_at(&val, &expr.ty, 0) {
            out.push(WfItem::Assume(match guard {
                Some(c) => BoogieExpr::implies(c, tc),
                None => tc,
            }));
        }
    }
}

#[allow(clippy::too_many_lines)]
fn wf_cast_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let TypedExprKind::Cast { expr: inner, to } = &expr.kind else {
        return;
    };
    let sp = expr.span;
    wf_expr_inner(ctx, inner, env, current_fn, fuel, out);
    let li = lower_expr(ctx, inner, env, None);
    if ctx.mentions_reference(&inner.ty, 0) || ctx.mentions_reference(to, 0) {
        if !(ctx.is_static_subtype(&inner.ty, to) && ctx.has_checked_type(inner)) {
            let value = ctx.coerce_to_expected_sort(li, &inner.ty, to);
            out.push(WfItem::AssertType(
                sp,
                ctx.type_check_message(&inner.ty, to),
                ctx.type_test(&value, inner, to),
            ));
        }
        return;
    }
    if matches!(to, Ty::Arrow { .. }) {
        let own = ctx.own_type(inner).into_owned();
        if let Some(constraint) = ctx.arrow_constraint(&li, &own, to) {
            let message = ctx.type_check_message(&own, to);
            out.push(WfItem::AssertType(sp, message, constraint));
        }
        return;
    }
    let from_base = effective_cast_from_ty(inner, &li).unwrap_newtype_and_subset_base();
    wf_numeric_conversion(ctx, sp, &li, from_base, to, out);
    let to_base = to.unwrap_newtype_and_subset_base();
    match (from_base, to_base) {
        (Ty::Fp64, Ty::Fp32) => {
            out.push(WfItem::Assert(
                sp,
                "the value must be exactly representable as fp32 (if you want rounding, use the approximation operator ~)".to_owned(),
                BoogieExpr::eq(
                    BoogieExpr::app(
                        "fp32_to_fp64",
                        vec![BoogieExpr::app("fp64_to_fp32_RNE", vec![li.clone()])],
                    ),
                    li,
                ),
            ));
        }
        (Ty::Fp32 | Ty::Fp64, Ty::Real) => {
            let prefix = if matches!(from_base, Ty::Fp32) {
                "fp32"
            } else {
                "fp64"
            };
            out.push(WfItem::Assert(
                sp,
                format!("{prefix} value to be converted could not be proved to fit in real"),
                BoogieExpr::app(format!("{prefix}_is_finite"), vec![li]),
            ));
        }
        (Ty::Fp32 | Ty::Fp64, Ty::Int | Ty::Nat) => {
            let prefix = if matches!(from_base, Ty::Fp32) {
                "fp32"
            } else {
                "fp64"
            };
            let r = BoogieExpr::app(format!("{prefix}_to_real"), vec![li.clone()]);
            let floor = BoogieExpr::app("Real#Floor", vec![r.clone()]);
            out.push(WfItem::Assert(
                sp,
                "the real-based number must be an integer (if you want truncation, apply .Floor to the real-based number)".to_owned(),
                BoogieExpr::and(
                    BoogieExpr::app(format!("{prefix}_is_finite"), vec![li]),
                    BoogieExpr::eq(BoogieExpr::app("Real#FromInt", vec![floor]), r),
                ),
            ));
        }
        (Ty::Int | Ty::Nat | Ty::BitVec(0), Ty::Fp32 | Ty::Fp64) => {
            let (prefix, bits_note) = if matches!(to_base, Ty::Fp32) {
                ("fp32", "24")
            } else {
                ("fp64", "53")
            };
            let r = BoogieExpr::app("Real#FromInt", vec![unwrap_lit_int(li)]);
            let roundtripped = BoogieExpr::app(
                format!("{prefix}_to_real"),
                vec![BoogieExpr::app(
                    format!("real_to_{prefix}_RNE"),
                    vec![r.clone()],
                )],
            );
            out.push(WfItem::Assert(
                sp,
                format!(
                    "the integer value must be exactly representable as {prefix} (integers outside ±2^{bits_note} cannot be exactly represented)"
                ),
                BoogieExpr::eq(roundtripped, r),
            ));
        }
        (Ty::Real, Ty::Fp32 | Ty::Fp64) => {
            // Dafny checks the unwrapped real value. LitReal is a trigger marker,
            // not part of RNE. Keeping it inside to_fp hides exact constants from Z3.
            let li = unwrap_lit_real(li);
            let prefix = if matches!(to_base, Ty::Fp32) {
                "fp32"
            } else {
                "fp64"
            };
            let roundtripped = BoogieExpr::app(
                format!("{prefix}_to_real"),
                vec![BoogieExpr::app(
                    format!("real_to_{prefix}_RNE"),
                    vec![li.clone()],
                )],
            );
            out.push(WfItem::Assert(
                sp,
                format!(
                    "the real value must be exactly representable as {prefix} (if you want rounding, use the approximation operator ~)"
                ),
                BoogieExpr::eq(roundtripped, li),
            ));
        }
        _ => {}
    }
    let kind = match to {
        Ty::Nat | Ty::Subset { .. } => "subset type",
        Ty::Newtype { .. } => "newtype",
        _ => return,
    };
    let casted = lower_expr(ctx, expr, env, fuel.cloned());
    if let Some(tc) = ctx.type_constraint(&casted, to) {
        out.push(WfItem::AssertType(
            sp,
            format!(
                "result of operation could not be proved to satisfy {kind} constraint for '{to}'"
            ),
            tc,
        ));
    }
}

/// The checks that a value of the type `from` has a counterpart in the base type `to`.
fn wf_numeric_conversion(
    ctx: &LowerCtx<'_>,
    sp: Span,
    li: &BoogieExpr,
    from: &Ty,
    target: &Ty,
    out: &mut Vec<WfItem>,
) {
    let to = target.unwrap_newtype_and_subset_base();
    let mut check = |msg: String, cond: BoogieExpr| out.push(WfItem::Assert(sp, msg, cond));
    let is_number = matches!(
        to,
        Ty::Int | Ty::Nat | Ty::Real | Ty::Char | Ty::BitVec(_) | Ty::Ordinal
    );
    // The integer that the target must represent.
    let int_value = match from {
        Ty::Real if is_number && !matches!(to, Ty::Real) => {
            let floor = BoogieExpr::app("Real#Floor", vec![li.clone()]);
            check(
                "the real-based number must be an integer (if you want truncation, apply .Floor to the real-based number)"
                    .to_owned(),
                BoogieExpr::eq(
                    li.clone(),
                    BoogieExpr::app("Real#FromInt", vec![floor.clone()]),
                ),
            );
            Some(floor)
        }
        Ty::Ordinal if is_number && !matches!(to, Ty::Ordinal) => {
            check(
                "value to be converted could not be proved to be a natural number".to_owned(),
                BoogieExpr::app("ORD#IsNat", vec![li.clone()]),
            );
            Some(ordinal_offset(li.clone()))
        }
        Ty::Int | Ty::Nat => Some(li.clone()),
        Ty::Char => Some(BoogieExpr::app("char#ToInt", vec![li.clone()])),
        _ => None,
    };
    match to {
        Ty::Ordinal => {
            let source = match from {
                Ty::Int | Ty::Nat => "integer",
                Ty::Real => "real",
                _ => return,
            };
            if let Some(iv) = int_value {
                check(
                    format!("a negative {source} cannot be converted to an ORDINAL"),
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), iv),
                );
            }
        }
        Ty::Char if !matches!(from, Ty::Char) => {
            let (prefix, cond) = match from {
                // No surrogate code fits in fewer than 16 bits.
                Ty::BitVec(w) if *w < 16 || (*w == 16 && !ctx.opts.unicode_char) => return,
                Ty::BitVec(w) => ("bit-vector ", bv_is_char(ctx, li, *w)),
                _ => {
                    let prefix = match from {
                        Ty::Real => "real ",
                        Ty::Ordinal => "ORDINAL ",
                        _ => "",
                    };
                    let iv = int_value.unwrap_or_else(|| li.clone());
                    (prefix, BoogieExpr::app("char#IsChar", vec![iv]))
                }
            };
            check(
                format!("{prefix}value to be converted could not be proved to fit in {target}"),
                cond,
            );
        }
        Ty::BitVec(w) => {
            let cond = match from {
                Ty::BitVec(from_w) if from_w > w => {
                    if *w == 0 {
                        BoogieExpr::eq(li.clone(), BoogieExpr::BvLit("0".to_owned(), *from_w))
                    } else {
                        BoogieExpr::bin(
                            BBinOp::BvULt,
                            li.clone(),
                            BoogieExpr::BvLit(pow2_decimal(*w), *from_w),
                        )
                    }
                }
                _ => match int_value {
                    Some(iv) if *w == 0 => BoogieExpr::eq(iv, BoogieExpr::int(0)),
                    Some(iv) => index_in_range(iv, BoogieExpr::IntLit(pow2_decimal(*w))),
                    None => return,
                },
            };
            check(
                format!("value to be converted could not be proved to fit in {target}"),
                cond,
            );
        }
        _ => {}
    }
}

/// Whether the bit-vector `li` of width `w` is the code of a character.
fn bv_is_char(ctx: &LowerCtx<'_>, li: &BoogieExpr, w: u32) -> BoogieExpr {
    if w <= 32 {
        return BoogieExpr::app("char#IsChar", vec![nat_from_bv(ctx, li.clone(), w)]);
    }
    let lit = |n: &str| BoogieExpr::BvLit(n.to_owned(), w);
    let le = |a: BoogieExpr, b: BoogieExpr| BoogieExpr::bin(BBinOp::BvULe, a, b);
    if ctx.opts.unicode_char {
        let surrogate = BoogieExpr::and(le(lit("55296"), li.clone()), le(li.clone(), lit("57343")));
        BoogieExpr::and(le(li.clone(), lit("1114111")), BoogieExpr::not(surrogate))
    } else {
        le(li.clone(), lit("65535"))
    }
}

fn wf_ref_allocated_assert(
    ctx: &LowerCtx<'_>,
    sp: Span,
    msg: &str,
    expr: &BoogieExpr,
    out: &mut Vec<WfItem>,
) {
    out.push(WfItem::Assert(
        sp,
        msg.to_owned(),
        BoogieExpr::or(
            BoogieExpr::eq(expr.clone(), BoogieExpr::var("null")),
            is_allocated_ref(&ctx.cur_heap, expr.clone()),
        ),
    ));
}

/// The arguments of a call are allocated in the current heap, so only a call in `old` has a check.
fn wf_call_ref_allocated(
    ctx: &LowerCtx<'_>,
    sp: Span,
    msg: &str,
    expr: &BoogieExpr,
    out: &mut Vec<WfItem>,
) {
    if ctx.in_old_wf {
        wf_ref_allocated_assert(ctx, sp, msg, expr, out);
    } else {
        let is_null = BoogieExpr::eq(expr.clone(), BoogieExpr::var("null"));
        let is_allocated = is_allocated_ref(&ctx.cur_heap, expr.clone());
        out.push(WfItem::Assume(BoogieExpr::or(is_null, is_allocated)));
    }
}

#[allow(clippy::too_many_arguments)]
fn wf_function_call_receiver<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    callee: &bayleaf_resolve::FunctionHir,
    uses_heap: bool,
    receiver: &TypedExpr,
    call_span: Span,
    env: &HashMap<LocalId, BoogieExpr, S>,
    call_args: &mut Vec<BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let lr = lower_expr(ctx, receiver, env, None);
    // In `old`, Dafny checks the values also for a function that does not read the heap.
    let checks_old = ctx.in_old_wf && ctx.heap_in_scope;
    if ctx.is_ref_ty(&receiver.ty) {
        if callee.this_param.as_ref().is_some_and(|tp| {
            ctx.is_ref_ty(&tp.ty)
                && matches!(
                    tp.ty.unwrap_newtype_and_subset_base(),
                    Ty::Class {
                        nullable: false,
                        ..
                    } | Ty::Trait {
                        nullable: false,
                        ..
                    } | Ty::Array {
                        nullable: false,
                        ..
                    } | Ty::Object { nullable: false }
                )
        }) {
            if !matches!(receiver.kind, TypedExprKind::This) {
                wf_non_null_assert(call_span, lr.clone(), out);
            }
            if uses_heap && ctx.in_old_wf {
                wf_ref_allocated_assert(
                    ctx,
                    receiver.span,
                    "target object could not be proved to be allocated in the old state",
                    &lr,
                    out,
                );
            }
        }
        if uses_heap || checks_old {
            wf_call_ref_allocated(
                ctx,
                receiver.span,
                "receiver argument could not be proved to be allocated in the state in which the function is invoked",
                &lr,
                out,
            );
        }
        if uses_heap && ctx.heap_in_scope && crate::lower::decls::is_twostate_fn(callee) {
            let old_h = ctx.old_heap.clone();
            let old_alloc = lower_allocated_val(ctx, lr.clone(), &receiver.ty, &old_h);
            out.push(WfItem::Assert(
                receiver.span,
                "receiver could not be proved to be allocated in the two-state function's previous state".to_owned(),
                old_alloc,
            ));
        }
    }
    let coerced = if let Some(tp) = callee.this_param.as_ref() {
        ctx.coerce_to_expected_sort(lr, &receiver.ty, &tp.ty)
    } else {
        lr
    };
    call_args.push(coerced);
}

/// `x << n` and `x >> n` on bit-vectors: Dafny converts `n` to a bit-vector that is just wide
/// enough for the width of `x`.
fn wf_shift_amount(
    ctx: &LowerCtx<'_>,
    op: Span,
    w: u32,
    n: &TypedExpr,
    ln: BoogieExpr,
    out: &mut Vec<WfItem>,
) {
    let k = w.bit_width();
    let fits = format!(
        "when converting shift amount to a bit vector, the value to be converted could not be proved to fit in bv{k}"
    );
    let in_width = format!("shift amount must not exceed the width of the result ({w})");
    match n.ty.unwrap_newtype_and_subset_base() {
        Ty::BitVec(0) => {}
        Ty::BitVec(nw) => {
            if *nw > k {
                out.push(WfItem::Assert(
                    n.span,
                    fits,
                    BoogieExpr::bin(
                        BBinOp::BvULt,
                        ln.clone(),
                        BoogieExpr::BvLit(pow2_decimal(k), *nw),
                    ),
                ));
            }
            // A narrower amount cannot hold a value above the width.
            if *nw >= k {
                out.push(WfItem::Assert(
                    op,
                    in_width,
                    BoogieExpr::bin(BBinOp::BvULe, ln, BoogieExpr::BvLit(w.to_string(), *nw)),
                ));
            }
        }
        from => {
            let ln = if matches!(from, Ty::Int | Ty::Nat) {
                ln
            } else {
                ctx.coerce_to_expected_sort(ln, from, &Ty::Int)
            };
            out.push(WfItem::Assert(
                n.span,
                fits,
                index_in_range(ln.clone(), BoogieExpr::IntLit(pow2_decimal(k))),
            ));
            out.push(WfItem::Assert(
                op,
                in_width,
                BoogieExpr::bin(BBinOp::Le, ln, BoogieExpr::int(i64::from(w))),
            ));
        }
    }
}

/// Checks that the default value of a parameter has the type of the parameter.
pub(super) fn wf_default_value_type(
    ctx: &LowerCtx<'_>,
    value: &TypedExpr,
    lowered: &BoogieExpr,
    param_ty: &Ty,
    out: &mut Vec<WfItem>,
) {
    wf_argument_type(ctx, value, lowered, param_ty, &[], out);
}

/// Checks that argument `a`, with the value `value`, has the type of its parameter in this call.
fn wf_argument_type(
    ctx: &LowerCtx<'_>,
    a: &TypedExpr,
    value: &BoogieExpr,
    param_ty: &Ty,
    type_args: &[(u32, Ty)],
    out: &mut Vec<WfItem>,
) {
    if mentions_type_param(param_ty) {
        merge_number_checks(ctx, a, out);
    }
    if let Some(c) = ctx.argument_constraint(value, a, param_ty, type_args) {
        out.push(if c.is_known {
            WfItem::Assume(c.constraint)
        } else {
            let message = ctx.type_check_message(&ctx.own_type(a), &c.ty);
            if matches!(a.kind, TypedExprKind::Lambda { .. }) {
                // Check the conversion apart from the call. Its synthetic
                // applications are not uses of the closure in the program.
                WfItem::Isolated(vec![WfItem::LambdaType(
                    a.value_span(),
                    message,
                    c.constraint,
                )])
            } else {
                WfItem::AssertType(ctx.value_span(a), message, c.constraint)
            }
        });
    }
    let param_ty = param_ty.substitute_params(type_args);
    out.extend((ctx.widened_arrow_fact(value, a, &param_ty)).map(WfItem::Assume));
}

fn mentions_type_param(ty: &Ty) -> bool {
    let mut found = matches!(ty, Ty::TypeParam { .. });
    ty.for_each_child(&mut |child| found = found || mentions_type_param(child));
    found
}

/// A number without variables, such as `-1`.
pub(super) fn is_number(e: &TypedExpr) -> bool {
    match &e.kind {
        TypedExprKind::IntLit(_) => true,
        TypedExprKind::Unary { expr, .. } => is_number(expr),
        TypedExprKind::Binary { left, right, .. } => is_number(left) && is_number(right),
        _ => false,
    }
}

/// Makes one check of the checks in `out` for the elements of `display`, if all elements are numbers.
/// For an argument whose type has a type parameter, Dafny infers `seq<int>` for `[-1]`, and reports
/// the display and not the element.
fn merge_number_checks(ctx: &LowerCtx<'_>, display: &TypedExpr, out: &mut Vec<WfItem>) {
    let elems = display_elements(ctx, display);
    if elems.is_empty()
        || matches!(display.kind, TypedExprKind::MapDisplay { .. })
        || !(elems.iter()).all(|(x, ty)| is_number(x) && **ty == Ty::Nat)
    {
        return;
    }
    let mut conditions = Vec::new();
    for item in std::mem::take(out) {
        match item {
            WfItem::AssertType(span, _, condition) if elems.iter().any(|(x, _)| x.span == span) => {
                conditions.push(condition);
            }
            other => out.push(other),
        }
    }
    if let Some(condition) = conditions.into_iter().reduce(BoogieExpr::and) {
        let own = (display.ty.unwrap_subset_base()).map_children(&mut |_| Ty::Int);
        let message = ctx.type_check_message(&own, &display.ty);
        out.push(WfItem::AssertType(
            display.display_span(),
            message,
            condition,
        ));
    }
}

/// The values of a collection display that need a check, each with the type that it must have.
fn display_elements<'a>(
    ctx: &LowerCtx<'_>,
    display: &'a TypedExpr,
) -> Vec<(&'a TypedExpr, &'a Ty)> {
    let is_checked = ctx.prog.program.type_system_refresh || !display.is_null_display();
    match (&display.kind, display.ty.unwrap_subset_base()) {
        (
            TypedExprKind::SeqDisplay(elems)
            | TypedExprKind::SetDisplay { elems, .. }
            | TypedExprKind::MultiSetDisplay(elems),
            Ty::Seq(ty) | Ty::Set(ty) | Ty::ISet(ty) | Ty::MultiSet(ty),
        ) if is_checked => elems.iter().map(|x| (x, ty.as_ref())).collect(),
        (
            TypedExprKind::MapDisplay { entries, .. },
            Ty::Map(key_ty, value_ty) | Ty::IMap(key_ty, value_ty),
        ) => (entries.iter())
            .flat_map(|(k, v)| {
                let value = is_checked.then_some((v, value_ty.as_ref()));
                std::iter::once((k, key_ty.as_ref())).chain(value)
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// Checks that `e`, an element of a collection or a tuple, has the type `ty`.
fn wf_element_type<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    e: &TypedExpr,
    ty: &Ty,
    env: &HashMap<LocalId, BoogieExpr, S>,
    out: &mut Vec<WfItem>,
) {
    let le = lower_expr(ctx, e, env, None);
    let value = ctx.coerce_to_expected_sort(le, &e.ty, ty);
    let Some(constraint) = ctx.value_constraint(&value, e, ty) else {
        return;
    };
    if is_natural_literal_bound(&constraint) {
        // The check counts, but the solver does not need it.
        ctx.has_call = true;
        return;
    }
    let message = ctx.type_check_message(&ctx.own_type(e), ty);
    out.push(WfItem::AssertType(e.display_span(), message, constraint));
}

/// True for the condition `0 <= n`, where `n` is a literal without a sign.
fn is_natural_literal_bound(condition: &BoogieExpr) -> bool {
    let BoogieExpr::Binary(BBinOp::Le, low, value) = condition else {
        return false;
    };
    let value = match value.as_ref() {
        BoogieExpr::App(name, args) if name == "LitInt" && args.len() == 1 => &args[0],
        value => value,
    };
    matches!(low.as_ref(), BoogieExpr::IntLit(zero) if zero == "0")
        && matches!(value, BoogieExpr::IntLit(n) if n.bytes().all(|b| b.is_ascii_digit()))
}

#[allow(clippy::too_many_arguments)]
fn wf_function_call_args<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    callee: &bayleaf_resolve::FunctionHir,
    uses_heap: bool,
    args: &[TypedExpr],
    type_args: &[(u32, Ty)],
    env: &HashMap<LocalId, BoogieExpr, S>,
    call_args: &mut Vec<BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    for (i, a) in args.iter().enumerate() {
        let la = lower_expr(ctx, a, env, None);
        let message = "argument could not be proved to be allocated in the state in which the function is invoked";
        let checks_old = ctx.in_old_wf && ctx.heap_in_scope;
        if ctx.is_ref_ty(&a.ty) {
            if uses_heap || checks_old {
                wf_call_ref_allocated(ctx, a.span, message, &la, out);
            }
        } else if checks_old && !ctx.is_no_references_ty(&a.ty) {
            let heap = ctx.cur_heap.clone();
            let is_allocated = lower_allocated_val(ctx, la.clone(), &a.ty, &heap);
            out.push(WfItem::Assert(a.span, message.to_owned(), is_allocated));
        }
        if uses_heap
            && ctx.heap_in_scope
            && crate::lower::decls::is_twostate_fn(callee)
            && callee
                .params
                .get(i)
                .is_some_and(|p| !p.is_new && !ctx.is_no_references_ty(&p.ty))
            && !ctx.is_no_references_ty(&a.ty)
        {
            let old_h = ctx.old_heap.clone();
            let old_alloc = lower_allocated_val(ctx, la.clone(), &a.ty, &old_h);
            let pname = callee.params.get(i).map_or("?", |p| p.name.as_str());
            out.push(WfItem::Assert(
                a.span,
                format!(
                    "argument for parameter '{pname}' could not be proved to be allocated in the two-state function's previous state"
                ),
                old_alloc,
            ));
        }
        let coerced = if let Some(p) = callee.params.get(i) {
            if !p.is_default_argument(a) {
                wf_argument_type(ctx, a, &la, &p.ty, type_args, out);
            }
            ctx.coerce_to_expected_sort(la, &a.ty, &p.ty)
        } else {
            la
        };
        call_args.push(coerced);
    }
}

#[allow(clippy::too_many_lines)]
fn wf_function_call_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let sp = expr.span;
    let TypedExprKind::FunctionCall {
        at_label,
        func,
        owner_args,
        type_args,
        receiver,
        args,
        prefix_k,
    } = &expr.kind
    else {
        return;
    };
    let callee = ctx.functions_by_id.get(func).copied();
    if callee.is_some_and(|f| is_function_value_ref(f, type_args, &expr.ty, args)) {
        ctx.in_codatatype_ctor = false;
        if let Some(r) = receiver {
            wf_expr_inner(ctx, r, env, current_fn, fuel, out);
        }
        return;
    }
    let was_co = ctx.in_codatatype_ctor;
    let callee_abstemious = callee.is_some_and(|c| c.is_abstemious);
    ctx.in_codatatype_ctor = false;
    if let Some(k) = prefix_k {
        wf_expr_inner(ctx, k, env, current_fn, fuel, out);
        if !matches!(k.ty.unwrap_subset_base(), Ty::Nat | Ty::Ordinal) {
            let lk = lower_expr(ctx, k, env, None);
            out.push(WfItem::Assert(
                k.span,
                "prefix predicate depth must be non-negative".to_owned(),
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), lk),
            ));
        }
    }
    if let Some(r) = receiver {
        wf_expr_inner(ctx, r, env, current_fn, fuel, out);
    }
    ctx.in_codatatype_ctor = was_co && callee_abstemious;
    for (i, a) in args.iter().enumerate() {
        let param = callee.and_then(|c| c.params.get(i));
        if !param.is_some_and(|p| p.is_default_argument(a)) {
            wf_argument(ctx, expr.span, a, env, current_fn, fuel, out);
        }
    }
    ctx.in_codatatype_ctor = was_co;

    let Some(callee) = callee else {
        return;
    };
    let mut call_args = Vec::new();
    let uses_heap = ctx.heap_funcs.contains(func);
    if uses_heap {
        if crate::lower::decls::is_twostate_fn(callee) {
            call_args.push(labeled_heap(ctx, at_label.as_deref()));
        }
        call_args.push(ctx.cur_heap.clone());
    }
    call_args.extend(ctx.fn_tag_args(callee, owner_args, type_args));
    if let Some(r) = receiver
        && !callee.is_static
        && callee.this_param.is_some()
    {
        wf_function_call_receiver(ctx, callee, uses_heap, r, sp, env, &mut call_args, out);
    }
    let mapping = ctx.call_type_args(
        callee.enclosing_datatype,
        owner_args,
        &callee.type_params,
        type_args,
    );
    wf_function_call_args(
        ctx,
        callee,
        uses_heap,
        args,
        &mapping,
        env,
        &mut call_args,
        out,
    );
    if callee.reads_star_star
        && !ctx.skips_reads_checks
        && !ctx.cur_reads_star_star
        && (current_fn.is_some() || ctx.cur_reads_frames.is_some())
    {
        out.push(WfItem::Assert(
            sp,
            "insufficient reads clause to invoke function".to_owned(),
            BoogieExpr::BoolLit(false),
        ));
    }
    if !callee.requires.is_empty() {
        let (specialized, mut parts) =
            precondition_parts(ctx, callee, owner_args, type_args, &call_args);
        let whole = specialized.unwrap_or_else(|| {
            BoogieExpr::app(format!("{}#pre", callee.boogie_name), call_args.clone())
        });
        for part in &mut parts {
            part.nested.insert(0, part.at);
            part.at = sp;
        }
        let goal = Goal {
            whole,
            is_split: parts.len() > 1,
            parts,
        };
        let message = "function precondition could not be proved";
        out.push(WfItem::Goal(goal, message, true));
    }
    wf_check_callee_decreases(ctx, expr, callee, was_co, env, out);
    out.extend(super::reads::check_function_call(ctx, expr, callee, env));
    if !mapping.is_empty() && ty_contains_type_param(&callee.return_ty) {
        let call_expr = lower_expr(ctx, expr, env, fuel.cloned());
        // The generic result has the instantiated representation as well
        // as its refinement. Only a checked call provides this fact.
        if let Some(tc) = ctx.slot_constraint_at(&call_expr, &expr.ty, 0) {
            let can_call = BoogieExpr::app(format!("{}#canCall", callee.boogie_name), call_args);
            out.push(WfItem::TypeFact(BoogieExpr::implies(can_call, tc)));
        }
    }
}

fn wf_check_callee_decreases<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    callee: &bayleaf_resolve::FunctionHir,
    was_co: bool,
    env: &HashMap<LocalId, BoogieExpr, S>,
    out: &mut Vec<WfItem>,
) {
    let TypedExprKind::FunctionCall {
        receiver,
        args,
        prefix_k,
        ..
    } = &expr.kind
    else {
        return;
    };
    let Some(measure) = ctx.caller.clone() else {
        return;
    };
    let is_by_method_call =
        callee.by_method.is_some() && ctx.prog.program.by_method_calls.contains(&expr.span);
    let scc_id = if is_by_method_call {
        callee.by_method_scc_id
    } else {
        callee.scc_id
    };
    let own_postcondition =
        measure.part == crate::lower::stmt::CallerPart::Postcondition && measure.id() == callee.id;
    if (!own_postcondition && !measure.is_recursive_call(scc_id))
        || (prefix_k.is_none()
            && matches!(
                callee.kind,
                bayleaf_syntax::FunctionKind::GreatestPredicate
                    | bayleaf_syntax::FunctionKind::LeastPredicate
            ))
        || is_corecursive_call(ctx, &measure, callee, was_co)
    {
        return;
    }
    if measure.part == crate::lower::stmt::CallerPart::DefaultValue {
        let message = measure.message().to_owned();
        out.push(WfItem::Assert(
            expr.span,
            message,
            BoogieExpr::BoolLit(false),
        ));
        return;
    }
    let (new_decs, new_tys, params) =
        crate::lower::stmt::eval_callee_decreases(ctx, callee, receiver.as_deref(), args, env);
    let heap = ctx.cur_heap.clone();
    let (old_decs, old_tys) = measure.lower(ctx, heap);
    let own_result = measure.own_result(ctx, callee, &params);
    measure.check_termination(
        ctx,
        expr.span,
        (&new_decs, &new_tys),
        (&old_decs, &old_tys),
        own_result.as_ref(),
        out,
    );
}

/// Whether the call is co-recursive. Dafny permits this only in the body of a function, and only
/// if all members of the component are functions.
fn is_corecursive_call(
    ctx: &LowerCtx<'_>,
    measure: &crate::lower::stmt::CallerMeasure,
    callee: &bayleaf_resolve::FunctionHir,
    was_co: bool,
) -> bool {
    let is_mixed = (callee.scc_id).is_some_and(|scc| ctx.prog.program.mixed_sccs.contains(&scc));
    if measure.part != crate::lower::stmt::CallerPart::FunctionBody || is_mixed {
        return false;
    }
    let Some(function) = ctx.functions_by_id.get(&measure.id()) else {
        return false;
    };
    let returns_co = returns_codatatype_or_co_dt(ctx, &callee.return_ty)
        || returns_codatatype_or_co_dt(ctx, &function.return_ty);
    (was_co && returns_co)
        || (!callee.has_explicit_decreases
            && !function.has_explicit_decreases
            && returns_codatatype(ctx, &callee.return_ty)
            && !crate::lower::coinduction::has_unguarded_co_cycle(ctx, measure.id(), callee.id))
}

/// Checks that each new value in a datatype update has the type of its field.
fn wf_datatype_update_values<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    datatype: DefId,
    result_ty: &Ty,
    updates: &[(String, TypedExpr)],
    env: &HashMap<LocalId, BoogieExpr, S>,
    out: &mut Vec<WfItem>,
) {
    let Some(&dt) = ctx.datatypes_by_id.get(&datatype) else {
        return;
    };
    let mapping = match result_ty.unwrap_subset_base() {
        Ty::Datatype { args, .. } => type_param_mapping(&dt.type_params, args),
        _ => Vec::new(),
    };
    for (name, value) in updates {
        let field = dt
            .ctors
            .iter()
            .flat_map(|c| &c.params)
            .find(|p| p.name == *name);
        if let Some(field) = field {
            let lv = lower_expr(ctx, value, env, None);
            wf_argument_type(ctx, value, &lv, &field.ty, &mapping, out);
        }
    }
}

/// `f.requires(x)` or `f.reads(x)`, if `expr` is `(f.requires)(x)` or `(f.reads)(x)`.
pub(super) fn function_member_call(expr: &TypedExpr) -> Option<TypedExpr> {
    let TypedExprKind::Apply { callee, args } = &expr.kind else {
        return None;
    };
    let TypedExprKind::FieldRead {
        receiver, field, ..
    } = &callee.kind
    else {
        return None;
    };
    if !matches!(receiver.ty.unwrap_subset_base(), Ty::Arrow { .. }) {
        return None;
    }
    let (callee, args) = (receiver.clone(), args.clone());
    let kind = match field.as_str() {
        "requires" => TypedExprKind::ArrowRequires { callee, args },
        "reads" => TypedExprKind::ArrowReads { callee, args },
        _ => return None,
    };
    Some(TypedExpr {
        kind,
        ty: expr.ty.clone(),
        span: expr.span,
    })
}

/// The checks of a function value and its arguments, for `f(x)`, `f.requires(x)` and `f.reads(x)`.
fn wf_application_parts<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    callee: &TypedExpr,
    args: &[TypedExpr],
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    wf_expr_inner(ctx, callee, env, current_fn, fuel, out);
    for a in args {
        wf_expr_inner(ctx, a, env, current_fn, fuel, out);
    }
    if let Ty::Arrow { params, .. } = callee.ty.unwrap_subset_base() {
        for (param_ty, a) in params.iter().zip(args) {
            let la = lower_expr(ctx, a, env, None);
            wf_argument_type(ctx, a, &la, param_ty, &[], out);
        }
    }
    // A function value may come from a field or an application instead
    // of a formal parameter. Its type gives the same frame at the call.
    let ty = ctx.own_type(callee);
    if matches!(
        ty.unwrap_subset_base(),
        Ty::Arrow {
            kind: ArrowKind::Total,
            ..
        }
    ) {
        let value = lower_expr(ctx, callee, env, fuel.cloned());
        let facts = ctx.arrow_facts(&value, ty.unwrap_subset_base());
        out.extend(facts.into_iter().map(WfItem::TypeFact));
    }
}

/// The checks of `(f.requires)(x)` and `(f.reads)(x)`. These are the ones of `f.requires(x)` and
/// `f.reads(x)`, but Dafny knows that a `-->` reads nothing only if the precondition holds.
fn wf_function_member_call<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    call: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    wf_expr_inner(ctx, call, env, current_fn, fuel, out);
    let (TypedExprKind::ArrowRequires { callee, args }
    | TypedExprKind::ArrowReads { callee, args }) = &call.kind
    else {
        return;
    };
    let Ty::Arrow {
        kind: ArrowKind::Partial,
        params,
        ..
    } = ctx.own_type(callee).unwrap_subset_base().clone()
    else {
        return;
    };
    let mut call_args = vec![ctx.arrow_heap(callee), lower_expr(ctx, callee, env, None)];
    for (a, ty) in args.iter().zip(&params) {
        let arg = lower_expr(ctx, a, env, None);
        call_args.push(ctx.box_expr(arg, ty));
    }
    let requires = ensure_requires_decl(ctx, args.len());
    let precondition = BoogieExpr::app(requires, call_args.clone());
    if matches!(call.kind, TypedExprKind::ArrowReads { .. }) {
        let message = "function precondition could not be proved".to_owned();
        out.push(WfItem::Assert(call.span, message, precondition));
        return;
    }
    let mut checks = Vec::new();
    check_function_value_reads(ctx, call.span, callee, call_args, current_fn, &mut checks);
    for item in checks {
        item.push_mapped(&|goal| BoogieExpr::or(precondition.clone(), goal), out);
    }
}

fn wf_apply_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    // A parenthesized callee starts at its own opening parenthesis.
    let parenthesis = ctx
        .prog
        .program
        .call_tokens
        .get(&expr.span)
        .copied()
        .filter(|token| token.start == expr.span.start);
    if let Some(mut call) = function_member_call(expr) {
        call.span = parenthesis.unwrap_or(call.span);
        wf_function_member_call(ctx, &call, env, current_fn, fuel, out);
        return;
    }
    let TypedExprKind::Apply { callee, args } = &expr.kind else {
        return;
    };
    // Dafny reports the call of a function value at the function.
    let sp = parenthesis.unwrap_or(callee.span);
    wf_application_parts(ctx, callee, args, env, current_fn, fuel, out);
    if let Ty::Arrow { kind, params, .. } = ctx.own_type(callee).unwrap_subset_base()
        && !matches!(kind, ArrowKind::Pure)
    {
        let lc = lower_expr(ctx, callee, env, None);
        let mut req_args = vec![ctx.arrow_heap(callee), lc];
        for (i, a) in args.iter().enumerate() {
            let la = lower_expr(ctx, a, env, None);
            let box_ty = params.get(i).unwrap_or(&a.ty);
            req_args.push(ctx.box_expr(la, box_ty));
        }
        let req_fn = ensure_requires_decl(ctx, args.len());
        out.push(WfItem::Assert(
            sp,
            "function precondition could not be proved".to_owned(),
            BoogieExpr::app(req_fn, req_args.clone()),
        ));
        if matches!(kind, ArrowKind::Total) {
            check_function_value_reads(ctx, sp, callee, req_args, current_fn, out);
        }
    }
}

/// A function value of type `~>` reads only what the current `reads` clause permits. `req_args`
/// are the call heap, function and arguments. Both metadata selectors read the same as `f(x)`.
fn check_function_value_reads(
    ctx: &mut LowerCtx<'_>,
    sp: Span,
    callee: &TypedExpr,
    req_args: Vec<BoogieExpr>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    out: &mut Vec<WfItem>,
) {
    let caller_covers_callee_reads = current_fn.is_some_and(|(cur_id, _, _)| {
        ctx.functions_by_id.get(&cur_id).is_some_and(|f| {
            f.reads_star
                || f.reads.iter().any(|r| {
                    matches!(
                        &r.kind,
                        TypedExprKind::FieldRead { receiver, field, .. }
                            if field == "reads"
                                && matches!(
                                    receiver.ty.unwrap_subset_base(),
                                    Ty::Arrow { .. }
                                )
                                && (receiver.as_ref() == callee
                                    || matches!(
                                        (&receiver.kind, &callee.kind),
                                        (
                                            TypedExprKind::Local(a, _),
                                            TypedExprKind::Local(b, _)
                                        ) if a == b
                                    ))
                    )
                })
        })
    });
    if (current_fn.is_some() || ctx.cur_reads_frames.is_some())
        && !ctx.skips_reads_checks
        && !caller_covers_callee_reads
    {
        let reads_fn = ensure_reads_decl(ctx, req_args.len() - 2);
        let reads_set = BoogieExpr::app(reads_fn, req_args);
        let o = BoogieExpr::var("$o");
        let mem = BoogieExpr::Select(
            Box::new(reads_set),
            Box::new(BoogieExpr::app("Box_Ref", vec![o.clone()])),
        );
        let in_frames = (ctx.cur_reads_frames.clone())
            .map_or(BoogieExpr::BoolLit(false), |frame| {
                frame.includes(ctx, &o, FrameTarget::WholeObject)
            });
        let mem_trig = mem.clone();
        let antecedent = if ctx.heap_in_scope {
            BoogieExpr::and(
                BoogieExpr::and(mem, BoogieExpr::neq(o.clone(), BoogieExpr::var("null"))),
                is_allocated_ref(&ctx.cur_heap, o),
            )
        } else {
            BoogieExpr::and(mem, BoogieExpr::neq(o, BoogieExpr::var("null")))
        };
        out.push(WfItem::Reads(
            sp,
            "insufficient reads clause to invoke function".to_owned(),
            BoogieExpr::forall(
                vec![("$o".to_owned(), BoogieSort::Ref)],
                vec![vec![mem_trig]],
                None,
                BoogieExpr::implies(antecedent, in_frames),
            ),
        ));
    }
}

#[allow(clippy::too_many_arguments)]
fn wf_map_comp_injectivity<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    sp: Span,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: &TypedExpr,
    mv: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    q_env: &HashMap<LocalId, BoogieExpr, S>,
    qvars: Vec<(String, BoogieSort)>,
    tg: Option<BoogieExpr>,
    range_guard: Option<BoogieExpr>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let mut q_env2 = env.clone();
    let (qvars2, tg2) = wf_bind_vars(ctx, binders, "wcq2", &mut q_env2);
    let cond1 = [tg, range_guard]
        .into_iter()
        .flatten()
        .reduce(BoogieExpr::and);
    let range2 = range.map(|r| lower_expr(ctx, r, &q_env2, None));
    let cond2 = [tg2, range2].into_iter().flatten().reduce(BoogieExpr::and);
    let k1 = lower_expr(ctx, term, q_env, fuel.cloned());
    let k2 = lower_expr(ctx, term, &q_env2, fuel.cloned());
    let v1 = lower_expr(ctx, mv, q_env, fuel.cloned());
    let v2 = lower_expr(ctx, mv, &q_env2, fuel.cloned());
    let mut lhs = ctx.eq_expr(k1, k2, &term.ty);
    // The types of the arguments in both keys are asserted before, so a wrong one gives no second
    // error here.
    for key_env in [q_env, &q_env2] {
        let mut obs = Vec::new();
        wf_expr_inner(ctx, term, key_env, None, fuel, &mut obs);
        for item in obs {
            if let WfItem::AssertType(_, _, g) = item {
                lhs = BoogieExpr::and(g, lhs);
            }
        }
    }
    for c in [cond1, cond2].into_iter().flatten() {
        lhs = BoogieExpr::and(c, lhs);
    }
    let mut all_q = qvars;
    all_q.extend(qvars2);
    out.push(WfItem::Assert(
        sp,
        "key expressions could not be proved to refer to different values".to_owned(),
        BoogieExpr::forall(
            all_q,
            Vec::new(),
            None,
            BoogieExpr::implies(lhs, ctx.eq_expr(v1, v2, &mv.ty)),
        ),
    ));
}

#[allow(clippy::too_many_arguments)]
fn wf_set_comprehension<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    sp: Span,
    kind: CompKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: Option<&TypedExpr>,
    map_val: Option<&TypedExpr>,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let mut q_env = env.clone();
    let (qvars, tg) = wf_bind_vars(ctx, binders, "wcq", &mut q_env);
    let mut inner_obs = Vec::new();
    if let Some(r) = range {
        wf_expr_inner(ctx, r, &q_env, current_fn, fuel, &mut inner_obs);
    }
    let range_guard = range.map(|r| lower_expr(ctx, r, &q_env, None));
    for e in [term, map_val].into_iter().flatten() {
        let start = inner_obs.len();
        wf_expr_guarded(
            ctx,
            e,
            &q_env,
            current_fn,
            fuel,
            range_guard.as_ref(),
            &mut inner_obs,
        );
        mark_branch(&mut inner_obs, start);
    }
    mark_branch(&mut inner_obs, 0);
    close_wf_items(inner_obs, &qvars, tg.as_ref(), out);
    if matches!(kind, CompKind::Map | CompKind::Imap)
        && let Some(t) = term
        && let Some(mv) = map_val
    {
        wf_map_comp_injectivity(
            ctx,
            sp,
            binders,
            range,
            t,
            mv,
            env,
            &q_env,
            qvars,
            tg,
            range_guard,
            fuel,
            out,
        );
    }
}

fn wf_expr_inner<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let expr = if matches!(expr.kind, TypedExprKind::Binary { .. }) {
        ctx.prog.before_split(expr).unwrap_or(expr)
    } else {
        expr
    };
    let in_precondition = ctx.in_precondition;
    let is_assumed_in_parts = match &expr.kind {
        TypedExprKind::Quantifier { .. } | TypedExprKind::If { .. } => true,
        TypedExprKind::Binary { op, left, right } => {
            connective_operands(*op, left, right).is_some()
        }
        _ => false,
    };
    ctx.in_precondition &= is_assumed_in_parts;
    let prev_co = ctx.in_codatatype_ctor;
    if !matches!(
        &expr.kind,
        TypedExprKind::DatatypeCtor { .. }
            | TypedExprKind::FunctionCall { .. }
            | TypedExprKind::If { .. }
            | TypedExprKind::Let { .. }
            | TypedExprKind::StmtExpr { .. }
    ) {
        ctx.in_codatatype_ctor = false;
    }
    let subset = ctx.operation_subset(expr);
    if let Some(ty) = subset
        && let TypedExprKind::Unary {
            op: UnOp::Neg,
            expr: operand,
        } = &expr.kind
        && !ctx.prog.program.signed_integers.contains(&operand.span)
        && !ctx.prog.program.signed_decimals.contains(&expr.span)
    {
        // Non-literal negation is the subtraction 0 - operand. The zero
        // has the same inferred type as the result.
        let zero = if matches!(ty.unwrap_subset_base(), Ty::Real) {
            BoogieExpr::RealLit("0.0".to_owned())
        } else {
            BoogieExpr::int(0)
        };
        wf_subset_operation(ctx, expr, ty, &ctx.lit_wrap(zero, ty), out);
    }
    wf_expr_inner_body(ctx, expr, env, current_fn, fuel, out);
    if let Some(ty) = subset {
        let value = lower_expr(ctx, expr, env, fuel.cloned());
        wf_subset_operation(ctx, expr, ty, &value, out);
    }
    ctx.in_codatatype_ctor = prev_co;
    ctx.in_precondition = in_precondition;
}

fn wf_subset_operation(
    ctx: &LowerCtx<'_>,
    expr: &TypedExpr,
    ty: &Ty,
    value: &BoogieExpr,
    out: &mut Vec<WfItem>,
) {
    if let Some(constraint) = ctx.type_constraint(value, ty) {
        let span = if matches!(expr.kind, TypedExprKind::Unary { op: UnOp::Neg, .. }) {
            Span::new(expr.span.file, expr.span.start, expr.span.start + 1)
        } else {
            expr.span
        };
        out.push(WfItem::AssertType(
            span,
            format!("result of operation could not be proved to satisfy subset type constraint for '{ty}'"),
            constraint,
        ));
    }
}

/// Checks an argument of the call at `call`. A text outside the call is the default value of the
/// parameter. If a refining module inherits it, Dafny does not check again that it terminates.
fn wf_argument<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    call: Span,
    arg: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let start = out.len();
    wf_expr_inner(ctx, arg, env, current_fn, fuel, out);
    let is_default =
        arg.span.file != call.file || arg.span.start < call.start || call.end < arg.span.end;
    if is_default && arg.span.is_copy() {
        for item in out.iter_mut().skip(start) {
            item.unforce_mut();
        }
    }
}

#[allow(clippy::too_many_lines)]
fn wf_expr_inner_body<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let sp = expr.span;
    match &expr.kind {
        TypedExprKind::Binary { .. } => {
            wf_binary_expr(ctx, expr, env, current_fn, fuel, out);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            wf_expr_inner(ctx, first, env, current_fn, fuel, out);
            let mut prev = first.as_ref();
            for (op, r) in ops {
                wf_expr_inner(ctx, r, env, current_fn, fuel, out);
                if let Some(prefix) = fp_prefix(&prev.ty) {
                    let ll = lower_expr(ctx, prev, env, None);
                    let lr = lower_expr(ctx, r, env, None);
                    wf_fp_binary(sp, *op, prefix, &ll, &lr, ctx.in_ghost_wf, out);
                } else if matches!(op, BinOp::Eq | BinOp::Neq) {
                    wf_check_no_fp_eq(ctx, sp, &prev.ty, &r.ty, out);
                }
                prev = r;
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let was_co = ctx.in_codatatype_ctor;
            ctx.in_codatatype_ctor = false;
            let start = out.len();
            wf_expr_inner(ctx, cond, env, current_fn, fuel, out);
            ctx.in_codatatype_ctor = was_co;
            let c_expr = lower_expr(ctx, cond, env, None);
            if ctx.in_precondition {
                assume_in_reads_checks(out.get_mut(start..).unwrap_or_default(), &c_expr);
            }
            let branch_start = out.len();
            wf_expr_guarded(ctx, then_branch, env, current_fn, fuel, Some(&c_expr), out);
            let other = out.len();
            let not_c = BoogieExpr::not(c_expr);
            wf_expr_guarded(ctx, else_branch, env, current_fn, fuel, Some(&not_c), out);
            mark_branches(out, branch_start, other);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            wf_expr_inner(ctx, k, env, current_fn, fuel, out);
            wf_expr_inner(ctx, left, env, current_fn, fuel, out);
            wf_expr_inner(ctx, right, env, current_fn, fuel, out);
            if !matches!(k.ty.unwrap_subset_base(), Ty::Nat | Ty::Ordinal) {
                let lk = lower_expr(ctx, k, env, None);
                out.push(WfItem::Assert(
                    k.span,
                    "prefix-equality depth must be non-negative".to_owned(),
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), lk),
                ));
            }
        }
        TypedExprKind::Quantifier { .. } => {
            wf_quantifier_expr(ctx, expr, env, current_fn, fuel, out);
        }
        TypedExprKind::Let { .. } => wf_let_expr(ctx, expr, env, current_fn, fuel, out),
        TypedExprKind::Index { .. } => wf_index_expr(ctx, expr, env, current_fn, fuel, out),
        TypedExprKind::Slice { .. } => wf_slice_expr(ctx, expr, env, current_fn, fuel, out),
        TypedExprKind::DatatypeDestructor { .. } => {
            wf_destructor_expr(ctx, expr, env, current_fn, fuel, out);
        }
        TypedExprKind::Cast { .. } => wf_cast_expr(ctx, expr, env, current_fn, fuel, out),
        TypedExprKind::FunctionCall { .. } => {
            wf_function_call_expr(ctx, expr, env, current_fn, fuel, out);
        }
        TypedExprKind::Apply { .. } => wf_apply_expr(ctx, expr, env, current_fn, fuel, out),
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            ..
        } => wf_set_comprehension(
            ctx,
            sp,
            *kind,
            binders,
            range.as_deref(),
            term.as_deref(),
            map_val.as_deref(),
            env,
            current_fn,
            fuel,
            out,
        ),
        TypedExprKind::Match { scrutinee, cases } => {
            wf_expr_inner(ctx, scrutinee, env, current_fn, fuel, out);
            // The variables of the patterns take their types from the scrutinee.
            if ctx.mentions_reference(&scrutinee.ty, 0) && !ctx.has_checked_type(scrutinee) {
                wf_element_type(ctx, scrutinee, &scrutinee.ty, env, out);
            }
            let mut starts = Vec::with_capacity(cases.len());
            for c in cases {
                starts.push(out.len());
                let mut c_env = env.clone();
                wf_bind_pat_locals(ctx, &c.pattern, &mut c_env, out);
                wf_expr_inner(ctx, &c.body, &c_env, current_fn, fuel, out);
            }
            mark_cases(out, &starts);
        }
        _ => wf_expr_inner_heap(ctx, expr, env, current_fn, fuel, out),
    }
}

fn wf_expr_inner_heap<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    match &expr.kind {
        TypedExprKind::Old { at_label, expr: e } => {
            let target_heap = labeled_heap(ctx, at_label.as_deref());
            let prev = std::mem::replace(&mut ctx.cur_heap, target_heap);
            let prev_reads = ctx.cur_reads_frames.take();
            let prev_old = std::mem::replace(&mut ctx.in_old_wf, true);
            wf_expr_inner(ctx, e, env, current_fn, fuel, out);
            ctx.in_old_wf = prev_old;
            ctx.cur_reads_frames = prev_reads;
            ctx.cur_heap = prev;
        }
        TypedExprKind::FieldRead {
            receiver,
            owner,
            field,
        } => {
            wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
            if arrow_member_arity(&receiver.ty, field).is_some() {
                return;
            }
            if matches!(receiver.ty.unwrap_newtype_and_subset_base(), Ty::Ordinal) {
                return;
            }
            let lr = lower_expr(ctx, receiver, env, None);
            let lr = ctx.coerce_to_ref(lr, &receiver.ty);
            if matches!(receiver.kind, TypedExprKind::This) {
                let is_object = BoogieExpr::neq(lr.clone(), BoogieExpr::var("null"));
                out.push(WfItem::Assume(is_object));
            } else {
                wf_non_null_assert(expr.span, lr.clone(), out);
            }
            if ctx.in_old_wf {
                wf_ref_allocated_assert(
                    ctx,
                    expr.span,
                    "receiver could not be proved to be allocated in the state in which its fields are accessed",
                    &lr,
                    out,
                );
            }
            if let Some(frame) = ctx.cur_reads_frames.clone() {
                let name = ctx.resolve_field_boogie_name(*owner, &receiver.ty, field);
                out.push(WfItem::Reads(
                    expr.span,
                    frame.access_error(expr),
                    frame.includes(ctx, &lr, FrameTarget::Field(&name)),
                ));
            }
            let declared_in = owner.or_else(|| match receiver.ty.unwrap_subset_base() {
                Ty::Class { id, .. } | Ty::Trait { id, .. } => Some(*id),
                _ => None,
            });
            // Dafny has only the axiom of the field. The solver finds a refinement sooner here.
            if (!ctx.ty_has_refinement_constraint(&expr.ty) || !ctx.mentions_subset(&expr.ty, 0))
                && declared_in.is_some_and(|id| ctx.field_axiom_gives_type(id, field))
            {
                return;
            }
            let val = lower_expr(ctx, expr, env, fuel.cloned());
            if let Some(tc) = ctx.is_constraint(&val, &expr.ty) {
                out.push(WfItem::Assume(BoogieExpr::implies(
                    BoogieExpr::neq(lr, BoogieExpr::var("null")),
                    tc,
                )));
            }
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            let was_co = ctx.in_codatatype_ctor;
            ctx.in_codatatype_ctor = false;
            let mut stmt_env = env.clone();
            let stmts = std::slice::from_ref(stmt.as_ref());
            wf_stmts_in_expr(ctx, stmts, &mut stmt_env, current_fn, fuel, out);
            ctx.in_codatatype_ctor = was_co;
            wf_expr_inner(ctx, inner, &stmt_env, current_fn, fuel, out);
        }
        TypedExprKind::ArrayLength { receiver, .. } => {
            wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
            let lr = lower_expr(ctx, receiver, env, None);
            wf_non_null_assert(expr.span, lr, out);
        }
        TypedExprKind::Unchanged { exprs, .. } | TypedExprKind::NewObject { args: exprs, .. } => {
            for e in exprs {
                wf_expr_inner(ctx, e, env, current_fn, fuel, out);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                wf_expr_inner(ctx, d, env, current_fn, fuel, out);
                let ld = lower_expr(ctx, d, env, None);
                out.push(WfItem::Assert(
                    d.span,
                    "array size could not be proved to be non-negative".to_owned(),
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), ld),
                ));
            }
            if let Some(i) = init {
                wf_expr_inner(ctx, i, env, current_fn, fuel, out);
            }
        }
        _ => wf_expr_inner_rest(ctx, expr, env, current_fn, fuel, out),
    }
}

fn wf_expr_inner_collections<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    match &expr.kind {
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            type_args,
            args: xs,
        } => {
            let is_co_ctor = ctx
                .datatypes_by_id
                .get(datatype)
                .is_some_and(|d| d.is_codatatype);
            let prev = ctx.in_codatatype_ctor;
            ctx.in_codatatype_ctor = prev || is_co_ctor;
            let ctor = (ctx.datatypes_by_id.get(datatype))
                .and_then(|&dt| Some((dt, dt.ctors.get(*ctor_idx)?)));
            let fields = ctor.map_or(&[][..], |(_, ctor)| &ctor.params);
            for (i, x) in xs.iter().enumerate() {
                if !(fields.get(i)).is_some_and(|f| f.is_default_argument(x)) {
                    wf_argument(ctx, expr.span, x, env, current_fn, fuel, out);
                }
            }
            ctx.in_codatatype_ctor = prev;
            if let Some((dt, _)) = ctor {
                let mapping = type_param_mapping(&dt.type_params, type_args);
                for (field, x) in fields.iter().zip(xs) {
                    if field.is_default_argument(x) {
                        continue;
                    }
                    let lx = lower_expr(ctx, x, env, None);
                    wf_argument_type(ctx, x, &lx, &field.ty, &mapping, out);
                }
            }
        }
        TypedExprKind::Tuple(xs) => {
            let tys = match expr.ty.unwrap_subset_base() {
                Ty::Tuple(tys) => tys.as_slice(),
                _ => &[],
            };
            for (i, x) in xs.iter().enumerate() {
                wf_expr_inner(ctx, x, env, current_fn, fuel, out);
                if let Some(ty) = tys.get(i) {
                    wf_element_type(ctx, x, ty, env, out);
                }
            }
        }
        TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs) => {
            for x in xs {
                wf_expr_inner(ctx, x, env, current_fn, fuel, out);
            }
            for (x, ty) in display_elements(ctx, expr) {
                wf_element_type(ctx, x, ty, env, out);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                wf_expr_inner(ctx, k, env, current_fn, fuel, out);
                wf_expr_inner(ctx, v, env, current_fn, fuel, out);
            }
            for (x, ty) in display_elements(ctx, expr) {
                wf_element_type(ctx, x, ty, env, out);
            }
        }
        TypedExprKind::IndexUpdate { .. } => {
            wf_index_update_expr(ctx, expr, env, current_fn, fuel, out);
        }
        TypedExprKind::SeqComprehension { .. } => {
            wf_seq_comp_expr(ctx, expr, env, current_fn, fuel, out);
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            reads_star,
            body,
        } => wf_lambda(
            ctx,
            params,
            requires,
            reads,
            *reads_star,
            body,
            env,
            current_fn,
            fuel,
            out,
        ),
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn wf_expr_inner_rest<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let sp = expr.span;
    match &expr.kind {
        TypedExprKind::Local(id, name) => {
            match env.get(&id.tracker()) {
                Some(BoogieExpr::BoolLit(true)) => ctx.has_call = true,
                Some(tracker) => {
                    let message = format!(
                        "variable '{name}', which is subject to definite-assignment rules, could not be proved to be initialized here"
                    );
                    out.push(WfItem::Assigned(sp, message, tracker.clone()));
                }
                None => {}
            }
        }
        TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            wf_application_parts(ctx, callee, args, env, current_fn, fuel, out);
            if let Ty::Arrow {
                kind: ArrowKind::Total,
                params,
                ..
            } = ctx.own_type(callee).unwrap_subset_base()
            {
                let mut call_args = vec![ctx.arrow_heap(callee), lower_expr(ctx, callee, env, None)];
                for (a, ty) in args.iter().zip(params) {
                    let arg = lower_expr(ctx, a, env, None);
                    call_args.push(ctx.box_expr(arg, ty));
                }
                // `f.reads(x)` has the precondition of `f(x)`.
                if matches!(expr.kind, TypedExprKind::ArrowReads { .. }) {
                    let requires = ensure_requires_decl(ctx, args.len());
                    out.push(WfItem::Assert(
                        sp,
                        "function precondition could not be proved".to_owned(),
                        BoogieExpr::app(requires, call_args.clone()),
                    ));
                    // Reads is a typed selector on a valid handle. Its result
                    // is a set of boxed references (possibly null), even when
                    // the use site demands a more restrictive element type.
                    let reads = BoogieExpr::app(ensure_reads_decl(ctx, args.len()), call_args.clone());
                    let declared = Ty::Set(Box::new(Ty::Object { nullable: true }));
                    out.extend(ctx.type_constraint(&reads, &declared).map(WfItem::TypeFact));
                }
                check_function_value_reads(ctx, sp, callee, call_args, current_fn, out);
            } else if ctx.cur_reads_frames.is_some() {
                // Dafny has a check here too, which always holds.
                ctx.has_call = true;
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => {
            wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
            for (_, v) in updates {
                wf_expr_inner(ctx, v, env, current_fn, fuel, out);
            }
            wf_datatype_update_values(ctx, *datatype, &expr.ty, updates, env, out);
            if let Some(&dt) = ctx.datatypes_by_id.get(datatype)
                && dt.ctors.len() > 1
            {
                let lr = lower_expr(ctx, receiver, env, None);
                let constructors: Vec<_> = dt
                    .ctors
                    .iter()
                    .rev()
                    .filter(|c| {
                        updates
                            .iter()
                            .all(|(fname, _)| c.params.iter().any(|p| p.name == *fname))
                    })
                    .collect();
                let cond = constructors
                    .iter()
                    .map(|c| {
                        BoogieExpr::app(
                            format!("is#{}.{}", dt.boogie_name, c.name),
                            vec![lr.clone()],
                        )
                    })
                    .reduce(BoogieExpr::or)
                    .unwrap_or(BoogieExpr::BoolLit(false));
                let names: Vec<_> = constructors.iter().map(|c| c.name.as_str()).collect();
                let choices = constructor_choices(&names);
                out.push(WfItem::Assert(
                    sp,
                    format!("source of datatype update must be constructed by {choices}"),
                    cond,
                ));
            }
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver, datatype, ..
        } => {
            wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
            if !ctx.in_ghost_wf
                && let Some(dt) = ctx.datatypes_by_id.get(datatype)
                && dt.ctors.iter().any(|c| c.is_ghost)
            {
                let bname = dt.boogie_name.clone();
                let ghost_names: Vec<String> = dt
                    .ctors
                    .iter()
                    .filter(|c| c.is_ghost)
                    .map(|c| c.name.clone())
                    .collect();
                let lr = lower_expr(ctx, receiver, env, None);
                for cn in ghost_names {
                    out.push(WfItem::Assert(
                        sp,
                        "cannot apply discriminator to a ghost datatype variant in compiled code"
                            .to_owned(),
                        BoogieExpr::not(BoogieExpr::app(
                            format!("is#{bname}.{cn}"),
                            vec![lr.clone()],
                        )),
                    ));
                }
            }
        }
        TypedExprKind::MemLoc {
            receiver: Some(rec),
            indices,
            ..
        } => {
            wf_expr_inner(ctx, rec, env, current_fn, fuel, out);
            for i in indices {
                wf_expr_inner(ctx, i, env, current_fn, fuel, out);
            }
            if ctx.is_ref_ty(&rec.ty) {
                let lr = lower_expr(ctx, rec, env, None);
                let lr = ctx.coerce_to_ref(lr, &rec.ty);
                out.push(WfItem::Assert(
                    sp,
                    "frame expression could not be proved to be non-null".to_owned(),
                    BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
                ));
                for (dim, i) in indices.iter().enumerate() {
                    let li = lower_expr(ctx, i, env, None);
                    let length = array_dim_length_fn(indices.len(), dim);
                    out.push(WfItem::Assert(
                        i.span,
                        format!("index {dim} out of range"),
                        index_in_range(li, BoogieExpr::app(length, vec![lr.clone()])),
                    ));
                }
            }
        }
        TypedExprKind::Unary { op, expr: e } => {
            wf_expr_inner(ctx, e, env, current_fn, fuel, out);
            if matches!(op, UnOp::Neg)
                && let Some(prefix) = fp_prefix(&e.ty)
                && !(matches!(e.kind, TypedExprKind::RealLit(_)) && ctx.prog.program.signed_decimals.contains(&expr.span))
            {
                let le = lower_expr(ctx, e, env, None);
                out.push(WfItem::Assert(
                    e.span,
                    format!("{prefix} negation requires that operands are not NaN"),
                    BoogieExpr::not(BoogieExpr::app(format!("{prefix}_is_nan"), vec![le])),
                ));
            }
            if matches!(op, UnOp::Neg) && matches!(expr.ty.unwrap_subset_base(), Ty::Newtype { .. })
            {
                let le = lower_expr(ctx, expr, env, fuel.cloned());
                if let Some(tc) = ctx.type_constraint(&le, &expr.ty) {
                    out.push(WfItem::Assert(
                        sp,
                        format!(
                            "result of operation could not be proved to satisfy newtype constraint for '{}'",
                            expr.ty
                        ),
                        tc,
                    ));
                }
            }
        }
        TypedExprKind::FpBuiltin(kind, op, args) => {
            use bayleaf_resolve::{FpKind, FpOp};
            for a in args {
                wf_expr_inner(ctx, a, env, current_fn, fuel, out);
            }
            let prefix = match kind {
                FpKind::Fp32 => "fp32",
                FpKind::Fp64 => "fp64",
            };
            let is_nan =
                |e: &BoogieExpr| BoogieExpr::app(format!("{prefix}_is_nan"), vec![e.clone()]);
            match op {
                FpOp::Floor | FpOp::Ceiling | FpOp::Round | FpOp::Truncate | FpOp::Abs => {
                    if let Some(a0) = args.first() {
                        let l0 = lower_expr(ctx, a0, env, None);
                        out.push(WfItem::Assert(
                            sp,
                            format!("{prefix} {op:?} requires that operands are not NaN"),
                            BoogieExpr::not(is_nan(&l0)),
                        ));
                    }
                }
                FpOp::Sqrt => {
                    if let Some(a0) = args.first() {
                        let l0 = lower_expr(ctx, a0, env, None);
                        out.push(WfItem::Assert(
                            sp,
                            format!("{prefix}.Sqrt requires a non-negative argument (negative values produce NaN)"),
                            BoogieExpr::not(is_nan(&l0)),
                        ));
                        out.push(WfItem::Assert(
                            sp,
                            format!("{prefix}.Sqrt requires a non-negative argument (negative values produce NaN)"),
                            BoogieExpr::not(BoogieExpr::app(
                                format!("{prefix}_is_negative"),
                                vec![l0],
                            )),
                        ));
                    }
                }
                FpOp::ToInt => {
                    if let Some(a0) = args.first() {
                        let l0 = lower_expr(ctx, a0, env, None);
                        out.push(WfItem::Assert(
                            sp,
                            format!("{prefix}.ToInt requires a finite argument"),
                            BoogieExpr::app(format!("{prefix}_is_finite"), vec![l0]),
                        ));
                    }
                }
                FpOp::Min | FpOp::Max => {
                    for a in args {
                        let la = lower_expr(ctx, a, env, None);
                        out.push(WfItem::Assert(
                            sp,
                            format!("{prefix} {op:?} requires that operands are not NaN"),
                            BoogieExpr::not(is_nan(&la)),
                        ));
                    }
                }
                _ => {}
            }
        }
        TypedExprKind::Cardinality(e)
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e) => wf_expr_inner(ctx, e, env, current_fn, fuel, out),
        TypedExprKind::DatatypeCtor { .. }
        | TypedExprKind::Tuple(_)
        | TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::MapDisplay { .. }
        | TypedExprKind::IndexUpdate { .. }
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::Lambda { .. } => {
            wf_expr_inner_collections(ctx, expr, env, current_fn, fuel, out);
        }
        TypedExprKind::ConstRef(id, _, receiver, _) => {
            if let Some(r) = receiver {
                wf_expr_inner(ctx, r, env, current_fn, fuel, out);
            }
            wf_const_ref(ctx, *id, receiver.as_deref(), expr, env, fuel, out);
            ctx.has_call |= ctx.has_literal_check(expr);
        }
        TypedExprKind::Unreachable => {
            out.push(WfItem::Assert(
                sp,
                "missing case in match expression".to_owned(),
                BoogieExpr::BoolLit(false),
            ));
        }
        TypedExprKind::IntLit(_) | TypedExprKind::RealLit(_) => {
            ctx.has_call |= ctx.has_literal_check(expr);
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(_, _)
        | TypedExprKind::CharLit(_, _)
        | TypedExprKind::StringLit(_, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        // `assigned(x)` says whether `x` has a value, so it does not use this value.
        | TypedExprKind::Assigned(_)
        | TypedExprKind::MemLoc { receiver: None, .. }
        | TypedExprKind::Error
        | TypedExprKind::Binary { .. }
        | TypedExprKind::PrefixEq { .. }
        | TypedExprKind::ChainedRel { .. }
        | TypedExprKind::If { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::Index { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::DatatypeDestructor { .. }
        | TypedExprKind::Cast { .. }
        | TypedExprKind::FunctionCall { .. }
        | TypedExprKind::Apply { .. }
        | TypedExprKind::SetComprehension { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Old { .. }
        | TypedExprKind::FieldRead { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::ArrayLength { .. }
        | TypedExprKind::Unchanged { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. } => {}
    }
}

fn wf_const_ref<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    id: DefId,
    receiver: Option<&TypedExpr>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let Some(c) = ctx.consts_by_id.get(&id).copied() else {
        return;
    };
    let mut typed_receiver = None;
    if let Some(r) = receiver {
        if ctx.is_ref_ty(&r.ty) && !matches!(r.kind, TypedExprKind::This) {
            let obj = lower_expr(ctx, r, env, fuel.cloned());
            wf_non_null_assert(expr.span, obj.clone(), out);
            if ctx.in_old_wf {
                wf_ref_allocated_assert(
                    ctx,
                    r.span,
                    "target object could not be proved to be allocated in the old state",
                    &obj,
                    out,
                );
            }
            typed_receiver = Some(BoogieExpr::neq(obj, BoogieExpr::var("null")));
        }
    } else if !ty_contains_type_param(&c.ty) {
        return;
    }
    let val = lower_expr(ctx, expr, env, fuel.cloned());
    if let Some(tc) = ctx.is_constraint(&val, &expr.ty) {
        out.push(WfItem::Assume(match typed_receiver {
            Some(guard) => BoogieExpr::implies(guard, tc),
            None => tc,
        }));
    }
}

fn wf_index_update_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let TypedExprKind::IndexUpdate {
        receiver,
        index,
        value,
    } = &expr.kind
    else {
        return;
    };
    wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
    wf_expr_inner(ctx, index, env, current_fn, fuel, out);
    wf_expr_inner(ctx, value, env, current_fn, fuel, out);
    if matches!(receiver.ty.unwrap_subset_base(), Ty::Seq(_)) {
        let lr = lower_expr(ctx, receiver, env, None);
        let li = lower_expr(ctx, index, env, None);
        out.push(WfItem::Assert(
            index.span,
            "index out of range".to_owned(),
            index_in_range(li, BoogieExpr::app("Seq#Length", vec![lr])),
        ));
    }
    match expr.ty.unwrap_newtype_and_subset_base() {
        Ty::Seq(elem) => wf_element_type(ctx, value, elem, env, out),
        Ty::MultiSet(elem) => {
            let count = lower_expr(ctx, value, env, None);
            out.push(WfItem::Assert(
                value.span,
                "new number of occurrences could not be proved to be non-negative".to_owned(),
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), count),
            ));
            wf_element_type(ctx, index, elem, env, out);
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            wf_element_type(ctx, index, k, env, out);
            wf_element_type(ctx, value, v, env, out);
        }
        _ => {}
    }
}

fn wf_seq_comp_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let TypedExprKind::SeqComprehension { len, init } = &expr.kind else {
        unreachable!()
    };
    wf_expr_inner(ctx, len, env, current_fn, fuel, out);
    let l_len = lower_expr(ctx, len, env, fuel.cloned());
    out.push(WfItem::Assert(
        len.span,
        "sequence size could not be proved to be non-negative".to_owned(),
        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), l_len.clone()),
    ));
    wf_expr_inner(ctx, init, env, current_fn, fuel, out);
    let handle = lower_expr(ctx, init, env, fuel.cloned());
    wf_element_init(ctx, expr, &[l_len], init, handle, None, out);
}

fn wf_element_init_reads(
    ctx: &mut LowerCtx<'_>,
    at: Span,
    vars: &[(String, BoogieSort)],
    args: &[BoogieExpr],
    bounds: &BoogieExpr,
    for_array: bool,
) -> Option<WfItem> {
    let frames = ctx.cur_reads_frames.clone()?;
    if ctx.skips_reads_checks || ctx.cur_reads_star_star {
        return None;
    }
    let reads = BoogieExpr::app(ensure_reads_decl(ctx, vars.len()), args.to_vec());
    let o = BoogieExpr::var("$init_o");
    let member = BoogieExpr::Select(
        Box::new(reads),
        Box::new(BoogieExpr::app("Box_Ref", vec![o.clone()])),
    );
    let allowed = frames.includes(ctx, &o, FrameTarget::SomeField);
    let mut guard = BoogieExpr::and(
        member.clone(),
        BoogieExpr::neq(o.clone(), BoogieExpr::var("null")),
    );
    if ctx.heap_in_scope {
        guard = BoogieExpr::and(guard, is_allocated_ref(&ctx.cur_heap, o));
    }
    let mut read_vars = vars.to_vec();
    read_vars.push(("$init_o".to_owned(), BoogieSort::Ref));
    let message = if for_array {
        "insufficient reads clause to invoke the initialization function"
    } else {
        "insufficient reads clause to invoke the function passed as an argument to the sequence constructor"
    };
    Some(WfItem::Reads(
        at,
        message.to_owned(),
        BoogieExpr::forall(
            read_vars,
            vec![vec![member]],
            None,
            BoogieExpr::implies(BoogieExpr::and(bounds.clone(), guard), allowed),
        ),
    ))
}

/// The domain, read frame and result type of the initializer must hold for
/// every index tuple. Even a total function can have a subset argument type.
/// Array contents are defined in the heap before the allocation bit is set.
pub(super) fn wf_element_init(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    dims: &[BoogieExpr],
    init: &TypedExpr,
    handle: BoogieExpr,
    array: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let mut vars = Vec::with_capacity(dims.len());
    let mut indices = Vec::with_capacity(dims.len());
    let mut args = vec![ctx.arrow_heap(init), handle];
    let mut bounds = BoogieExpr::BoolLit(true);
    for (k, dim) in dims.iter().enumerate() {
        let name = format!("$init_i{k}");
        let i = BoogieExpr::var(&name);
        vars.push((name, BoogieSort::Int));
        bounds = BoogieExpr::and(bounds, index_in_range(i.clone(), dim.clone()));
        args.push(BoogieExpr::app("Box_Int", vec![i.clone()]));
        indices.push(i);
    }
    let all_indices = |check| {
        BoogieExpr::forall(
            vars.clone(),
            Vec::new(),
            None,
            BoogieExpr::implies(bounds.clone(), check),
        )
    };
    let collection = if array.is_some() { "array" } else { "sequence" };
    let pre = BoogieExpr::app(ensure_requires_decl(ctx, dims.len()), args.clone());
    out.push(WfItem::Isolated(vec![WfItem::Assert(
        expr.span,
        format!("all {collection} indices must be in the domain of the initialization function"),
        all_indices(pre),
    )]));
    let init_type = ctx.own_type(init);
    if matches!(
        init_type.unwrap_subset_base(),
        Ty::Arrow {
            kind: ArrowKind::Total,
            ..
        }
    ) && let Some(check) =
        wf_element_init_reads(ctx, expr.span, &vars, &args, &bounds, array.is_some())
    {
        out.push(check);
    }
    let apply = BoogieExpr::app(ensure_apply_decl(ctx, dims.len()), args);
    if let Ty::Arrow { ret, .. } = init_type.unwrap_subset_base()
        && let Ty::Array { elem, .. } | Ty::Seq(elem) = expr.ty.unwrap_subset_base()
    {
        let value = ctx.unbox_expr(apply.clone(), elem);
        // The resolver can infer a narrower return type from the context
        // of a lambda. Check the type of its body before that conversion.
        let (fits, source) = if let TypedExprKind::Lambda { body, .. } = &init.kind {
            (ctx.value_constraint(&value, body, elem), ctx.own_type(body))
        } else {
            (
                ctx.assert_type_constraint(&value, ret, elem, true),
                std::borrow::Cow::Borrowed(ret.as_ref()),
            )
        };
        if let Some(fits) = fits {
            out.push(WfItem::Isolated(vec![WfItem::AssertType(
                init.span,
                ctx.type_check_message(&source, elem),
                all_indices(fits),
            )]));
        }
    }
    if let Some(arr) = array {
        let cell = BoogieExpr::app(
            "read",
            vec![
                ctx.cur_heap.clone(),
                arr.clone(),
                array_index_field(&indices),
            ],
        );
        out.push(WfItem::Assume(BoogieExpr::forall(
            vars,
            vec![vec![cell.clone()]],
            None,
            BoogieExpr::implies(bounds, BoogieExpr::eq(cell, apply)),
        )));
    }
}

#[cfg(test)]
mod wf_item_tests {
    use super::WfItem;
    use crate::ir::ast::BoogieExpr;
    use bayleaf_core::Span;

    #[test]
    fn push_with_let_preserves_guarded_structure() {
        let item = WfItem::Guarded(
            BoogieExpr::var("cond"),
            vec![WfItem::Assert(
                Span::dummy(),
                "check".to_owned(),
                BoogieExpr::var("v"),
            )],
        );
        let binds = vec![("v".to_owned(), BoogieExpr::int(42))];
        let mut out = Vec::new();
        item.push_with_let(&binds, &mut out);
        assert_eq!(out.len(), 1);
        match &out[0] {
            WfItem::Guarded(cond, inner) => {
                assert!(matches!(cond, BoogieExpr::Let(..)));
                assert_eq!(inner.len(), 1);
                assert!(matches!(
                    &inner[0],
                    WfItem::Assert(_, _, BoogieExpr::Let(..))
                ));
            }
            other => panic!("expected Guarded item, got {other:?}"),
        }
    }
}
