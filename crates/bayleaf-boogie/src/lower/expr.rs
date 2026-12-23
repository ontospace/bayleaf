use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::BuildHasher;

use bayleaf_core::Span;
use bayleaf_resolve::{
    DefId, LocalId, MapMemberKind, Ty, TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind,
    TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use bayleaf_syntax::{ArrowKind, BinOp, CompKind, FunctionKind, QuantKind, UnOp};

use crate::ir::ast::{BBinOp, BUnOp, BoogieDecl, BoogieExpr, BoogieSort};
use crate::lower::LowerCtx;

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

fn build_char_ite_tree(idx_var: &BoogieExpr, codes: &[u32], lo: usize, hi: usize) -> BoogieExpr {
    if lo + 1 == hi {
        let ch = BoogieExpr::app("char#FromInt", vec![BoogieExpr::int(i64::from(codes[lo]))]);
        return BoogieExpr::app("Box_Char", vec![ch]);
    }
    let mid = lo + (hi - lo) / 2;
    let cond = BoogieExpr::bin(
        BBinOp::Lt,
        idx_var.clone(),
        BoogieExpr::int(i64::try_from(mid).unwrap_or(i64::MAX)),
    );
    let left = build_char_ite_tree(idx_var, codes, lo, mid);
    let right = build_char_ite_tree(idx_var, codes, mid, hi);
    BoogieExpr::Ite(Box::new(cond), Box::new(left), Box::new(right))
}

fn lower_string_lit(ctx: &mut LowerCtx<'_>, s: &str, raw_units: Option<&[u16]>) -> BoogieExpr {
    let codes = string_lit_codes(ctx.opts, s, raw_units);
    if codes.len() <= 1 {
        let mut acc = BoogieExpr::app("Seq#Empty", Vec::new());
        for code in codes {
            let ch_expr = BoogieExpr::app("char#FromInt", vec![BoogieExpr::int(i64::from(code))]);
            acc = BoogieExpr::app(
                "Seq#Build",
                vec![acc, BoogieExpr::app("Box_Char", vec![ch_expr])],
            );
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
    let cvar = BoogieExpr::var(&cname);
    ctx.decls.push(BoogieDecl::Const {
        name: cname.clone(),
        sort: BoogieSort::Seq,
        unique: false,
        uses: vec![cname.clone()],
    });
    let len_i64 = i64::try_from(codes.len()).unwrap_or(i64::MAX);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(
            BoogieExpr::app("Seq#Length", vec![cvar.clone()]),
            BoogieExpr::int(len_i64),
        ),
        uses: vec![cname.clone()],
    });
    let id_i64 = i64::try_from(id).unwrap_or(i64::MAX);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(
            BoogieExpr::app("$StrLit#Id", vec![cvar.clone()]),
            BoogieExpr::int(id_i64),
        ),
        uses: vec![cname.clone()],
    });
    let idx_var = BoogieExpr::var("$i");
    let seq_idx = BoogieExpr::app("Seq#Index", vec![cvar.clone(), idx_var.clone()]);
    let in_bounds = BoogieExpr::and(
        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), idx_var.clone()),
        BoogieExpr::bin(BBinOp::Lt, idx_var.clone(), BoogieExpr::int(len_i64)),
    );
    let tree = build_char_ite_tree(&idx_var, &codes, 0, codes.len());
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("$i".to_owned(), BoogieSort::Int)],
            vec![vec![seq_idx.clone()]],
            None,
            BoogieExpr::implies(in_bounds, BoogieExpr::eq(seq_idx, tree)),
        ),
        uses: vec![cname.clone()],
    });
    if codes.len() <= 64 {
        emit_str_lit_contains_axiom(ctx, &cname, &cvar, &codes);
    }
    ctx.string_lits.insert(codes, cname);
    BoogieExpr::app("LitSeq", vec![cvar])
}

fn emit_str_lit_contains_axiom(
    ctx: &mut LowerCtx<'_>,
    cname: &str,
    cvar: &BoogieExpr,
    codes: &[u32],
) {
    let mut seen_codes: Vec<u32> = Vec::with_capacity(codes.len());
    for &code in codes {
        if !seen_codes.contains(&code) {
            seen_codes.push(code);
        }
    }
    let xv = BoogieExpr::var("$x");
    let contains = BoogieExpr::app("Seq#Contains", vec![cvar.clone(), xv.clone()]);
    let disj = seen_codes
        .into_iter()
        .map(|code| {
            BoogieExpr::eq(
                xv.clone(),
                BoogieExpr::app(
                    "Box_Char",
                    vec![BoogieExpr::app(
                        "char#FromInt",
                        vec![BoogieExpr::int(i64::from(code))],
                    )],
                ),
            )
        })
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

fn string_lit_codes(
    opts: &bayleaf_core::DafnyOptions,
    s: &str,
    raw_units: Option<&[u16]>,
) -> Vec<u32> {
    let mut codes = Vec::new();
    if opts.unicode_char {
        for ch in s.chars() {
            codes.push(u32::from(ch));
        }
    } else if let Some(units) = raw_units {
        for &unit in units {
            codes.push(u32::from(unit));
        }
    } else {
        for unit in s.encode_utf16() {
            codes.push(u32::from(unit));
        }
    }
    codes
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
            let norm = normalize_real_lit(s);
            let expr = lower_real_lit(ctx, s);
            if !matches!(expr, BoogieExpr::RealLit(_)) {
                return None;
            }
            (SeqLitKey::Real(norm), expr)
        }
        TypedExprKind::CharLit(s, raw_unit) => {
            let code = if ctx.opts.unicode_char {
                s.chars().next().map_or(0_u32, u32::from)
            } else if let Some(u) = raw_unit {
                u32::from(*u)
            } else {
                s.encode_utf16().next().map_or(0_u32, u32::from)
            };
            (
                SeqLitKey::Char(code),
                BoogieExpr::app(
                    "LitChar",
                    vec![BoogieExpr::app(
                        "char#FromInt",
                        vec![BoogieExpr::int(i64::from(code))],
                    )],
                ),
            )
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
    let cvar = BoogieExpr::var(&cname);
    ctx.decls.push(BoogieDecl::Const {
        name: cname.clone(),
        sort: BoogieSort::Seq,
        unique: false,
        uses: vec![cname.clone()],
    });
    let len_i64 = i64::try_from(boxed.len()).unwrap_or(i64::MAX);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::eq(
            BoogieExpr::app("Seq#Length", vec![cvar.clone()]),
            BoogieExpr::int(len_i64),
        ),
        uses: vec![cname.clone()],
    });
    let idx_var = BoogieExpr::var("$i");
    let seq_idx = BoogieExpr::app("Seq#Index", vec![cvar.clone(), idx_var.clone()]);
    let in_bounds = BoogieExpr::and(
        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), idx_var.clone()),
        BoogieExpr::bin(BBinOp::Lt, idx_var.clone(), BoogieExpr::int(len_i64)),
    );
    let tree = build_boxed_ite_tree(&idx_var, &boxed, 0, boxed.len());
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("$i".to_owned(), BoogieSort::Int)],
            vec![vec![seq_idx.clone()]],
            None,
            BoogieExpr::implies(in_bounds, BoogieExpr::eq(seq_idx, tree)),
        ),
        uses: vec![cname.clone()],
    });
    let xv = BoogieExpr::var("$x");
    let contains = BoogieExpr::app("Seq#Contains", vec![cvar.clone(), xv.clone()]);
    let mut seen_keys = Vec::with_capacity(keys.len());
    let mut disj_terms = Vec::with_capacity(keys.len());
    for (k, b) in keys.iter().zip(&boxed) {
        if !seen_keys.contains(k) {
            seen_keys.push(k.clone());
            disj_terms.push(BoogieExpr::eq(xv.clone(), b.clone()));
        }
    }
    let disj = disj_terms
        .into_iter()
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
        uses: vec![cname.clone()],
    });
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

fn lower_cast_expr(ctx: &LowerCtx<'_>, li: BoogieExpr, from_ty: &Ty, to_ty: &Ty) -> BoogieExpr {
    match (
        from_ty.unwrap_newtype_and_subset_base(),
        to_ty.unwrap_newtype_and_subset_base(),
    ) {
        (Ty::Int | Ty::Nat | Ty::BitVec(0), Ty::Real) => BoogieExpr::app("Real#FromInt", vec![li]),
        (Ty::Real, Ty::Int | Ty::Nat) => BoogieExpr::app("Real#Floor", vec![li]),
        (Ty::Char, Ty::Int | Ty::Nat) => BoogieExpr::app("char#ToInt", vec![li]),
        (Ty::Char, Ty::Real) => BoogieExpr::app(
            "Real#FromInt",
            vec![BoogieExpr::app("char#ToInt", vec![li])],
        ),
        (Ty::Int | Ty::Nat | Ty::BitVec(0), Ty::Char) => BoogieExpr::app("char#FromInt", vec![li]),
        (Ty::BitVec(0), Ty::Int | Ty::Nat) => li,
        (Ty::BitVec(_), Ty::Int | Ty::Nat) => BoogieExpr::BvToInt(Box::new(li)),
        (Ty::BitVec(_), Ty::Real) => {
            BoogieExpr::app("Real#FromInt", vec![BoogieExpr::BvToInt(Box::new(li))])
        }
        (Ty::Real, Ty::BitVec(w)) => {
            coerce_bv_width(BoogieExpr::app("Real#Floor", vec![li]), &Ty::Int, *w)
        }
        (Ty::BitVec(w), Ty::Char) => {
            let int_e = if *w > 32 {
                BoogieExpr::BvToInt(Box::new(coerce_bv_width(li, from_ty, 32)))
            } else {
                BoogieExpr::BvToInt(Box::new(li))
            };
            BoogieExpr::app("char#FromInt", vec![int_e])
        }
        (Ty::Char, Ty::BitVec(w)) => {
            coerce_bv_width(BoogieExpr::app("char#ToInt", vec![li]), &Ty::Int, *w)
        }
        (Ty::Int | Ty::Nat | Ty::BitVec(_), Ty::BitVec(w)) => coerce_bv_width(li, from_ty, *w),
        (Ty::Int | Ty::Nat, Ty::Ordinal) => BoogieExpr::app("ORD#FromNat", vec![li]),
        _ => ctx.coerce_to_expected_sort(li, from_ty, to_ty),
    }
}

fn resolve_fn_prefix_and_fuel<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    f: &bayleaf_resolve::FunctionHir,
    prefix_k: Option<&TypedExpr>,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    full_args: &mut Vec<BoogieExpr>,
) -> bool {
    let same_rec_scc = |active: Option<(Option<usize>, DefId)>| -> bool {
        matches!(active, Some((scc, id)) if id == f.id || (scc.is_some() && scc == f.scc_id))
    };
    let in_def_other = ctx.def_rec_scc.is_some() && !same_rec_scc(ctx.def_rec_scc);
    let in_ens_same_scc = same_rec_scc(ctx.ensures_rec_scc);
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
    if let Some(k_arg) = prefix_k_val {
        let eff_fuel = if in_def_other || in_ens_same_scc {
            BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")])
        } else {
            fuel.cloned()
                .unwrap_or_else(|| BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]))
        };
        full_args.push(eff_fuel);
        full_args.push(k_arg);
    } else if f.is_recursive {
        let eff_fuel = if in_def_other || in_ens_same_scc {
            BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")])
        } else {
            fuel.cloned()
                .unwrap_or_else(|| BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]))
        };
        full_args.push(eff_fuel);
    }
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

fn lower_function_call<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let TypedExprKind::FunctionCall {
        func,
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
        return lower_function_handle(ctx, f, type_args, lrec);
    }
    let same_rec_scc = |active: Option<(Option<usize>, DefId)>| -> bool {
        matches!(active, Some((scc, id)) if id == *func || (scc.is_some() && scc == f.scc_id))
    };
    let wrap_lit = same_rec_scc(ctx.lit_unroll_scc) || (ctx.lit_unroll_all_rec && f.is_recursive);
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
        full_args.push(ctx.old_heap.clone());
    }
    if ctx.heap_funcs.contains(func) {
        full_args.push(ctx.cur_heap.clone());
    }
    for i in 0..f.type_params.len() {
        let ta = type_args.get(i).cloned().unwrap_or(Ty::Int);
        full_args.push(ctx.type_tag_expr(&ta));
    }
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
    match rec_ty.unwrap_subset_base() {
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
            let c = ctx.fresh_var("let_missing");
            let sort = ctx.sort_of_ty(&v.ty);
            ctx.decls.push(BoogieDecl::Const {
                name: c.clone(),
                sort,
                unique: false,
                uses: vec![c.clone()],
            });
            inner_env.insert(v.id, BoogieExpr::var(c));
        }
    }
    let lbody = lower_expr(ctx, body, &inner_env, fuel);
    if binds.is_empty() {
        lbody
    } else {
        BoogieExpr::Let(binds, Box::new(lbody))
    }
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
    let mut qvars = Vec::with_capacity(binders.len());
    let mut binder_constraints = Vec::new();
    for b in binders {
        let bname = format!("q_{}", b.id.0);
        let bsort = ctx.sort_of_ty(&b.ty);
        let bv = BoogieExpr::var(&bname);
        if let Some(tc) = ctx.type_constraint(&bv, &b.ty) {
            binder_constraints.push(tc);
        }
        if let Some(ag) = LowerCtx::quant_binder_type_guard(&bv, &b.ty) {
            binder_constraints.push(ag);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&bv, &b.ty, &ctx.cur_heap)
        {
            binder_constraints.push(ac);
        }
        q_env.insert(b.id, bv);
        qvars.push((bname, bsort));
    }
    let q_fuel = if ctx.def_rec_scc.is_none() && fuel.is_some() {
        Some(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]))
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
    if let Some(guard) = binder_constraints.into_iter().reduce(BoogieExpr::and) {
        full_body = match kind {
            QuantKind::Forall => BoogieExpr::implies(guard, full_body),
            QuantKind::Exists => BoogieExpr::and(guard, full_body),
        };
    }
    let mut l_triggers = Vec::with_capacity(triggers.len());
    for tg in triggers {
        let group: Vec<BoogieExpr> = tg
            .iter()
            .map(|t| strip_trigger_wrappers(lower_expr(ctx, t, &q_env, q_fuel.clone())))
            .collect();
        if !group.is_empty() {
            l_triggers.push(group);
        }
    }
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
    let target_heap = at_label
        .and_then(|l| ctx.label_heaps.get(l))
        .map_or_else(|| ctx.old_heap.clone(), BoogieExpr::var);
    match inner.ty.unwrap_subset_base() {
        Ty::Set(_) | Ty::ISet(_) => lower_fresh_set(ctx, inner, &[], &target_heap, env, fuel),
        Ty::Seq(_) => {
            let le = lower_expr(ctx, inner, env, fuel);
            let i = BoogieExpr::var("$i");
            let elem = BoogieExpr::app(
                "Unbox_Ref",
                vec![BoogieExpr::app("Seq#Index", vec![le.clone(), i.clone()])],
            );
            let bounds = BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), i.clone()),
                BoogieExpr::bin(BBinOp::Lt, i, BoogieExpr::app("Seq#Length", vec![le])),
            );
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
    let target_heap = at_label
        .and_then(|l| ctx.label_heaps.get(l))
        .map_or_else(|| ctx.old_heap.clone(), BoogieExpr::var);
    let cur_h = ctx.cur_heap.clone();
    let mut acc = BoogieExpr::BoolLit(true);
    for e in exprs {
        let le = lower_expr(ctx, e, env, fuel.cloned());
        let eq_ref = |r: BoogieExpr| {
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
                let bounds = BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), i.clone()),
                    BoogieExpr::bin(BBinOp::Lt, i, BoogieExpr::app("Seq#Length", vec![le])),
                );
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
                    let tmp = ctx.fresh_var("dt_default");
                    let sort = ctx.sort_of_ty(&p.ty);
                    ctx.decls.push(BoogieDecl::Const {
                        name: tmp.clone(),
                        sort,
                        unique: false,
                        uses: vec![tmp.clone()],
                    });
                    BoogieExpr::var(tmp)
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

fn lower_literal_or_leaf<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> Option<BoogieExpr> {
    Some(match &expr.kind {
        TypedExprKind::BoolLit(b) => BoogieExpr::BoolLit(*b),
        TypedExprKind::IntLit(s) => {
            if let Ty::BitVec(w) = expr.ty.unwrap_newtype_and_subset_base()
                && *w > 0
            {
                BoogieExpr::BvLit(normalize_int_lit(s), *w)
            } else {
                BoogieExpr::app("LitInt", vec![BoogieExpr::IntLit(normalize_int_lit(s))])
            }
        }
        TypedExprKind::RealLit(s) => lower_real_lit(ctx, s),
        TypedExprKind::CharLit(s, raw_unit) => {
            let code = if ctx.opts.unicode_char {
                s.chars().next().map_or(0_u32, u32::from)
            } else if let Some(u) = raw_unit {
                u32::from(*u)
            } else {
                s.encode_utf16().next().map_or(0_u32, u32::from)
            };
            BoogieExpr::app(
                "LitChar",
                vec![BoogieExpr::app(
                    "char#FromInt",
                    vec![BoogieExpr::int(i64::from(code))],
                )],
            )
        }
        TypedExprKind::StringLit(s, raw_units) => lower_string_lit(ctx, s, raw_units.as_deref()),
        TypedExprKind::Local(id, name) => env
            .get(id)
            .cloned()
            .unwrap_or_else(|| BoogieExpr::var(format!("v_{}_{name}", id.0))),
        TypedExprKind::ConstRef(id, name, _) => {
            let (bname, c_ty) = ctx
                .prog
                .program
                .consts
                .iter()
                .find(|c| c.id == *id)
                .map_or_else(
                    || (name.clone(), expr.ty.clone()),
                    |c| (super::const_boogie_name(c), c.ty.clone()),
                );
            ctx.coerce_to_expected_sort(BoogieExpr::var(bname), &c_ty, &expr.ty)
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
            let mut acc = BoogieExpr::app("Seq#Empty", Vec::new());
            for e in elems {
                let le = lower_expr(ctx, e, env, fuel.clone());
                let bx = ctx.box_expr(le, &e.ty);
                acc = BoogieExpr::app("Seq#Build", vec![acc, bx]);
            }
            if elems.iter().all(|e| is_lit_expr(ctx, e)) {
                BoogieExpr::app("LitSeq", vec![acc])
            } else {
                acc
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            lower_seq_comprehension(ctx, len, init, env, fuel)
        }
        TypedExprKind::SetDisplay { is_iset: _, elems } => {
            let mut acc = BoogieExpr::app("Set#Empty", Vec::new());
            for e in elems {
                let le = lower_expr(ctx, e, env, fuel.clone());
                let bx = ctx.box_expr(le, &e.ty);
                acc = BoogieExpr::app("Set#UnionOne", vec![acc, bx]);
            }
            if elems.iter().all(|e| is_lit_expr(ctx, e)) {
                BoogieExpr::app("LitSet", vec![acc])
            } else {
                acc
            }
        }
        TypedExprKind::MultiSetDisplay(elems) => {
            let mut acc = BoogieExpr::app("MultiSet#Empty", Vec::new());
            for e in elems {
                let le = lower_expr(ctx, e, env, fuel.clone());
                let bx = ctx.box_expr(le, &e.ty);
                acc = BoogieExpr::app("MultiSet#UnionOne", vec![acc, bx]);
            }
            if elems.iter().all(|e| is_lit_expr(ctx, e)) {
                BoogieExpr::app("LitMultiSet", vec![acc])
            } else {
                acc
            }
        }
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
    let eff_fuel = fuel.unwrap_or_else(|| BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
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
        TypedExprKind::Unary { op, expr: inner } => lower_unary_expr(ctx, *op, inner, env, fuel),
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
            ctx.type_constraint(&coerced, target)
                .unwrap_or(BoogieExpr::BoolLit(true))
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
        TypedExprKind::Apply { callee, args } => {
            lower_arrow_call(ctx, expr, callee, args, env, fuel.as_ref())
        }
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
            BoogieExpr::app(
                match receiver.ty.unwrap_newtype_and_subset_base() {
                    Ty::Array { dims, .. } if *dims > 1 => {
                        format!("_System.array{dims}.Length{dim}")
                    }
                    _ => "_System.array.Length".to_owned(),
                },
                vec![lr],
            )
        }
        TypedExprKind::MemLoc { receiver, .. } => {
            if let Some(r) = receiver.as_deref() {
                lower_expr(ctx, r, env, fuel)
            } else {
                ctx.cur_this
                    .clone()
                    .unwrap_or_else(|| BoogieExpr::var("null"))
            }
        }
        TypedExprKind::Old {
            at_label,
            expr: inner,
        } => {
            let target_heap = at_label
                .as_ref()
                .and_then(|l| ctx.label_heaps.get(l))
                .map_or_else(|| ctx.old_heap.clone(), BoogieExpr::var);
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
        TypedExprKind::Unchanged { at_label, exprs } => {
            lower_unchanged_expr(ctx, at_label.as_deref(), exprs, env, fuel.as_ref())
        }
        TypedExprKind::StmtExpr { expr: inner, .. } => lower_expr(ctx, inner, env, fuel),
        TypedExprKind::Unreachable => {
            let sort = ctx.sort_of_ty(&expr.ty);
            let c = ctx.fresh_var("unreach");
            ctx.decls.push(BoogieDecl::Const {
                name: c.clone(),
                sort,
                unique: false,
                uses: vec![c.clone()],
            });
            BoogieExpr::var(c)
        }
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
            let then_raw = lower_expr(ctx, then_branch, env, fuel.clone());
            let lt = ctx.coerce_to_expected_sort(then_raw, &then_branch.ty, &expr.ty);
            let else_raw = lower_expr(ctx, else_branch, env, fuel);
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
            expr.span,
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

pub(crate) fn lower_assert_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let assert_fuel = fuel.unwrap_or_else(|| {
        BoogieExpr::app(
            "$LS",
            vec![BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")])],
        )
    });
    let mut inlined = Vec::new();
    lower_assert_expr_inner(ctx, expr, env, &assert_fuel, Some(&mut inlined))
}

fn expr_contains_quantifier(expr: &TypedExpr) -> bool {
    expr_any(expr, &mut |e| {
        matches!(e.kind, TypedExprKind::Quantifier { .. })
    })
}

fn expr_calls_recursive_fn(ctx: &LowerCtx<'_>, expr: &TypedExpr) -> bool {
    expr_any(expr, &mut |e| {
        matches!(
            &e.kind,
            TypedExprKind::FunctionCall { func, .. }
                if ctx.functions_by_id.get(func).is_some_and(|g| g.is_recursive)
        )
    })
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
    let mut qvars = Vec::with_capacity(binders.len());
    let mut binder_constraints = Vec::new();
    for b in binders {
        let bname = format!("q_{}", b.id.0);
        let bsort = ctx.sort_of_ty(&b.ty);
        let bv = BoogieExpr::var(&bname);
        if let Some(tc) = ctx.type_constraint(&bv, &b.ty) {
            binder_constraints.push(tc);
        }
        if let Some(ag) = LowerCtx::quant_binder_type_guard(&bv, &b.ty) {
            binder_constraints.push(ag);
        }
        if ctx.heap_in_scope
            && let Some(da) = ctx.dtype_assumption(&bv, &b.ty)
        {
            binder_constraints.push(da);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&bv, &b.ty, &ctx.cur_heap)
        {
            binder_constraints.push(ac);
        }
        q_env.insert(b.id, bv);
        qvars.push((bname, bsort));
    }
    let mut full_body = lower_assert_expr_inner(ctx, body, &q_env, assert_fuel, None);
    if let Some(r) = range {
        let range_fuel = if ctx.def_rec_scc.is_none() {
            Some(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]))
        } else {
            Some(assert_fuel.clone())
        };
        let lr = lower_expr(ctx, r, &q_env, range_fuel);
        full_body = BoogieExpr::implies(lr, full_body);
    }
    if !binder_constraints.is_empty() {
        let guard = binder_constraints
            .into_iter()
            .reduce(BoogieExpr::and)
            .unwrap_or(BoogieExpr::BoolLit(true));
        full_body = BoogieExpr::implies(guard, full_body);
    }
    let mut l_triggers = Vec::with_capacity(triggers.len());
    for tg in triggers {
        let group: Vec<BoogieExpr> = tg
            .iter()
            .map(|t| strip_trigger_wrappers(lower_expr(ctx, t, &q_env, Some(assert_fuel.clone()))))
            .collect();
        if !group.is_empty() {
            l_triggers.push(group);
        }
    }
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

fn lower_assert_expr_inner<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    assert_fuel: &BoogieExpr,
    mut inlined: Option<&mut Vec<DefId>>,
) -> BoogieExpr {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            let l = lower_assert_expr_inner(ctx, left, env, assert_fuel, inlined.as_deref_mut());
            let r = lower_assert_expr_inner(ctx, right, env, assert_fuel, inlined);
            BoogieExpr::and(l, r)
        }
        TypedExprKind::Binary {
            op: BinOp::Implies,
            left,
            right,
        } => {
            let l = lower_expr(ctx, left, env, Some(assert_fuel.clone()));
            let r = lower_assert_expr_inner(ctx, right, env, assert_fuel, inlined);
            BoogieExpr::implies(l, r)
        }
        TypedExprKind::Binary {
            op: BinOp::Explies,
            left,
            right,
        } => {
            let r = lower_expr(ctx, right, env, Some(assert_fuel.clone()));
            let l = lower_assert_expr_inner(ctx, left, env, assert_fuel, inlined);
            BoogieExpr::implies(r, l)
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
            func,
            type_args,
            receiver,
            args,
            prefix_k: None,
        } if ctx.def_rec_scc.is_none() => {
            if let Some(inlined_list) = inlined
                && inlined_list.len() < 2
                && !inlined_list.contains(func)
            {
                try_inline_quant_pred_assert(
                    ctx,
                    expr,
                    env,
                    assert_fuel,
                    *func,
                    type_args,
                    receiver.as_deref(),
                    args,
                    inlined_list,
                )
            } else {
                lower_expr(ctx, expr, env, Some(assert_fuel.clone()))
            }
        }
        _ => lower_expr(ctx, expr, env, Some(assert_fuel.clone())),
    }
}

#[allow(clippy::too_many_arguments)]
fn try_inline_quant_pred_assert<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    assert_fuel: &BoogieExpr,
    func: DefId,
    type_args: &[Ty],
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    inlined: &mut Vec<DefId>,
) -> BoogieExpr {
    let orig = lower_expr(ctx, expr, env, Some(assert_fuel.clone()));
    let Some(f) = ctx.functions_by_id.get(&func).copied().cloned() else {
        return orig;
    };
    if f.is_opaque
        || !matches!(f.return_ty, Ty::Bool)
        || matches!(
            f.kind,
            FunctionKind::GreatestPredicate
                | FunctionKind::LeastPredicate
                | FunctionKind::TwostateFunction
                | FunctionKind::TwostatePredicate
        )
        || !f.reads.is_empty()
        || ctx.heap_funcs.contains(&f.id)
    {
        return orig;
    }
    let Some(f_body) = &f.body else {
        return orig;
    };
    if !f.is_recursive && !expr_contains_quantifier(f_body) && !expr_calls_recursive_fn(ctx, f_body)
    {
        return orig;
    }

    let mut can_call_args = Vec::new();
    let mut f_env = HashMap::new();
    let mut bound_tp_tags = Vec::with_capacity(f.type_params.len());
    for (i, tp) in f.type_params.iter().enumerate() {
        let ta = type_args.get(i).cloned().unwrap_or(Ty::Int);
        let tag = ctx.type_tag_expr(&ta);
        can_call_args.push(tag.clone());
        bound_tp_tags.push((tp.id, tag, ta));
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
            return orig;
        };
        can_call_args.push(coerced_this.clone());
        f_env.insert(tp.id, coerced_this.clone());
        Some((coerced_this, ctx.sort_of_ty(&tp.ty)))
    } else {
        None
    };

    for (i, p) in f.params.iter().enumerate() {
        let Some(a) = args.get(i) else {
            return orig;
        };
        let la = lower_expr(ctx, a, env, Some(assert_fuel.clone()));
        let coerced = ctx.coerce_to_expected_sort(la, &a.ty, &p.ty);
        can_call_args.push(coerced.clone());
        f_env.insert(p.id, coerced);
    }

    let prev_tp_tags = ctx.active_type_param_tags.clone();
    let prev_tp_tys = ctx.active_type_param_tys.clone();
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    for (tp_id, tag, ta) in bound_tp_tags {
        ctx.active_type_param_tags.insert(tp_id, tag);
        ctx.active_type_param_tys.insert(tp_id, ta);
    }
    if let Some((ct, cts)) = next_this {
        ctx.cur_this = Some(ct);
        ctx.cur_this_sort = Some(cts);
    }

    let can_call = BoogieExpr::app(format!("{}#canCall", f.boogie_name), can_call_args);
    inlined.push(func);
    let expanded = lower_assert_expr_inner(ctx, f_body, &f_env, assert_fuel, Some(inlined));
    inlined.pop();

    ctx.active_type_param_tags = prev_tp_tags;
    ctx.active_type_param_tys = prev_tp_tys;
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;

    BoogieExpr::or(orig, BoogieExpr::and(can_call, expanded))
}

fn lower_unary_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    op: UnOp,
    inner: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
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
        UnOp::Neg => BoogieExpr::Unary(if is_bv { BUnOp::BvNeg } else { BUnOp::Neg }, Box::new(li)),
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
    let mut full_args = vec![lc];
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
    if is_req
        && matches!(
            callee.ty.unwrap_subset_base(),
            Ty::Arrow {
                kind: ArrowKind::Pure,
                ..
            }
        )
    {
        return BoogieExpr::BoolLit(true);
    }
    let lc = lower_expr(ctx, callee, env, fuel.cloned());
    let mut full_args = vec![lc];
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
    match rec_ty.unwrap_subset_base() {
        Ty::Seq(_) => BoogieExpr::app("Seq#Update", vec![lr, li, ctx.box_expr(lv, &value.ty)]),
        Ty::Map(k_ty, v_ty) | Ty::IMap(k_ty, v_ty) => BoogieExpr::app(
            "Map#Build",
            vec![lr, ctx.box_expr(li, k_ty), ctx.box_expr(lv, v_ty)],
        ),
        Ty::MultiSet(k_ty) => {
            BoogieExpr::Store(Box::new(lr), Box::new(ctx.box_expr(li, k_ty)), Box::new(lv))
        }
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
    if matches!(receiver.ty.unwrap_subset_base(), Ty::Arrow { .. }) && field == "reads" {
        return if matches!(expr_ty.unwrap_subset_base(), Ty::Set(_) | Ty::ISet(_)) {
            BoogieExpr::app(ensure_reads_decl(ctx, 0), vec![lr])
        } else {
            lr
        };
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

fn lower_order_rel(
    ctx: &LowerCtx<'_>,
    is_strict: bool,
    is_gt: bool,
    left: (BoogieExpr, &Ty),
    right: (BoogieExpr, &Ty),
) -> BoogieExpr {
    let (ll, l_ty) = left;
    let (lr, r_ty) = right;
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
        Ty::Set(_) | Ty::ISet(_) => {
            let sub = BoogieExpr::app("Set#Subset", vec![small.clone(), large.clone()]);
            if is_strict {
                BoogieExpr::and(
                    sub,
                    BoogieExpr::not(BoogieExpr::app("Set#Equal", vec![small, large])),
                )
            } else {
                sub
            }
        }
        Ty::MultiSet(_) => {
            let sub = BoogieExpr::app("MultiSet#Subset", vec![small.clone(), large.clone()]);
            if is_strict {
                BoogieExpr::and(
                    sub,
                    BoogieExpr::not(BoogieExpr::app("MultiSet#Equal", vec![small, large])),
                )
            } else {
                sub
            }
        }
        Ty::Char => BoogieExpr::bin(
            cmp_op,
            BoogieExpr::app("char#ToInt", vec![small]),
            BoogieExpr::app("char#ToInt", vec![large]),
        ),
        Ty::Datatype { .. } if matches!(large_ty.unwrap_subset_base(), Ty::Datatype { .. }) => {
            BoogieExpr::bin(
                cmp_op,
                BoogieExpr::app("DtRank", vec![small]),
                BoogieExpr::app("DtRank", vec![large]),
            )
        }
        _ if matches!(
            (ctx.sort_of_ty(small_ty), ctx.sort_of_ty(large_ty)),
            (BoogieSort::Box | BoogieSort::Datatype, _)
                | (_, BoogieSort::Box | BoogieSort::Datatype)
        ) =>
        {
            let rank_sm = BoogieExpr::app("BoxRank", vec![ctx.box_expr(small, small_ty)]);
            let rank_lg = BoogieExpr::app("BoxRank", vec![ctx.box_expr(large, large_ty)]);
            BoogieExpr::bin(cmp_op, rank_sm, rank_lg)
        }
        _ => BoogieExpr::bin(cmp_op, small, large),
    }
}

fn lower_collection_or_arith_binary(
    ctx: &LowerCtx<'_>,
    op: BinOp,
    ll: BoogieExpr,
    lr: BoogieExpr,
    left_ty: &Ty,
    right_ty: &Ty,
) -> Option<BoogieExpr> {
    let lty = left_ty.unwrap_subset_base();
    let rty = right_ty.unwrap_subset_base();
    let base_lty = left_ty.unwrap_newtype_and_subset_base();
    Some(match op {
        BinOp::Eq | BinOp::Neq => {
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
            let mem = match rty {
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
            _ => BoogieExpr::bin(BBinOp::Add, unwrap_lit_int(ll), unwrap_lit_int(lr)),
        },
        BinOp::Sub => match lty {
            Ty::Set(_) | Ty::ISet(_) => BoogieExpr::app("Set#Difference", vec![ll, lr]),
            Ty::MultiSet(_) => BoogieExpr::app("MultiSet#Difference", vec![ll, lr]),
            Ty::Map(_, _) | Ty::IMap(_, _) => BoogieExpr::app("Map#Subtract", vec![ll, lr]),
            Ty::Char => BoogieExpr::app("char#Minus", vec![ll, lr]),
            _ => BoogieExpr::bin(BBinOp::Sub, unwrap_lit_int(ll), unwrap_lit_int(lr)),
        },
        BinOp::Mul => {
            let in_lit_unroll = ctx.lit_unroll_scc.is_some() || ctx.lit_unroll_all_rec;
            match lty {
                Ty::Set(_) | Ty::ISet(_) => BoogieExpr::app("Set#Intersection", vec![ll, lr]),
                Ty::MultiSet(_) => BoogieExpr::app("MultiSet#Intersection", vec![ll, lr]),
                _ if matches!(base_lty, Ty::Real) => BoogieExpr::bin(BBinOp::Mul, ll, lr),
                _ => lower_int_mul(unwrap_lit_int(ll), unwrap_lit_int(lr), in_lit_unroll),
            }
        }
        BinOp::Div => {
            if matches!(base_lty, Ty::Real) {
                BoogieExpr::bin(BBinOp::RealDiv, ll, lr)
            } else {
                let in_lit_unroll = ctx.lit_unroll_scc.is_some() || ctx.lit_unroll_all_rec;
                lower_int_div(unwrap_lit_int(ll), unwrap_lit_int(lr), in_lit_unroll)
            }
        }
        BinOp::Mod => {
            let in_lit_unroll = ctx.lit_unroll_scc.is_some() || ctx.lit_unroll_all_rec;
            lower_int_mod(unwrap_lit_int(ll), unwrap_lit_int(lr), in_lit_unroll)
        }
        _ => return None,
    })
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
    let lty = left.ty.unwrap_subset_base();
    if let Ty::BitVec(w) = left.ty.unwrap_newtype_and_subset_base() {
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
            && let Some(bv_res) = lower_bv_binary(op, *w, ll.clone(), lr.clone(), &right.ty)
        {
            return bv_res;
        }
    }
    if let Some(res) =
        lower_collection_or_arith_binary(ctx, op, ll.clone(), lr.clone(), &left.ty, &right.ty)
    {
        return res;
    }
    match op {
        BinOp::Equiv => BoogieExpr::bin(BBinOp::Equiv, ll, lr),
        BinOp::Implies => BoogieExpr::implies(ll, lr),
        BinOp::Explies => BoogieExpr::implies(lr, ll),
        BinOp::And => BoogieExpr::and(ll, lr),
        BinOp::Or => BoogieExpr::or(ll, lr),
        BinOp::Lt => lower_order_rel(ctx, true, false, (ll, &left.ty), (lr, &right.ty)),
        BinOp::Le => lower_order_rel(ctx, false, false, (ll, &left.ty), (lr, &right.ty)),
        BinOp::Gt => lower_order_rel(ctx, true, true, (ll, &left.ty), (lr, &right.ty)),
        BinOp::Ge => lower_order_rel(ctx, false, true, (ll, &left.ty), (lr, &right.ty)),
        BinOp::DecreasesTo => lower_decreases_pair_typed(ctx, &ll, &left.ty, &lr, &right.ty),
        BinOp::NonincreasesTo => BoogieExpr::or(
            lower_decreases_pair_typed(ctx, &ll, &left.ty, &lr, &right.ty),
            ctx.eq_expr(ll, lr, lty),
        ),
        _ => BoogieExpr::int(0),
    }
}

fn ty_has_datatype(ty: &Ty) -> bool {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Datatype { .. } => true,
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Ghost(t) => {
            ty_has_datatype(t)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_has_datatype(k) || ty_has_datatype(v),
        Ty::Tuple(ts) => ts.iter().any(ty_has_datatype),
        _ => false,
    }
}

fn decreases_rank_family(ty: &Ty) -> u8 {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Datatype { .. } => 1,
        Ty::Seq(elem) if ty_has_datatype(elem) => 2,
        Ty::Seq(_) => 3,
        Ty::Set(_) | Ty::ISet(_) => 4,
        Ty::Map(_, _) | Ty::IMap(_, _) => 5,
        Ty::MultiSet(_) => 6,
        _ => 0,
    }
}

fn decreases_rank_expr(e: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Datatype { .. } => Some(BoogieExpr::app("DtRank", vec![e.clone()])),
        Ty::Seq(elem) if ty_has_datatype(elem) => {
            Some(BoogieExpr::app("Seq#Rank", vec![e.clone()]))
        }
        Ty::Seq(_) => Some(BoogieExpr::app("Seq#Length", vec![e.clone()])),
        Ty::Set(_) | Ty::ISet(_) => Some(BoogieExpr::app("Set#Card", vec![e.clone()])),
        Ty::Map(_, _) | Ty::IMap(_, _) => Some(BoogieExpr::app("Map#Card", vec![e.clone()])),
        Ty::MultiSet(_) => Some(BoogieExpr::app("MultiSet#Card", vec![e.clone()])),
        _ => None,
    }
}

#[must_use]
pub fn lower_decreases_pair_typed(
    ctx: &LowerCtx<'_>,
    smaller: &BoogieExpr,
    smaller_ty: &Ty,
    larger: &BoogieExpr,
    larger_ty: &Ty,
) -> BoogieExpr {
    let f1 = decreases_rank_family(smaller_ty);
    let f2 = decreases_rank_family(larger_ty);
    if f1 != 0
        && f2 != 0
        && f1 != f2
        && let (Some(r_small), Some(r_large)) = (
            decreases_rank_expr(smaller, smaller_ty),
            decreases_rank_expr(larger, larger_ty),
        )
    {
        return BoogieExpr::bin(BBinOp::Lt, r_small, r_large);
    }
    if matches!(smaller_ty.unwrap_newtype_and_subset_base(), Ty::BitVec(w) if *w > 0)
        && matches!(larger_ty.unwrap_newtype_and_subset_base(), Ty::BitVec(w) if *w > 0)
    {
        return BoogieExpr::bin(
            BBinOp::Lt,
            BoogieExpr::BvToInt(Box::new(smaller.clone())),
            BoogieExpr::BvToInt(Box::new(larger.clone())),
        );
    }
    if ctx.sort_of_ty(smaller_ty) != ctx.sort_of_ty(larger_ty) {
        return BoogieExpr::BoolLit(false);
    }
    lower_decreases_pair(smaller, larger, larger_ty)
}

#[must_use]
pub fn lower_decreases_pair(smaller: &BoogieExpr, larger: &BoogieExpr, ty: &Ty) -> BoogieExpr {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Int | Ty::Nat | Ty::Ordinal => BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), larger.clone()),
            BoogieExpr::bin(BBinOp::Lt, smaller.clone(), larger.clone()),
        ),
        Ty::Char => BoogieExpr::bin(
            BBinOp::Lt,
            BoogieExpr::app("char#ToInt", vec![smaller.clone()]),
            BoogieExpr::app("char#ToInt", vec![larger.clone()]),
        ),
        Ty::Seq(elem) if ty_has_datatype(elem) => BoogieExpr::bin(
            BBinOp::Lt,
            BoogieExpr::app("Seq#Rank", vec![smaller.clone()]),
            BoogieExpr::app("Seq#Rank", vec![larger.clone()]),
        ),
        Ty::Seq(_) => BoogieExpr::bin(
            BBinOp::Lt,
            BoogieExpr::app("Seq#Length", vec![smaller.clone()]),
            BoogieExpr::app("Seq#Length", vec![larger.clone()]),
        ),
        Ty::Set(_) | Ty::ISet(_) => BoogieExpr::and(
            BoogieExpr::app("Set#Subset", vec![smaller.clone(), larger.clone()]),
            BoogieExpr::not(BoogieExpr::app(
                "Set#Equal",
                vec![smaller.clone(), larger.clone()],
            )),
        ),
        Ty::MultiSet(_) => BoogieExpr::and(
            BoogieExpr::app("MultiSet#Subset", vec![smaller.clone(), larger.clone()]),
            BoogieExpr::not(BoogieExpr::app(
                "MultiSet#Equal",
                vec![smaller.clone(), larger.clone()],
            )),
        ),
        Ty::Map(_, _) | Ty::IMap(_, _) => BoogieExpr::bin(
            BBinOp::Lt,
            BoogieExpr::app("Map#Card", vec![smaller.clone()]),
            BoogieExpr::app("Map#Card", vec![larger.clone()]),
        ),
        Ty::Datatype { .. } => BoogieExpr::bin(
            BBinOp::Lt,
            BoogieExpr::app("DtRank", vec![smaller.clone()]),
            BoogieExpr::app("DtRank", vec![larger.clone()]),
        ),
        Ty::Bool => BoogieExpr::and(BoogieExpr::not(smaller.clone()), larger.clone()),
        Ty::BitVec(w) if *w > 0 => BoogieExpr::bin(
            BBinOp::Lt,
            BoogieExpr::BvToInt(Box::new(smaller.clone())),
            BoogieExpr::BvToInt(Box::new(larger.clone())),
        ),
        _ => BoogieExpr::bin(BBinOp::Lt, smaller.clone(), larger.clone()),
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

fn coerce_bv_shift_amt(expr: BoogieExpr, rhs_ty: &Ty, w: u32) -> BoogieExpr {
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
    // Unify shift amounts across bv8..bv128 onto int2bv(8) so mixed widths share one encoding.
    let k = if (8..=255).contains(&w) {
        8
    } else {
        w.bit_width().min(w).max(1)
    };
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

fn lower_bv_binary(
    op: BinOp,
    w: u32,
    ll: BoogieExpr,
    lr: BoogieExpr,
    rhs_ty: &Ty,
) -> Option<BoogieExpr> {
    match op {
        BinOp::Add => Some(BoogieExpr::bin(BBinOp::BvAdd, ll, lr)),
        BinOp::Sub => Some(BoogieExpr::bin(BBinOp::BvSub, ll, lr)),
        BinOp::Mul => Some(BoogieExpr::bin(BBinOp::BvMul, ll, lr)),
        BinOp::Div => Some(BoogieExpr::bin(BBinOp::BvUDiv, ll, lr)),
        BinOp::Mod => Some(BoogieExpr::bin(BBinOp::BvURem, ll, lr)),
        BinOp::BitAnd => Some(BoogieExpr::bin(BBinOp::BvAnd, ll, lr)),
        BinOp::BitOr => Some(BoogieExpr::bin(BBinOp::BvOr, ll, lr)),
        BinOp::BitXor => Some(BoogieExpr::bin(BBinOp::BvXor, ll, lr)),
        BinOp::Lt => Some(BoogieExpr::bin(BBinOp::BvULt, ll, lr)),
        BinOp::Le => Some(BoogieExpr::bin(BBinOp::BvULe, ll, lr)),
        BinOp::Gt => Some(BoogieExpr::bin(BBinOp::BvUGt, ll, lr)),
        BinOp::Ge => Some(BoogieExpr::bin(BBinOp::BvUGe, ll, lr)),
        BinOp::ShiftLeft => Some(BoogieExpr::bin(
            BBinOp::BvShl,
            ll,
            coerce_bv_shift_amt(lr, rhs_ty, w),
        )),
        BinOp::ShiftRight => Some(BoogieExpr::bin(
            BBinOp::BvLShr,
            ll,
            coerce_bv_shift_amt(lr, rhs_ty, w),
        )),
        BinOp::BvRotateLeft | BinOp::BvRotateRight => {
            if w <= 1 {
                Some(ll)
            } else {
                let bw = BoogieExpr::BvLit(w.to_string(), w);
                let amt = coerce_bv_rotate_amt(lr, rhs_ty, w);
                let rev = BoogieExpr::bin(BBinOp::BvSub, bw, amt.clone());
                if op == BinOp::BvRotateLeft {
                    Some(BoogieExpr::bin(
                        BBinOp::BvOr,
                        BoogieExpr::bin(BBinOp::BvShl, ll.clone(), amt),
                        BoogieExpr::bin(BBinOp::BvLShr, ll, rev),
                    ))
                } else {
                    Some(BoogieExpr::bin(
                        BBinOp::BvOr,
                        BoogieExpr::bin(BBinOp::BvLShr, ll.clone(), amt),
                        BoogieExpr::bin(BBinOp::BvShl, ll, rev),
                    ))
                }
            }
        }
        _ => None,
    }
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
    let Some(dt) = ctx.datatypes_by_id.get(&datatype).copied().cloned() else {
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
                    || BoogieExpr::app(super::dt_destructor_name(&dt, &p.name), vec![lr.clone()]),
                    |(val, rhs_ty)| ctx.coerce_to_expected_sort(val.clone(), rhs_ty, &p.ty),
                )
            })
            .collect();
        let rebuilt = if args.is_empty() {
            BoogieExpr::var(format!("{}.{}", dt.boogie_name, ctor.name))
        } else {
            BoogieExpr::app(format!("{}.{}", dt.boogie_name, ctor.name), args)
        };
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
        let mut params = vec![("h".to_owned(), BoogieSort::Handle)];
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

fn ensure_apply_decl(ctx: &mut LowerCtx<'_>, arity: usize) -> String {
    ensure_handle_arity_decl(
        &mut ctx.apply_arities,
        &mut ctx.decls,
        "Apply",
        arity,
        BoogieSort::Box,
    )
}

fn ensure_requires_decl(ctx: &mut LowerCtx<'_>, arity: usize) -> String {
    ensure_handle_arity_decl(
        &mut ctx.requires_arities,
        &mut ctx.decls,
        "Requires",
        arity,
        BoogieSort::Bool,
    )
}

fn ensure_reads_decl(ctx: &mut LowerCtx<'_>, arity: usize) -> String {
    ensure_handle_arity_decl(
        &mut ctx.reads_arities,
        &mut ctx.decls,
        "Reads",
        arity,
        BoogieSort::Set,
    )
}

fn is_fresh_ref_expr(old_h: &BoogieExpr, r: BoogieExpr) -> BoogieExpr {
    BoogieExpr::and(
        BoogieExpr::neq(r.clone(), BoogieExpr::var("null")),
        BoogieExpr::not(BoogieExpr::app(
            "Unbox_Bool",
            vec![BoogieExpr::app(
                "read",
                vec![old_h.clone(), r, BoogieExpr::var("alloc")],
            )],
        )),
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

fn reads_frame_ty(r: &TypedExpr) -> Ty {
    match &r.kind {
        TypedExprKind::MemLoc {
            receiver: Some(rec),
            ..
        } => rec.ty.clone(),
        TypedExprKind::MemLoc { receiver: None, .. } => Ty::Object { nullable: false },
        _ => r.ty.clone(),
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_handle_reads_axiom<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    reads_arity: usize,
    qvars: Vec<(String, BoogieSort)>,
    apply_args: Vec<BoogieExpr>,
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
    if reads.is_empty() {
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                qvars,
                vec![vec![reads_call.clone()]],
                None,
                BoogieExpr::eq(reads_call, BoogieExpr::app("Set#Empty", Vec::new())),
            ),
            uses: base_uses,
        });
        return;
    }
    let frames: Vec<(BoogieExpr, Ty)> = reads
        .iter()
        .map(|r| {
            (
                lower_expr(ctx, r, axiom_env, fuel.cloned()),
                reads_frame_ty(r),
            )
        })
        .collect();
    if let Some(set_expr) = build_reads_set_from_frames(&frames) {
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                qvars,
                vec![vec![reads_call.clone()]],
                None,
                BoogieExpr::eq(reads_call, set_expr),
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
                BoogieExpr::bin(BBinOp::Equiv, mem, obj_in_lowered_frames(ctx, &o, &frames)),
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
    let u_apply_head = if cap_params.is_empty() {
        BoogieExpr::var(handle_fn)
    } else {
        BoogieExpr::app(
            handle_fn,
            cap_params.iter().map(|(n, _)| BoogieExpr::var(n)).collect(),
        )
    };
    let mut u_apply_args = vec![u_apply_head];
    let mut u_fn_args = Vec::new();
    if f.is_recursive {
        u_fn_args.push(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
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
            BoogieExpr::eq(req_call, f_req_call),
        ),
        uses: req_uses,
    });

    emit_handle_reads_axiom(
        ctx,
        f.params.len(),
        qvars,
        apply_args,
        &f.reads,
        f.reads_star,
        param_env,
        None,
        base_uses,
    );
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
            BoogieExpr::app(
                "Unbox_Bool",
                vec![BoogieExpr::app(
                    "read",
                    vec![heap.clone(), val, BoogieExpr::var("alloc")],
                )],
            ),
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
            let bounds = BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), i.clone()),
                BoogieExpr::bin(BBinOp::Lt, i, BoogieExpr::app("Seq#Length", vec![val])),
            );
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
    ctx: &mut LowerCtx<'_>,
    f: &bayleaf_resolve::FunctionHir,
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
    let tag_exprs: Vec<BoogieExpr> = (0..f.type_params.len())
        .map(|i| ctx.type_tag_expr(type_args.get(i).unwrap_or(&Ty::Int)))
        .collect();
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
    if uses_heap {
        cap_params.push(("$Heap".to_owned(), BoogieSort::Heap));
        cap_args.push(ctx.cur_heap.clone());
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
    let mut apply_args = vec![if caps.cap_params.is_empty() {
        BoogieExpr::var(handle_fn)
    } else {
        BoogieExpr::app(
            handle_fn,
            caps.cap_params
                .iter()
                .map(|(n, _)| BoogieExpr::var(n))
                .collect(),
        )
    }];
    let (mut fn_args, mut req_args) = (Vec::new(), Vec::new());
    if f.is_recursive {
        fn_args.push(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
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
    type_args: &[Ty],
    lrec: Option<(BoogieExpr, &Ty)>,
) -> BoogieExpr {
    let caps = build_fn_handle_caps(ctx, f, type_args, lrec);
    let key = (
        f.id,
        format!("{:?}|{:?}", caps.tag_exprs, caps.cap_params),
        caps.has_self,
    );
    if let Some(existing) = ctx.fn_handles.get(&key).cloned() {
        return if caps.cap_args.is_empty() {
            BoogieExpr::var(existing)
        } else {
            BoogieExpr::app(existing, caps.cap_args)
        };
    }
    let handle_fn = ctx.fresh_var("FnHandle");
    ctx.fn_handles.insert(key, handle_fn.clone());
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
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => expr_any(e, pred),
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
        | TypedExprKind::CharLit(_, _)
        | TypedExprKind::StringLit(_, _)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(_, _, _)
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
        TypedStmtKind::Print(es) | TypedStmtKind::Yield(es) => es.iter().any(|e| expr_any(e, pred)),
        TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Reveal { .. }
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

fn expr_mentions_this(expr: &TypedExpr) -> bool {
    expr_any(expr, &mut |e| matches!(e.kind, TypedExprKind::This))
}

fn expr_mentions_heap(expr: &TypedExpr, heap_funcs: &HashSet<DefId>) -> bool {
    expr_any(expr, &mut |e| match &e.kind {
        TypedExprKind::FieldRead { .. }
        | TypedExprKind::Old { .. }
        | TypedExprKind::Fresh { .. }
        | TypedExprKind::Allocated(_)
        | TypedExprKind::Unchanged { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. } => true,
        TypedExprKind::Index { receiver, .. }
        | TypedExprKind::IndexUpdate { receiver, .. }
        | TypedExprKind::Slice { receiver, .. } => {
            matches!(receiver.ty.unwrap_subset_base(), Ty::Array { .. })
        }
        TypedExprKind::FunctionCall { func, .. } => heap_funcs.contains(func),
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
    uses_heap: bool,
    cap_ly: bool,
    fuel: Option<&BoogieExpr>,
) -> Option<BoogieExpr> {
    let existing = ctx.lambda_handles.get(key).cloned()?;
    let mut args: Vec<BoogieExpr> = captured.iter().map(|(_, (e, _))| e.clone()).collect();
    for tname in tag_vars {
        args.push(BoogieExpr::var(tname));
    }
    if cap_this && let Some(te) = &ctx.cur_this {
        args.push(te.clone());
    }
    if uses_heap {
        args.push(ctx.cur_heap.clone());
    }
    if cap_ly && let Some(f) = fuel {
        args.push(f.clone());
    }
    Some(if args.is_empty() {
        BoogieExpr::var(existing)
    } else {
        BoogieExpr::app(existing, args)
    })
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
    let mut apply_args = vec![if cap_params.is_empty() {
        BoogieExpr::var(handle_fn)
    } else {
        BoogieExpr::app(
            handle_fn,
            cap_params.iter().map(|(n, _)| BoogieExpr::var(n)).collect(),
        )
    }];
    let mut inner_env = HashMap::new();
    for (lid, ev) in axiom_env {
        inner_env.insert(*lid, ev.clone());
    }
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
    let boxed_body = ctx.box_expr(lbody, &body.ty);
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
    let mut req_uses = base_uses.clone();
    req_uses.push(req_fn);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars.clone(),
            vec![vec![req_call.clone()]],
            None,
            BoogieExpr::implies(req_expr, req_call),
        ),
        uses: req_uses,
    });

    emit_handle_reads_axiom(
        ctx,
        params.len(),
        qvars,
        apply_args,
        reads,
        reads_star,
        &inner_env,
        canon_fuel,
        base_uses,
    );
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
        cap_params.push(("$Heap".to_owned(), BoogieSort::Heap));
        cap_args.push(ctx.cur_heap.clone());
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
    _span: bayleaf_core::Span,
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
        && (requires.iter().any(expr_mentions_this)
            || reads.iter().any(expr_mentions_this)
            || expr_mentions_this(body));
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
    if let Some(hit) = lower_lambda_cached(
        ctx, &key, &captured, &tag_vars, cap_this, uses_heap, cap_ly, fuel,
    ) {
        return hit;
    }

    let canon_fuel = Some(if cap_ly {
        BoogieExpr::var("$cap_ly")
    } else {
        fuel.cloned().unwrap_or_else(|| {
            BoogieExpr::app(
                "$LS",
                vec![BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")])],
            )
        })
    });
    let handle_fn = ctx.fresh_var("LambdaHandle");
    ctx.lambda_handles.insert(key, handle_fn.clone());
    let caps = init_lambda_caps(ctx, captured, tag_vars, cap_this, uses_heap, cap_ly, fuel);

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

    handle_expr
}

fn lower_seq_from_handle(
    ctx: &mut LowerCtx<'_>,
    l_len: BoogieExpr,
    l_init: BoogieExpr,
) -> BoogieExpr {
    let fn_name = "Seq#FromHandle";
    if !ctx.seq_create_emitted {
        ctx.seq_create_emitted = true;
        let apply_fn = ensure_apply_decl(ctx, 1);
        let uses = vec![fn_name.to_owned()];
        let _ = &apply_fn;
        ctx.decls.push(BoogieDecl::Function {
            name: fn_name.to_owned(),
            params: vec![
                ("n_len".to_owned(), BoogieSort::Int),
                ("h".to_owned(), BoogieSort::Handle),
            ],
            ret: BoogieSort::Seq,
            body: None,
            uses: uses.clone(),
        });
        let n_var = BoogieExpr::var("n_len");
        let h_var = BoogieExpr::var("h");
        let app = BoogieExpr::app(fn_name, vec![n_var.clone(), h_var.clone()]);
        let qvars = vec![
            ("n_len".to_owned(), BoogieSort::Int),
            ("h".to_owned(), BoogieSort::Handle),
        ];
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                qvars.clone(),
                vec![vec![BoogieExpr::app("Seq#Length", vec![app.clone()])]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), n_var.clone()),
                    BoogieExpr::eq(
                        BoogieExpr::app("Seq#Length", vec![app.clone()]),
                        n_var.clone(),
                    ),
                ),
            ),
            uses: uses.clone(),
        });
        let iv = BoogieExpr::var("idx_i");
        let seq_idx = BoogieExpr::app("Seq#Index", vec![app, iv.clone()]);
        let elem = BoogieExpr::app(
            apply_fn,
            vec![h_var, BoogieExpr::app("Box_Int", vec![iv.clone()])],
        );
        let mut iqvars = qvars;
        iqvars.push(("idx_i".to_owned(), BoogieSort::Int));
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                iqvars,
                vec![vec![seq_idx.clone()]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), iv.clone()),
                        BoogieExpr::bin(BBinOp::Lt, iv, n_var),
                    ),
                    BoogieExpr::eq(seq_idx, elem),
                ),
            ),
            uses,
        });
    }
    BoogieExpr::app(fn_name, vec![l_len, l_init])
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
    let len_var = BoogieExpr::var("n_len");
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars.clone(),
            vec![vec![BoogieExpr::app("Seq#Length", vec![app.clone()])]],
            None,
            BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), len_var.clone()),
                BoogieExpr::eq(
                    BoogieExpr::app("Seq#Length", vec![app.clone()]),
                    len_var.clone(),
                ),
            ),
        ),
        uses: uses.clone(),
    });

    let iv = BoogieExpr::var("idx_i");
    axiom_env.insert(param_id, iv.clone());
    let elem_val = lower_expr(ctx, body, axiom_env, canon_fuel);
    let boxed_val = ctx.box_expr(elem_val, &body.ty);
    let mut iqvars = qvars;
    iqvars.push(("idx_i".to_owned(), BoogieSort::Int));
    let seq_idx = BoogieExpr::app("Seq#Index", vec![app, iv.clone()]);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            iqvars,
            vec![vec![seq_idx.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), iv.clone()),
                    BoogieExpr::bin(BBinOp::Lt, iv, len_var),
                ),
                BoogieExpr::eq(seq_idx, boxed_val),
            ),
        ),
        uses,
    });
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
        Some(fuel.unwrap_or_else(|| {
            BoogieExpr::app(
                "$LS",
                vec![BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")])],
            )
        }))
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
        return lower_seq_from_handle(ctx, l_len, l_init);
    };
    if params.len() != 1 {
        let l_init = lower_expr(ctx, init, env, fuel);
        return lower_seq_from_handle(ctx, l_len, l_init);
    }
    let p = &params[0];
    let bound = HashSet::from([p.id]);
    let mut captured = BTreeMap::new();
    collect_free_env_refs(body, &bound, env, &mut captured);

    let cap_this = ctx.cur_this.is_some() && expr_mentions_this(body);
    let uses_heap = expr_mentions_heap(body, &ctx.heap_funcs);
    let cap_ly = fuel
        .as_ref()
        .is_some_and(|f| boogie_expr_mentions_var(f, "$ly"));
    let cap_ids: Vec<LocalId> = captured.keys().copied().collect();
    let key = (init.span, cap_ids, cap_this, uses_heap, cap_ly);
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
        return BoogieExpr::app(existing, fargs);
    }

    let fn_name = ctx.fresh_var("SeqGen");
    if ctx.active_type_param_tags.is_empty() {
        ctx.seq_gen_handles.insert(key, fn_name.clone());
    }
    let mut caps = setup_seq_gen_caps(ctx, l_len, captured, cap_this, uses_heap, cap_ly, fuel);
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

    BoogieExpr::app(fn_name, caps.fargs)
}

struct CompCapsState {
    fparams: Vec<(String, BoogieSort)>,
    fargs: Vec<BoogieExpr>,
    qvars: Vec<(String, BoogieSort)>,
    axiom_env: HashMap<LocalId, BoogieExpr>,
    prev_this: Option<BoogieExpr>,
    prev_heap: Option<BoogieExpr>,
    prev_old_heap: Option<BoogieExpr>,
    prev_label_heaps: Vec<(String, String)>,
    prev_heap_in_scope: bool,
}

#[allow(clippy::too_many_lines)]
fn setup_comp_caps(
    ctx: &mut LowerCtx<'_>,
    binders: &[VarDeclHir],
    exprs: [Option<&TypedExpr>; 3],
    captured: BTreeMap<LocalId, (BoogieExpr, Ty)>,
    fuel: Option<&BoogieExpr>,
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
    for tname in active_type_tag_vars(ctx) {
        fparams.push((tname.clone(), BoogieSort::Int));
        qvars.push((tname.clone(), BoogieSort::Int));
        fargs.push(BoogieExpr::var(tname));
    }
    let cap_this = ctx.cur_this.is_some() && exprs.into_iter().flatten().any(expr_mentions_this);
    let uses_heap = exprs
        .into_iter()
        .flatten()
        .any(|e| expr_mentions_heap(e, &ctx.heap_funcs))
        || (ctx.heap_in_scope
            && binders.iter().any(|b| {
                ctx.binder_alloc_constraint(&BoogieExpr::var("$x"), &b.ty, &ctx.cur_heap)
                    .is_some()
            }));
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
    let uses_old_heap = uses_heap
        && exprs.into_iter().flatten().any(|e| {
            expr_any(e, &mut |sub| {
                matches!(
                    sub.kind,
                    TypedExprKind::Old { .. }
                        | TypedExprKind::Fresh { .. }
                        | TypedExprKind::Unchanged { .. }
                )
            })
        });
    let prev_old_heap = if uses_old_heap {
        fparams.push(("$cap_old_heap".to_owned(), BoogieSort::Heap));
        qvars.push(("$cap_old_heap".to_owned(), BoogieSort::Heap));
        fargs.push(ctx.old_heap.clone());
        Some(std::mem::replace(
            &mut ctx.old_heap,
            BoogieExpr::var("$cap_old_heap"),
        ))
    } else {
        None
    };
    let mut referenced_labels: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();
    for e in exprs.into_iter().flatten() {
        expr_any(e, &mut |sub| {
            match &sub.kind {
                TypedExprKind::Old {
                    at_label: Some(l), ..
                }
                | TypedExprKind::Fresh {
                    at_label: Some(l), ..
                }
                | TypedExprKind::Unchanged {
                    at_label: Some(l), ..
                } => {
                    referenced_labels.insert(l.clone());
                }
                _ => {}
            }
            false
        });
    }
    let mut prev_label_heaps = Vec::new();
    for lbl in referenced_labels {
        if let Some(prev_var) = ctx.label_heaps.get(&lbl).cloned() {
            let cap_name = format!("$cap_lbl_{lbl}");
            fparams.push((cap_name.clone(), BoogieSort::Heap));
            qvars.push((cap_name.clone(), BoogieSort::Heap));
            fargs.push(BoogieExpr::var(&prev_var));
            ctx.label_heaps.insert(lbl.clone(), cap_name);
            prev_label_heaps.push((lbl, prev_var));
        }
    }
    let prev_heap_in_scope = ctx.heap_in_scope;
    ctx.heap_in_scope = uses_heap;
    if fuel.is_some_and(|f| boogie_expr_mentions_var(f, "$ly")) {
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
        prev_old_heap,
        prev_label_heaps,
        prev_heap_in_scope,
    }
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
    let fn_name = ctx.fresh_var("Comp");
    let ret_sort = match kind {
        CompKind::Set | CompKind::Iset => BoogieSort::Set,
        CompKind::Map | CompKind::Imap => BoogieSort::Map,
    };
    let bound: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
    let mut captured = BTreeMap::new();
    for e in [range, term, map_val].into_iter().flatten() {
        collect_free_env_refs(e, &bound, env, &mut captured);
    }
    let caps = setup_comp_caps(
        ctx,
        binders,
        [range, term, map_val],
        captured,
        fuel.as_ref(),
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
    if let Some(poh) = caps.prev_old_heap {
        ctx.old_heap = poh;
    }
    for (lbl, prev_var) in caps.prev_label_heaps {
        ctx.label_heaps.insert(lbl, prev_var);
    }
    ctx.heap_in_scope = caps.prev_heap_in_scope;

    if caps.fargs.is_empty() {
        BoogieExpr::var(fn_name)
    } else {
        BoogieExpr::app(fn_name, caps.fargs)
    }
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
        BoogieExpr::app(
            fn_name,
            qvars.iter().map(|(n, _)| BoogieExpr::var(n)).collect(),
        )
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
    let is_map_uses = base_uses.to_vec();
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
        uses: is_map_uses,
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
        aq_x.push(("cx".to_owned(), cx_sort));
        let mut fwd_trigs = vec![vec![mem_bt.clone()]];
        collect_comp_fn_triggers(&cond, "cx", &mut fwd_trigs);
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(aq_x, fwd_trigs, None, BoogieExpr::implies(cond, mem_bt)),
            uses: set_uses,
        });
    } else {
        let mem = BoogieExpr::Select(Box::new(coll_expr.clone()), Box::new(BoogieExpr::var("cx")));
        let mut aq = qvars.to_vec();
        aq.push(("cx".to_owned(), BoogieSort::Box));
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
        BoogieExpr::Quant { vars, body, .. } => {
            !vars.iter().any(|(v, _)| v == name) && boogie_expr_mentions_var(body, name)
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

#[allow(clippy::too_many_arguments)]
fn wf_lambda<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    _expr: &TypedExpr,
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
    let mut qvars = Vec::with_capacity(params.len());
    let mut type_guards = Vec::new();
    for p in params {
        let pname = format!("wlam_{}", p.id.0);
        let bsort = ctx.sort_of_ty(&p.ty);
        let bv = BoogieExpr::var(&pname);
        if let Some(tc) = ctx.type_constraint(&bv, &p.ty) {
            type_guards.push(tc);
        }
        q_env.insert(p.id, bv);
        qvars.push((pname, bsort));
    }
    let mut inner_obs = Vec::new();
    for rd in reads {
        wf_expr_inner(ctx, rd, &q_env, current_fn, fuel, &mut inner_obs);
    }
    let prev_frames = ctx.cur_reads_frames.clone();
    if reads_star {
        ctx.cur_reads_frames = None;
    } else {
        let frames = reads
            .iter()
            .map(|r| {
                let fty = match &r.kind {
                    TypedExprKind::MemLoc {
                        receiver: Some(rec),
                        ..
                    } => rec.ty.clone(),
                    TypedExprKind::MemLoc { receiver: None, .. } => Ty::Object { nullable: false },
                    _ => r.ty.clone(),
                };
                (lower_expr(ctx, r, &q_env, fuel.cloned()), fty)
            })
            .collect();
        ctx.cur_reads_frames = Some(frames);
    }
    let mut req_guard: Option<BoogieExpr> = None;
    for req in requires {
        let mut r_obs = Vec::new();
        wf_expr_inner(ctx, req, &q_env, current_fn, fuel, &mut r_obs);
        for item in r_obs {
            inner_obs.push(item.map_expr(|g| {
                if let Some(rg) = &req_guard {
                    BoogieExpr::implies(rg.clone(), g)
                } else {
                    g
                }
            }));
        }
        let cond = lower_expr(ctx, req, &q_env, fuel.cloned());
        req_guard = Some(match req_guard {
            Some(prev) => BoogieExpr::and(prev, cond),
            None => cond,
        });
    }
    let mut body_obs = Vec::new();
    wf_expr_inner(ctx, body, &q_env, current_fn, fuel, &mut body_obs);
    ctx.cur_reads_frames = prev_frames;
    for item in body_obs {
        inner_obs.push(item.map_expr(|g| {
            if let Some(rg) = &req_guard {
                BoogieExpr::implies(rg.clone(), g)
            } else {
                g
            }
        }));
    }
    let tg = type_guards.into_iter().reduce(BoogieExpr::and);
    for item in inner_obs {
        out.push(item.map_expr(|g| {
            let guarded = if let Some(t) = &tg {
                BoogieExpr::implies(t.clone(), g)
            } else {
                g
            };
            if qvars.is_empty() {
                guarded
            } else {
                BoogieExpr::forall(qvars.clone(), Vec::new(), None, guarded)
            }
        }));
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
        ctx.cur_this.is_some() && (rhs.iter().any(expr_mentions_this) || expr_mentions_this(body));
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
    if fuel
        .as_ref()
        .is_some_and(|f| boogie_expr_mentions_var(f, "$ly"))
    {
        qvars.push(("$ly".to_owned(), BoogieSort::LayerType));
        fargs.push(BoogieExpr::var("$ly"));
    }

    let sk_names: Vec<String> = (0..vars.len()).map(|_| ctx.fresh_var("LetST")).collect();
    let ax_uses = sk_names.clone();

    let mut sk_calls = Vec::with_capacity(vars.len());
    let mut caller_calls = Vec::with_capacity(vars.len());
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
            sk_calls.push(BoogieExpr::app(
                sk_name,
                qvars.iter().map(|(n, _)| BoogieExpr::var(n)).collect(),
            ));
            caller_calls.push(BoogieExpr::app(sk_name, fargs.clone()));
        }
    }

    let prev_heap_in_scope = ctx.heap_in_scope;
    ctx.heap_in_scope = uses_heap;
    if let Some(pred) = rhs.first() {
        emit_let_such_that_axiom(
            ctx,
            vars,
            pred,
            &cap_env,
            &sk_calls,
            qvars,
            ax_uses,
            fuel.as_ref(),
        );
    }
    ctx.heap_in_scope = prev_heap_in_scope;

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
    let mut st_vars = Vec::with_capacity(vars.len());
    let mut axiom_env = cap_env.clone();
    let mut skolem_env = cap_env.clone();
    for (v, sk_call) in vars.iter().zip(sk_calls.iter()) {
        let st_name = format!("$st_{}", v.id.0);
        st_vars.push((st_name.clone(), ctx.sort_of_ty(&v.ty)));
        axiom_env.insert(v.id, BoogieExpr::var(st_name));
        skolem_env.insert(v.id, sk_call.clone());
    }
    let mut ex_body = lower_expr(ctx, pred, &axiom_env, fuel.cloned());
    let mut sk_fact = lower_expr(ctx, pred, &skolem_env, fuel.cloned());
    for (v, ((st_name, _), sk_call)) in vars.iter().zip(st_vars.iter().zip(sk_calls.iter())) {
        if let Some(tc) = ctx.type_constraint(&BoogieExpr::var(st_name), &v.ty) {
            ex_body = BoogieExpr::and(tc, ex_body);
        }
        if let Some(tc) = ctx.type_constraint(sk_call, &v.ty) {
            sk_fact = BoogieExpr::and(tc, sk_fact);
        }
    }
    let ex_pred =
        build_exists_with_witness_candidates(ctx, vars, pred, cap_env, st_vars, ex_body, fuel);
    let imp = BoogieExpr::implies(ex_pred, sk_fact);
    let ax_expr = if qvars.is_empty() {
        imp
    } else {
        let triggers: Vec<Vec<BoogieExpr>> = sk_calls.iter().cloned().map(|c| vec![c]).collect();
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
    if out.len() >= 6 {
        return;
    }
    let left_is_var = matches!(&left.kind, TypedExprKind::Local(id, _) if *id == var.id);
    let right_is_var = matches!(&right.kind, TypedExprKind::Local(id, _) if *id == var.id);
    if !(left_is_var ^ right_is_var) {
        return;
    }
    let other = if left_is_var { right } else { left };
    if expr_mentions_local(other, var.id) {
        return;
    }
    let lo = lower_expr(ctx, other, env, fuel.cloned());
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
        BinOp::In if left_is_var && matches!(other.ty.unwrap_subset_base(), Ty::Seq(_)) => {
            out.push(ctx.unbox_expr(
                BoogieExpr::app("Seq#Index", vec![lo, BoogieExpr::int(0)]),
                &var.ty,
            ));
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
    if out.len() >= 6 {
        return;
    }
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
        _ => {}
    }
    out.truncate(6);
    out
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
    let mut disj = if qvars.is_empty() {
        exists_body
    } else {
        BoogieExpr::Quant {
            is_forall: false,
            vars: qvars,
            triggers: Vec::new(),
            weight: None,
            body: Box::new(exists_body),
        }
    };
    if vars.len() == 1 {
        let var = &vars[0];
        let cands = collect_such_that_candidates(ctx, var, pred, base_env, fuel);
        for c in cands.into_iter().rev() {
            let mut cand_env = base_env.clone();
            cand_env.insert(var.id, c.clone());
            let pred_c = lower_expr(ctx, pred, &cand_env, fuel.cloned());
            let cand_check = match ctx.type_constraint(&c, &var.ty) {
                Some(tc) => BoogieExpr::and(tc, pred_c),
                None => pred_c,
            };
            disj = BoogieExpr::or(cand_check, disj);
        }
    }
    disj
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
        | TypedExprKind::FieldRead { receiver: e, .. }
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
        | TypedExprKind::CharLit(_, _)
        | TypedExprKind::StringLit(_, _)
        | TypedExprKind::ConstRef(_, _, _)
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
        | TypedStmtKind::Yield(_)
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Reveal { .. }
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
        TypedStmtKind::Print(es) | TypedStmtKind::Yield(es) => {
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

fn is_int_lit_expr(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::IntLit(_) => true,
        BoogieExpr::Unary(BUnOp::Neg, inner) => matches!(inner.as_ref(), BoogieExpr::IntLit(_)),
        _ => false,
    }
}

fn lower_int_mul(lhs: BoogieExpr, rhs: BoogieExpr, in_lit_unroll: bool) -> BoogieExpr {
    if in_lit_unroll || is_int_lit_expr(&lhs) || is_int_lit_expr(&rhs) {
        BoogieExpr::bin(BBinOp::Mul, lhs, rhs)
    } else {
        BoogieExpr::app("Mul", vec![lhs, rhs])
    }
}

fn lower_int_div(lhs: BoogieExpr, rhs: BoogieExpr, in_lit_unroll: bool) -> BoogieExpr {
    if in_lit_unroll || is_int_lit_expr(&rhs) {
        BoogieExpr::bin(BBinOp::Div, lhs, rhs)
    } else {
        BoogieExpr::app("Div", vec![lhs, rhs])
    }
}

fn lower_int_mod(lhs: BoogieExpr, rhs: BoogieExpr, in_lit_unroll: bool) -> BoogieExpr {
    if in_lit_unroll || is_int_lit_expr(&rhs) {
        BoogieExpr::bin(BBinOp::Mod, lhs, rhs)
    } else {
        BoogieExpr::app("Mod", vec![lhs, rhs])
    }
}

fn unwrap_lit_int(mut expr: BoogieExpr) -> BoogieExpr {
    if let BoogieExpr::App(ref name, ref mut args) = expr
        && name == "LitInt"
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

#[derive(Debug, Clone)]
pub enum WfItem {
    Assert(Span, String, BoogieExpr),
    Assume(BoogieExpr),
}

impl WfItem {
    pub(super) fn map_expr(self, f: impl FnOnce(BoogieExpr) -> BoogieExpr) -> Self {
        match self {
            Self::Assert(sp, msg, g) => Self::Assert(sp, msg, f(g)),
            Self::Assume(g) => Self::Assume(f(g)),
        }
    }
}

pub fn emit_wf_cmds(
    ctx: &mut LowerCtx<'_>,
    items: Vec<WfItem>,
    out: &mut Vec<crate::ir::ast::BoogieCmd>,
) {
    for item in items {
        match item {
            WfItem::Assert(sp, msg, g) => {
                let meta = ctx.alloc_assert(sp, None, msg, "well-formedness");
                out.push(crate::ir::ast::BoogieCmd::Assert(meta, g));
            }
            WfItem::Assume(g) => out.push(crate::ir::ast::BoogieCmd::Assume(g)),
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
    for a in args {
        wf_expr_inner(ctx, a, env, current_fn, fuel, out);
    }
    let Some(callee) = ctx.methods_by_id.get(&method).copied().cloned() else {
        return;
    };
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
    for (p, a) in callee.params.iter().zip(args.iter()) {
        let la = lower_expr(ctx, a, env, None);
        c_env.insert(p.id, ctx.coerce_to_expected_sort(la, &a.ty, &p.ty));
    }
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
    for (tp_id, tag, arg) in bound_tp_tags {
        ctx.active_type_param_tags.insert(tp_id, tag);
        ctx.active_type_param_tys.insert(tp_id, arg);
    }
    for req in &callee.requires {
        let cond = lower_expr(ctx, &req.expr, &c_env, fuel.cloned());
        out.push(WfItem::Assert(
            stmt_span,
            "a precondition for this call could not be proved".to_owned(),
            cond,
        ));
    }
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

pub(super) fn fold_isolated_wf_items(items: Vec<WfItem>, out: &mut Vec<WfItem>) {
    let mut guard: Option<BoogieExpr> = None;
    for item in items {
        match item {
            WfItem::Assume(a) => {
                guard = Some(match guard {
                    Some(prev) => BoogieExpr::and(prev, a),
                    None => a,
                });
            }
            WfItem::Assert(sp, msg, g) => {
                let guarded = match &guard {
                    Some(p) => BoogieExpr::implies(p.clone(), g),
                    None => g,
                };
                out.push(WfItem::Assert(sp, msg, guarded));
            }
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
    let mut qvars = Vec::with_capacity(vars.len());
    let mut var_tcs = Vec::new();
    for v in vars {
        let vname = format!("wst_st_{}", v.id.0);
        let bv = BoogieExpr::var(&vname);
        if let Some(tc) = ctx.type_constraint(&bv, &v.ty) {
            var_tcs.push(tc);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&bv, &v.ty, &ctx.cur_heap)
        {
            var_tcs.push(ac);
        }
        qvars.push((vname, ctx.sort_of_ty(&v.ty)));
        q_env.insert(v.id, bv);
    }
    let mut pred_obs = Vec::new();
    wf_expr_inner(ctx, pred, &q_env, current_fn, fuel, &mut pred_obs);
    let mut folded_pred = Vec::new();
    fold_isolated_wf_items(pred_obs, &mut folded_pred);
    let type_guard = var_tcs.into_iter().reduce(BoogieExpr::and);
    for item in folded_pred {
        let vars_q = qvars.clone();
        let tg = type_guard.clone();
        out.push(item.map_expr(|g| {
            let body_g = match tg {
                Some(t) => BoogieExpr::implies(t, g),
                None => g,
            };
            if vars_q.is_empty() {
                body_g
            } else {
                BoogieExpr::forall(vars_q, Vec::new(), None, body_g)
            }
        }));
    }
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
            "cannot establish the existence of LHS values that satisfy the such-that predicate"
                .to_owned(),
            ex_assert,
        ));
    }
    for v in vars {
        let c = ctx.fresh_var("wf_st");
        let sort = ctx.sort_of_ty(&v.ty);
        ctx.decls.push(BoogieDecl::Const {
            name: c.clone(),
            sort,
            unique: false,
            uses: vec![c.clone()],
        });
        let cv = BoogieExpr::var(c);
        if let Some(tc) = ctx.type_constraint(&cv, &v.ty) {
            out.push(WfItem::Assume(tc));
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&cv, &v.ty, &ctx.cur_heap)
        {
            out.push(WfItem::Assume(ac));
        }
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
                let c = ctx.fresh_var("wf_var");
                let sort = ctx.sort_of_ty(&v.ty);
                ctx.decls.push(BoogieDecl::Const {
                    name: c.clone(),
                    sort,
                    unique: false,
                    uses: vec![c.clone()],
                });
                let cv = BoogieExpr::var(c);
                if let Some(tc) = ctx.type_constraint(&cv, &v.ty) {
                    out.push(WfItem::Assume(tc));
                }
                if ctx.heap_in_scope
                    && let Some(ac) = ctx.binder_alloc_constraint(&cv, &v.ty, &ctx.cur_heap)
                {
                    out.push(WfItem::Assume(ac));
                }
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
    for s in stmts {
        wf_stmt_in_expr(ctx, s, &mut b_env, current_fn, fuel, &mut items);
    }
    let mut asserts = Vec::new();
    fold_isolated_wf_items(items, &mut asserts);
    for item in asserts {
        out.push(match guard {
            Some(g_cond) => item.map_expr(|g| BoogieExpr::implies(g_cond.clone(), g)),
            None => item,
        });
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
            TypedAssignLhs::Field { receiver, .. } => {
                wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
                let lr = lower_expr(ctx, receiver, env, fuel.cloned());
                out.push(WfItem::Assert(
                    receiver.span,
                    "target object might be null".to_owned(),
                    BoogieExpr::neq(lr, BoogieExpr::var("null")),
                ));
            }
            TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
                for i in indices {
                    wf_expr_inner(ctx, i, env, current_fn, fuel, out);
                }
                let lr = lower_expr(ctx, receiver, env, fuel.cloned());
                out.push(WfItem::Assert(
                    receiver.span,
                    "target object might be null".to_owned(),
                    BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
                ));
                if let Ty::Array { dims, .. } = receiver.ty.unwrap_subset_base() {
                    for (d, idx_e) in indices.iter().enumerate() {
                        let li = lower_expr(ctx, idx_e, env, fuel.cloned());
                        let len = BoogieExpr::app(array_dim_length_fn(*dims, d), vec![lr.clone()]);
                        out.push(WfItem::Assert(
                            idx_e.span,
                            "index out of range".to_owned(),
                            BoogieExpr::and(
                                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), li.clone()),
                                BoogieExpr::bin(BBinOp::Lt, li, len),
                            ),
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

#[allow(clippy::too_many_arguments)]
fn wf_stmt_in_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    stmt: &TypedStmt,
    env: &mut HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    match &stmt.kind {
        TypedStmtKind::Assert { expr: e, .. } => {
            wf_expr_inner(ctx, e, env, current_fn, fuel, out);
            let assert_lc = lower_assert_expr(ctx, e, env, None);
            let assume_lc = lower_expr(ctx, e, env, None);
            out.push(WfItem::Assert(
                e.span,
                "assertion might not hold".to_owned(),
                assert_lc,
            ));
            out.push(WfItem::Assume(assume_lc));
        }
        TypedStmtKind::AssumeWf { expr: e } => {
            let mut obs = Vec::new();
            wf_expr_inner(ctx, e, env, current_fn, fuel, &mut obs);
            for item in obs {
                match item {
                    WfItem::Assert(_, _, g) | WfItem::Assume(g) => {
                        out.push(WfItem::Assume(g));
                    }
                }
            }
        }
        TypedStmtKind::Assume { expr: e, assume_wf } => {
            if *assume_wf {
                let mut obs = Vec::new();
                wf_expr_inner(ctx, e, env, current_fn, fuel, &mut obs);
                for item in obs {
                    match item {
                        WfItem::Assert(_, _, g) | WfItem::Assume(g) => {
                            out.push(WfItem::Assume(g));
                        }
                    }
                }
            } else {
                wf_expr_inner(ctx, e, env, current_fn, fuel, out);
            }
            out.push(WfItem::Assume(lower_expr(ctx, e, env, fuel.cloned())));
        }
        TypedStmtKind::Expect { expr: e, .. } => {
            wf_expr_inner(ctx, e, env, current_fn, fuel, out);
        }
        TypedStmtKind::Block(stmts) | TypedStmtKind::Opaque { body: stmts, .. } => {
            let mut block_env = env.clone();
            for s in stmts {
                wf_stmt_in_expr(ctx, s, &mut block_env, current_fn, fuel, out);
            }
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
        TypedStmtKind::If { .. }
        | TypedStmtKind::MethodCall { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::IfCase { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Print(_)
        | TypedStmtKind::Yield(_)
        | TypedStmtKind::Match { .. }
        | TypedStmtKind::While { .. }
        | TypedStmtKind::For { .. }
        | TypedStmtKind::Forall { .. }
        | TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {
            wf_stmt_ctrl_in_expr(ctx, stmt, env, current_fn, fuel, out);
        }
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
                    for s in hint_blk {
                        wf_stmt_in_expr(ctx, s, &mut hint_env, current_fn, fuel, out);
                    }
                }
                wf_expr_inner(ctx, &line.expr, env, current_fn, fuel, out);
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            wf_expr_inner(ctx, scrutinee, env, current_fn, fuel, out);
            for c in cases {
                let mut c_env = env.clone();
                wf_bind_pat_locals(ctx, &c.pattern, &mut c_env, out);
                for s in &c.body {
                    wf_stmt_in_expr(ctx, s, &mut c_env, current_fn, fuel, out);
                }
            }
        }
        _ => {}
    }
}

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
            wf_branch_stmts_in_expr(
                ctx,
                then_branch,
                env,
                current_fn,
                fuel,
                cond_expr.as_ref(),
                out,
            );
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
        }
        TypedStmtKind::MethodCall {
            method,
            type_args,
            receiver,
            args,
            ..
        } => wf_method_call_in_expr(
            ctx,
            stmt.span,
            *method,
            type_args,
            receiver.as_ref(),
            args,
            env,
            current_fn,
            fuel,
            out,
        ),
        TypedStmtKind::Reveal { targets, labels } => {
            for tid in targets {
                if let Some(f) = ctx.functions_by_id.get(tid)
                    && ctx.fn_is_reveal_guarded(f)
                {
                    out.push(WfItem::Assume(BoogieExpr::var(format!(
                        "reveal_{}",
                        f.boogie_name
                    ))));
                } else if let Some(c) = ctx.consts_by_id.get(tid)
                    && ctx.const_is_reveal_guarded(c)
                {
                    out.push(WfItem::Assume(BoogieExpr::var(format!(
                        "reveal_{}",
                        crate::lower::const_boogie_name(c)
                    ))));
                }
            }
            for lbl in labels {
                out.push(WfItem::Assume(BoogieExpr::var(format!(
                    "$reveal_lbl_{lbl}"
                ))));
            }
        }
        TypedStmtKind::Calc { .. } | TypedStmtKind::Match { .. } => {
            wf_calc_or_match_in_expr(ctx, stmt, env, current_fn, fuel, out);
        }
        TypedStmtKind::IfCase { cases } => {
            for (guard, body, _) in cases {
                wf_expr_inner(ctx, guard, env, current_fn, fuel, out);
                let g_boogie = lower_expr(ctx, guard, env, fuel.cloned());
                wf_branch_stmts_in_expr(ctx, body, env, current_fn, fuel, Some(&g_boogie), out);
            }
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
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
            let c = ctx.fresh_var("wpat");
            let sort = ctx.sort_of_ty(&v.ty);
            ctx.decls.push(BoogieDecl::Const {
                name: c.clone(),
                sort,
                unique: false,
                uses: vec![c.clone()],
            });
            let cv = BoogieExpr::var(c);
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

fn is_const_field(ctx: &LowerCtx<'_>, owner: Option<DefId>, rec_ty: &Ty, field: &str) -> bool {
    let start_id = owner.or_else(|| match rec_ty.unwrap_newtype_and_subset_base() {
        Ty::Class { id, .. } | Ty::Trait { id, .. } => Some(*id),
        _ => None,
    });
    let Some(start) = start_id else {
        return false;
    };
    let mut visited = HashSet::new();
    let mut stack = vec![start];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let (consts, extends): (&[DefId], &[Ty]) = ctx.classes_by_id.get(&cur).map_or_else(
            || {
                ctx.traits_by_id
                    .get(&cur)
                    .map_or((&[][..], &[][..]), |t| (&t.consts, &t.extends))
            },
            |c| (&c.consts, &c.extends),
        );
        if consts.iter().any(|cid| {
            ctx.prog
                .program
                .consts
                .iter()
                .any(|k| k.id == *cid && k.name == field)
        }) {
            return true;
        }
        for ext in extends {
            if let Ty::Trait { id, .. } = ext.unwrap_newtype_and_subset_base() {
                stack.push(*id);
            }
        }
    }
    false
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
        BinOp::And | BinOp::Implies => {
            wf_expr_inner(ctx, left, env, current_fn, fuel, out);
            let l_guard = lower_expr(ctx, left, env, None);
            let mut r_obs = Vec::new();
            wf_expr_inner(ctx, right, env, current_fn, fuel, &mut r_obs);
            for item in r_obs {
                out.push(item.map_expr(|g| BoogieExpr::implies(l_guard.clone(), g)));
            }
        }
        BinOp::Or => {
            wf_expr_inner(ctx, left, env, current_fn, fuel, out);
            let l_guard = BoogieExpr::not(lower_expr(ctx, left, env, None));
            let mut r_obs = Vec::new();
            wf_expr_inner(ctx, right, env, current_fn, fuel, &mut r_obs);
            for item in r_obs {
                out.push(item.map_expr(|g| BoogieExpr::implies(l_guard.clone(), g)));
            }
        }
        BinOp::Explies => {
            wf_expr_inner(ctx, right, env, current_fn, fuel, out);
            let r_guard = lower_expr(ctx, right, env, None);
            let mut l_obs = Vec::new();
            wf_expr_inner(ctx, left, env, current_fn, fuel, &mut l_obs);
            for item in l_obs {
                out.push(item.map_expr(|g| BoogieExpr::implies(r_guard.clone(), g)));
            }
        }
        _ => {
            wf_expr_inner(ctx, left, env, current_fn, fuel, out);
            wf_expr_inner(ctx, right, env, current_fn, fuel, out);
            let base_lty = left.ty.unwrap_newtype_and_subset_base();
            if matches!(op, BinOp::Div | BinOp::Mod) {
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
            } else if matches!(op, BinOp::BvRotateLeft | BinOp::BvRotateRight)
                && let Ty::BitVec(w) = base_lty
            {
                let lr = lower_expr(ctx, right, env, None);
                let rhs_base = right.ty.unwrap_newtype_and_subset_base();
                match rhs_base {
                    Ty::BitVec(rw) if *rw > 0 => {
                        out.push(WfItem::Assert(
                            sp,
                            format!("rotate amount might exceed bit-vector width {w}"),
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
                            "shift amount must be non-negative".to_owned(),
                            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), lr.clone()),
                        ));
                        out.push(WfItem::Assert(
                            sp,
                            format!("rotate amount might exceed bit-vector width {w}"),
                            BoogieExpr::bin(BBinOp::Le, lr, BoogieExpr::int(i64::from(*w))),
                        ));
                    }
                }
            } else if matches!(op, BinOp::Eq | BinOp::Neq)
                && !ctx.in_ghost_wf
                && let Ty::Datatype { id, .. } = base_lty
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
            {
                let le = lower_expr(ctx, expr, env, fuel.cloned());
                if let Some(tc) = ctx.type_constraint(&le, &expr.ty) {
                    out.push(WfItem::Assert(
                        sp,
                        format!(
                            "result of operation might violate constraint for '{}'",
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
    let range = range.as_deref();
    let mut q_env = env.clone();
    let mut qvars = Vec::with_capacity(binders.len());
    let mut type_guards = Vec::new();
    for b in binders {
        let bname = format!("wq_{}", b.id.0);
        let bsort = ctx.sort_of_ty(&b.ty);
        let bv = BoogieExpr::var(&bname);
        if let Some(tc) = ctx.type_constraint(&bv, &b.ty) {
            type_guards.push(tc);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&bv, &b.ty, &ctx.cur_heap)
        {
            type_guards.push(ac);
        }
        q_env.insert(b.id, bv);
        qvars.push((bname, bsort));
    }
    let mut inner_obs = Vec::new();
    if let Some(r) = range {
        wf_expr_inner(ctx, r, &q_env, current_fn, fuel, &mut inner_obs);
    }
    let range_guard = range.map(|r| lower_expr(ctx, r, &q_env, None));
    let mut body_obs = Vec::new();
    wf_expr_inner(ctx, body, &q_env, current_fn, fuel, &mut body_obs);
    for item in body_obs {
        inner_obs.push(item.map_expr(|g| {
            if let Some(rg) = &range_guard {
                BoogieExpr::implies(rg.clone(), g)
            } else {
                g
            }
        }));
    }
    let mut folded_obs = Vec::new();
    fold_isolated_wf_items(inner_obs, &mut folded_obs);
    let tg = type_guards.into_iter().reduce(BoogieExpr::and);
    for item in folded_obs {
        out.push(item.map_expr(|g| {
            let guarded = if let Some(t) = &tg {
                BoogieExpr::implies(t.clone(), g)
            } else {
                g
            };
            if qvars.is_empty() {
                guarded
            } else {
                BoogieExpr::forall(qvars.clone(), Vec::new(), None, guarded)
            }
        }));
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
    let mut qvars2 = Vec::with_capacity(vars.len());
    let mut var_tcs2 = Vec::new();
    for v in vars {
        let vname2 = format!("wst2_{}", v.id.0);
        let bv2 = BoogieExpr::var(&vname2);
        if let Some(tc) = ctx.type_constraint(&bv2, &v.ty) {
            var_tcs2.push(tc);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&bv2, &v.ty, &ctx.cur_heap)
        {
            var_tcs2.push(ac);
        }
        qvars2.push((vname2, ctx.sort_of_ty(&v.ty)));
        q_env2.insert(v.id, bv2);
    }
    let lp2 = lower_expr(ctx, pred, &q_env2, None);
    let exists_body2 = match var_tcs2.into_iter().reduce(BoogieExpr::and) {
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
    let mut qvars = Vec::with_capacity(vars.len());
    let mut var_tcs = Vec::new();
    for v in vars {
        let vname = format!("wst_{}", v.id.0);
        let bv = BoogieExpr::var(&vname);
        if let Some(tc) = ctx.type_constraint(&bv, &v.ty) {
            var_tcs.push(tc);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&bv, &v.ty, &ctx.cur_heap)
        {
            var_tcs.push(ac);
        }
        qvars.push((vname, ctx.sort_of_ty(&v.ty)));
        q_env.insert(v.id, bv);
    }
    let Some(pred) = pred else {
        wf_expr_inner(ctx, body, &q_env, current_fn, fuel, out);
        return;
    };
    let mut pred_obs = Vec::new();
    wf_expr_inner(ctx, pred, &q_env, current_fn, fuel, &mut pred_obs);
    let type_guard = var_tcs.into_iter().reduce(BoogieExpr::and);
    for item in pred_obs {
        let vars_q = qvars.clone();
        let tg = type_guard.clone();
        out.push(item.map_expr(|g| {
            let body_g = match tg {
                Some(t) => BoogieExpr::implies(t, g),
                None => g,
            };
            if vars_q.is_empty() {
                body_g
            } else {
                BoogieExpr::forall(vars_q, Vec::new(), None, body_g)
            }
        }));
    }
    let lp = lower_expr(ctx, pred, &q_env, None);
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
        "cannot establish the existence of LHS values that satisfy the such-that predicate"
            .to_owned(),
        ex_assert,
    ));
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
    for item in b_obs {
        let guard = exists_body.clone();
        let vars_q = qvars.clone();
        out.push(item.map_expr(|g| {
            let imp = BoogieExpr::implies(guard, g);
            if vars_q.is_empty() {
                imp
            } else {
                BoogieExpr::forall(vars_q, Vec::new(), None, imp)
            }
        }));
    }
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
            out.push(WfItem::Assert(
                r0.span,
                format!("value might not satisfy type '{}'", v.ty),
                BoogieExpr::Let(vec![(tup_name.clone(), lr.clone())], Box::new(tc)),
            ));
        }
        elem_binds.push((vname.clone(), unboxed));
        l_env.insert(v.id, BoogieExpr::var(vname));
    }
    let mut b_obs = Vec::new();
    wf_expr_inner(ctx, body, &l_env, current_fn, fuel, &mut b_obs);
    for item in b_obs {
        out.push(item.map_expr(|g| {
            BoogieExpr::Let(
                vec![(tup_name.clone(), lr.clone())],
                Box::new(BoogieExpr::Let(elem_binds.clone(), Box::new(g))),
            )
        }));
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
            if let Some(tc) = ctx.assert_type_constraint(&coerced, &r.ty, &v.ty) {
                out.push(WfItem::Assert(
                    r.span,
                    format!("value might not satisfy type '{}'", v.ty),
                    tc,
                ));
            }
            binds.push((vname.clone(), coerced));
            l_env.insert(v.id, BoogieExpr::var(vname));
        } else {
            let c = ctx.fresh_var("wlet_missing");
            let sort = ctx.sort_of_ty(&v.ty);
            ctx.decls.push(BoogieDecl::Const {
                name: c.clone(),
                sort,
                unique: false,
                uses: vec![c.clone()],
            });
            l_env.insert(v.id, BoogieExpr::var(c));
        }
    }
    let mut b_obs = Vec::new();
    wf_expr_inner(ctx, body, &l_env, current_fn, fuel, &mut b_obs);
    for item in b_obs {
        out.push(item.map_expr(|g| {
            if binds.is_empty() {
                g
            } else {
                BoogieExpr::Let(binds.clone(), Box::new(g))
            }
        }));
    }
}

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
    match receiver.ty.unwrap_subset_base() {
        Ty::Seq(_) => {
            if let Some(idx_e) = indices.first() {
                let li = lower_expr(ctx, idx_e, env, None);
                out.push(WfItem::Assert(
                    idx_e.span,
                    "index out of range".to_owned(),
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), li.clone()),
                        BoogieExpr::bin(BBinOp::Lt, li, BoogieExpr::app("Seq#Length", vec![lr])),
                    ),
                ));
            }
        }
        Ty::Map(k_ty, _) | Ty::IMap(k_ty, _) => {
            if let Some(idx_e) = indices.first() {
                let li = lower_expr(ctx, idx_e, env, None);
                let dom = BoogieExpr::app("Map#Domain", vec![lr]);
                out.push(WfItem::Assert(
                    idx_e.span,
                    "element may not be in domain".to_owned(),
                    BoogieExpr::Select(Box::new(dom), Box::new(ctx.box_expr(li, k_ty))),
                ));
            }
        }
        Ty::Array { dims, elem, .. } => {
            out.push(WfItem::Assert(
                receiver.span,
                "target object might be null".to_owned(),
                BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
            ));
            if ctx.in_old_wf {
                wf_ref_allocated_assert(
                    ctx,
                    receiver.span,
                    "target object might not be allocated in the old state",
                    &lr,
                    out,
                );
            }
            if let Some(frames) = ctx.cur_reads_frames.as_deref() {
                out.push(WfItem::Assert(
                    receiver.span,
                    "insufficient reads clause to read array element".to_owned(),
                    obj_in_lowered_frames(ctx, &lr, frames),
                ));
            }
            let mut all_bounds = BoogieExpr::BoolLit(true);
            for (d, idx_e) in indices.iter().enumerate() {
                let li = lower_expr(ctx, idx_e, env, None);
                let bounds_d = BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), li.clone()),
                    BoogieExpr::bin(
                        BBinOp::Lt,
                        li,
                        BoogieExpr::app(array_dim_length_fn(*dims, d), vec![lr.clone()]),
                    ),
                );
                out.push(WfItem::Assert(
                    idx_e.span,
                    "index out of range".to_owned(),
                    bounds_d.clone(),
                ));
                all_bounds = BoogieExpr::and(all_bounds, bounds_d);
            }
            let val = lower_expr(ctx, expr, env, fuel.cloned());
            if let Some(tc) = ctx.type_constraint(&val, elem) {
                out.push(WfItem::Assume(BoogieExpr::implies(
                    BoogieExpr::and(BoogieExpr::neq(lr, BoogieExpr::var("null")), all_bounds),
                    tc,
                )));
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
    let len = if matches!(receiver.ty.unwrap_subset_base(), Ty::Array { .. }) {
        out.push(WfItem::Assert(
            receiver.span,
            "target object might be null".to_owned(),
            BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
        ));
        if let Some(frames) = ctx.cur_reads_frames.as_deref() {
            out.push(WfItem::Assert(
                receiver.span,
                "insufficient reads clause to read array element".to_owned(),
                obj_in_lowered_frames(ctx, &lr, frames),
            ));
        }
        BoogieExpr::app("_System.array.Length", vec![lr])
    } else {
        BoogieExpr::app("Seq#Length", vec![lr])
    };
    if let Some(lo) = start {
        wf_expr_inner(ctx, lo, env, current_fn, fuel, out);
        let l_lo = lower_expr(ctx, lo, env, None);
        out.push(WfItem::Assert(
            lo.span,
            "lower bound out of range".to_owned(),
            BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), l_lo.clone()),
                BoogieExpr::bin(BBinOp::Le, l_lo, len.clone()),
            ),
        ));
    }
    if let Some(hi) = end {
        wf_expr_inner(ctx, hi, env, current_fn, fuel, out);
        let l_hi = lower_expr(ctx, hi, env, None);
        let base_cond = start.map_or_else(
            || BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), l_hi.clone()),
            |lo| BoogieExpr::bin(BBinOp::Le, lower_expr(ctx, lo, env, None), l_hi.clone()),
        );
        out.push(WfItem::Assert(
            hi.span,
            "upper bound out of range".to_owned(),
            BoogieExpr::and(base_cond, BoogieExpr::bin(BBinOp::Le, l_hi, len)),
        ));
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
    let valid_ctors: Vec<String> = dt
        .ctors
        .iter()
        .filter(|c| c.params.iter().any(|p| p.name == *field_name))
        .map(|c| c.name.clone())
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
        out.push(WfItem::Assert(
            expr.span,
            format!(
                "destructor '{field_name}' can only be applied to datatype values constructed by {}",
                valid_ctors.join(" or ")
            ),
            cond.clone(),
        ));
        Some(cond)
    } else {
        None
    };
    if !dt.type_params.is_empty() {
        let val = lower_expr(ctx, expr, env, fuel.cloned());
        if let Some(tc) = ctx.type_constraint(&val, &expr.ty) {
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
    let from_base = effective_cast_from_ty(inner, &li).unwrap_newtype_and_subset_base();
    match to.unwrap_newtype_and_subset_base() {
        Ty::Int => match from_base {
            Ty::Real => out.push(WfItem::Assert(
                sp,
                "value of expression (of type 'real') is not guaranteed to be an integer"
                    .to_owned(),
                BoogieExpr::eq(
                    li.clone(),
                    BoogieExpr::app(
                        "Real#FromInt",
                        vec![BoogieExpr::app("Real#Floor", vec![li])],
                    ),
                ),
            )),
            Ty::Ordinal => out.push(WfItem::Assert(
                sp,
                "value of expression (of type 'ORDINAL') is not guaranteed to be a natural number"
                    .to_owned(),
                BoogieExpr::app("ORD#IsNat", vec![li]),
            )),
            _ => {}
        },
        Ty::Ordinal => match from_base {
            Ty::Int | Ty::Nat => out.push(WfItem::Assert(
                sp,
                "value of expression (of type 'int') is not guaranteed to be non-negative"
                    .to_owned(),
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), li),
            )),
            _ => {}
        },
        Ty::Nat => match from_base {
            Ty::Real => {
                out.push(WfItem::Assert(
                    sp,
                    "value of expression (of type 'real') is not guaranteed to be of type 'nat'"
                        .to_owned(),
                    BoogieExpr::bin(
                        BBinOp::Le,
                        BoogieExpr::RealLit("0.0".to_owned()),
                        li.clone(),
                    ),
                ));
                out.push(WfItem::Assert(
                    sp,
                    "value of expression (of type 'real') is not guaranteed to be an integer"
                        .to_owned(),
                    BoogieExpr::eq(
                        li.clone(),
                        BoogieExpr::app(
                            "Real#FromInt",
                            vec![BoogieExpr::app("Real#Floor", vec![li])],
                        ),
                    ),
                ));
            }
            Ty::Ordinal => out.push(WfItem::Assert(
                sp,
                "value of expression (of type 'ORDINAL') is not guaranteed to be a natural number"
                    .to_owned(),
                BoogieExpr::app("ORD#IsNat", vec![li]),
            )),
            Ty::BitVec(_) | Ty::Char => {}
            _ => out.push(WfItem::Assert(
                sp,
                "value of expression (of type 'int') is not guaranteed to be of type 'nat'"
                    .to_owned(),
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), li),
            )),
        },
        Ty::Char if !matches!(from_base, Ty::Char) => {
            let cond = match from_base {
                Ty::BitVec(w) if *w > 32 => {
                    if ctx.opts.unicode_char {
                        let le_max = BoogieExpr::bin(
                            BBinOp::BvULe,
                            li.clone(),
                            BoogieExpr::BvLit("1114111".to_owned(), *w),
                        );
                        let in_surrogate = BoogieExpr::and(
                            BoogieExpr::bin(
                                BBinOp::BvULe,
                                BoogieExpr::BvLit("55296".to_owned(), *w),
                                li.clone(),
                            ),
                            BoogieExpr::bin(
                                BBinOp::BvULe,
                                li,
                                BoogieExpr::BvLit("57343".to_owned(), *w),
                            ),
                        );
                        BoogieExpr::and(le_max, BoogieExpr::not(in_surrogate))
                    } else {
                        BoogieExpr::bin(
                            BBinOp::BvULe,
                            li,
                            BoogieExpr::BvLit("65535".to_owned(), *w),
                        )
                    }
                }
                Ty::Real => {
                    BoogieExpr::app("char#IsChar", vec![BoogieExpr::app("Real#Floor", vec![li])])
                }
                Ty::BitVec(w) if *w > 0 => {
                    BoogieExpr::app("char#IsChar", vec![BoogieExpr::BvToInt(Box::new(li))])
                }
                _ => BoogieExpr::app("char#IsChar", vec![li]),
            };
            out.push(WfItem::Assert(
                sp,
                "result of conversion is not guaranteed to be of type 'char'".to_owned(),
                cond,
            ));
        }
        Ty::BitVec(w) => {
            if let Ty::BitVec(w_in) = from_base
                && *w_in > *w
            {
                let cond = if *w == 0 {
                    BoogieExpr::eq(li, BoogieExpr::BvLit("0".to_owned(), *w_in))
                } else {
                    BoogieExpr::bin(
                        BBinOp::BvULt,
                        li,
                        BoogieExpr::BvLit(pow2_decimal(*w), *w_in),
                    )
                };
                out.push(WfItem::Assert(
                    sp,
                    format!("value to be converted might not fit in bv{w}"),
                    cond,
                ));
            } else {
                let int_val = match from_base {
                    Ty::Int | Ty::Nat => Some(li),
                    Ty::Real => Some(BoogieExpr::app("Real#Floor", vec![li])),
                    Ty::Char => Some(BoogieExpr::app("char#ToInt", vec![li])),
                    _ => None,
                };
                if let Some(iv) = int_val {
                    let cond = if *w == 0 {
                        BoogieExpr::eq(iv, BoogieExpr::int(0))
                    } else {
                        BoogieExpr::and(
                            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), iv.clone()),
                            BoogieExpr::bin(BBinOp::Lt, iv, BoogieExpr::IntLit(pow2_decimal(*w))),
                        )
                    };
                    out.push(WfItem::Assert(
                        sp,
                        format!("value to be converted might not fit in bv{w}"),
                        cond,
                    ));
                }
            }
        }
        _ => {}
    }
    if matches!(to, Ty::Subset { .. } | Ty::Newtype { .. }) {
        let casted = lower_expr(ctx, expr, env, fuel.cloned());
        if let Some(tc) = ctx.type_constraint(&casted, to) {
            out.push(WfItem::Assert(
                sp,
                format!("conversion might not satisfy '{to}'"),
                tc,
            ));
        }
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
            BoogieExpr::app(
                "Unbox_Bool",
                vec![BoogieExpr::app(
                    "read",
                    vec![ctx.cur_heap.clone(), expr.clone(), BoogieExpr::var("alloc")],
                )],
            ),
        ),
    ));
}

#[allow(clippy::too_many_arguments)]
fn wf_function_call_receiver<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    callee: &bayleaf_resolve::FunctionHir,
    uses_heap: bool,
    receiver: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    call_args: &mut Vec<BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let lr = lower_expr(ctx, receiver, env, None);
    if uses_heap && ctx.is_ref_ty(&receiver.ty) {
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
            out.push(WfItem::Assert(
                receiver.span,
                "target object might be null".to_owned(),
                BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
            ));
            if ctx.in_old_wf {
                wf_ref_allocated_assert(
                    ctx,
                    receiver.span,
                    "target object might not be allocated in the old state",
                    &lr,
                    out,
                );
            }
        }
        wf_ref_allocated_assert(
            ctx,
            receiver.span,
            "receiver argument could not be proved to be allocated in the state in which the function is invoked",
            &lr,
            out,
        );
        if ctx.heap_in_scope && crate::lower::decls::is_twostate_fn(callee) {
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

#[allow(clippy::too_many_arguments)]
fn wf_function_call_args<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    callee: &bayleaf_resolve::FunctionHir,
    uses_heap: bool,
    args: &[TypedExpr],
    env: &HashMap<LocalId, BoogieExpr, S>,
    call_args: &mut Vec<BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    for (i, a) in args.iter().enumerate() {
        let la = lower_expr(ctx, a, env, None);
        if uses_heap && ctx.is_ref_ty(&a.ty) {
            wf_ref_allocated_assert(
                ctx,
                a.span,
                "argument could not be proved to be allocated in the state in which the function is invoked",
                &la,
                out,
            );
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
            ctx.coerce_to_expected_sort(la, &a.ty, &p.ty)
        } else {
            la
        };
        if let Some(p) = callee.params.get(i)
            && let Some(tc) = ctx.assert_type_constraint(&coerced, &a.ty, &p.ty)
        {
            out.push(WfItem::Assert(
                a.span,
                format!("argument might not satisfy parameter type '{}'", p.ty),
                tc,
            ));
        }
        call_args.push(coerced);
    }
}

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
        func,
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
    for a in args {
        wf_expr_inner(ctx, a, env, current_fn, fuel, out);
    }
    ctx.in_codatatype_ctor = was_co;

    let Some(callee) = callee else {
        return;
    };
    let mut call_args = Vec::new();
    let uses_heap = ctx.heap_funcs.contains(func);
    if uses_heap {
        if crate::lower::decls::is_twostate_fn(callee) {
            call_args.push(ctx.old_heap.clone());
        }
        call_args.push(ctx.cur_heap.clone());
    }
    for i in 0..callee.type_params.len() {
        let ta = type_args.get(i).cloned().unwrap_or(Ty::Int);
        call_args.push(ctx.type_tag_expr(&ta));
    }
    if let Some(r) = receiver
        && !callee.is_static
        && callee.this_param.is_some()
    {
        wf_function_call_receiver(ctx, callee, uses_heap, r, env, &mut call_args, out);
    }
    wf_function_call_args(ctx, callee, uses_heap, args, env, &mut call_args, out);
    if !callee.requires.is_empty() {
        let req = BoogieExpr::app(
            format!("{}#requires", callee.boogie_name),
            call_args.clone(),
        );
        out.push(WfItem::Assert(
            sp,
            "function precondition could not be proved".to_owned(),
            req,
        ));
    }
    wf_check_callee_decreases(ctx, expr, callee, was_co, current_fn, env, out);
    if !callee.type_params.is_empty() && ty_contains_type_param(&callee.return_ty) {
        let call_expr = lower_expr(ctx, expr, env, fuel.cloned());
        if let Some(tc) = ctx.type_constraint(&call_expr, &expr.ty) {
            let can_call = BoogieExpr::app(format!("{}#canCall", callee.boogie_name), call_args);
            out.push(WfItem::Assume(BoogieExpr::implies(can_call, tc)));
        }
    }
}

fn wf_check_callee_decreases<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    callee: &bayleaf_resolve::FunctionHir,
    was_co: bool,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    env: &HashMap<LocalId, BoogieExpr, S>,
    out: &mut Vec<WfItem>,
) {
    let TypedExprKind::FunctionCall {
        func,
        receiver,
        args,
        prefix_k,
        ..
    } = &expr.kind
    else {
        return;
    };
    let caller_returns_co = current_fn.is_some_and(|(cur_id, _, _)| {
        ctx.functions_by_id
            .get(&cur_id)
            .is_some_and(|f| returns_codatatype_or_co_dt(ctx, &f.return_ty))
    });
    let caller_has_explicit_dec = current_fn.is_some_and(|(cur_id, _, _)| {
        ctx.functions_by_id
            .get(&cur_id)
            .is_some_and(|f| f.has_explicit_decreases)
    });
    let is_co = (was_co
        && (returns_codatatype_or_co_dt(ctx, &callee.return_ty) || caller_returns_co))
        || (prefix_k.is_none()
            && !callee.has_explicit_decreases
            && matches!(
                callee.kind,
                bayleaf_syntax::FunctionKind::GreatestPredicate
                    | bayleaf_syntax::FunctionKind::LeastPredicate
            ))
        || (current_fn.is_some_and(|(cur_id, _, _)| {
            !callee.has_explicit_decreases
                && !caller_has_explicit_dec
                && returns_codatatype(ctx, &callee.return_ty)
                && !crate::lower::coinduction::has_unguarded_co_cycle(ctx, cur_id, *func)
        }));
    let caller_star = current_fn.is_some_and(|(cur_id, _, _)| {
        ctx.functions_by_id.get(&cur_id).is_some_and(|f| {
            f.decreases
                .iter()
                .any(|d| matches!(d, bayleaf_resolve::TypedDecreases::Star(_)))
        })
    });
    if let Some((cur_id, old_decs, dec_tys)) = current_fn
        && !is_co
        && !caller_star
        && (cur_id == *func
            || (callee.is_recursive
                && callee.scc_id.is_some()
                && callee.scc_id == ctx.functions_by_id.get(&cur_id).and_then(|f| f.scc_id)))
    {
        let (new_decs, new_tys) =
            crate::lower::stmt::eval_callee_decreases(ctx, callee, receiver.as_deref(), args, env);
        let cond =
            crate::lower::stmt::build_lex_decreases(ctx, &new_decs, &new_tys, old_decs, dec_tys);
        out.push(WfItem::Assert(
            expr.span,
            "decreases expression might not decrease".to_owned(),
            cond,
        ));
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
    let TypedExprKind::Apply { callee, args } = &expr.kind else {
        return;
    };
    let sp = expr.span;
    wf_expr_inner(ctx, callee, env, current_fn, fuel, out);
    for a in args {
        wf_expr_inner(ctx, a, env, current_fn, fuel, out);
    }
    if let Ty::Arrow { kind, params, .. } = callee.ty.unwrap_subset_base()
        && !matches!(kind, ArrowKind::Pure)
    {
        let lc = lower_expr(ctx, callee, env, None);
        let mut req_args = vec![lc];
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
                                    && (receiver.as_ref() == callee.as_ref()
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
        if matches!(kind, ArrowKind::Total) && current_fn.is_some() && !caller_covers_callee_reads {
            let reads_fn = ensure_reads_decl(ctx, args.len());
            let reads_set = BoogieExpr::app(reads_fn, req_args);
            let o = BoogieExpr::var("$o");
            let mem = BoogieExpr::Select(
                Box::new(reads_set),
                Box::new(BoogieExpr::app("Box_Ref", vec![o.clone()])),
            );
            let in_frames = ctx
                .cur_reads_frames
                .as_deref()
                .map_or(BoogieExpr::BoolLit(false), |frames| {
                    obj_in_lowered_frames(ctx, &o, frames)
                });
            let mem_trig = mem.clone();
            let antecedent = if ctx.heap_in_scope {
                BoogieExpr::and(
                    BoogieExpr::and(mem, BoogieExpr::neq(o.clone(), BoogieExpr::var("null"))),
                    BoogieExpr::app(
                        "Unbox_Bool",
                        vec![BoogieExpr::app(
                            "read",
                            vec![ctx.cur_heap.clone(), o, BoogieExpr::var("alloc")],
                        )],
                    ),
                )
            } else {
                BoogieExpr::and(mem, BoogieExpr::neq(o, BoogieExpr::var("null")))
            };
            out.push(WfItem::Assert(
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
    let mut qvars2 = Vec::with_capacity(binders.len());
    let mut guards2 = Vec::new();
    for b in binders {
        let bname2 = format!("wcq2_{}", b.id.0);
        let bv2 = BoogieExpr::var(&bname2);
        if let Some(tc) = ctx.type_constraint(&bv2, &b.ty) {
            guards2.push(tc);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&bv2, &b.ty, &ctx.cur_heap)
        {
            guards2.push(ac);
        }
        qvars2.push((bname2, ctx.sort_of_ty(&b.ty)));
        q_env2.insert(b.id, bv2);
    }
    let cond1 = [tg, range_guard]
        .into_iter()
        .flatten()
        .reduce(BoogieExpr::and);
    let range2 = range.map(|r| lower_expr(ctx, r, &q_env2, None));
    let tg2 = guards2.into_iter().reduce(BoogieExpr::and);
    let cond2 = [tg2, range2].into_iter().flatten().reduce(BoogieExpr::and);
    let k1 = lower_expr(ctx, term, q_env, fuel.cloned());
    let k2 = lower_expr(ctx, term, &q_env2, fuel.cloned());
    let v1 = lower_expr(ctx, mv, q_env, fuel.cloned());
    let v2 = lower_expr(ctx, mv, &q_env2, fuel.cloned());
    let mut lhs = ctx.eq_expr(k1, k2, &term.ty);
    for c in [cond1, cond2].into_iter().flatten() {
        lhs = BoogieExpr::and(c, lhs);
    }
    let mut all_q = qvars;
    all_q.extend(qvars2);
    out.push(WfItem::Assert(
        sp,
        "map comprehension keys might not uniquely determine values".to_owned(),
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
    let mut qvars = Vec::with_capacity(binders.len());
    let mut guards = Vec::new();
    for b in binders {
        let bname = format!("wcq_{}", b.id.0);
        let bsort = ctx.sort_of_ty(&b.ty);
        let bv = BoogieExpr::var(&bname);
        if let Some(tc) = ctx.type_constraint(&bv, &b.ty) {
            guards.push(tc);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&bv, &b.ty, &ctx.cur_heap)
        {
            guards.push(ac);
        }
        q_env.insert(b.id, bv);
        qvars.push((bname, bsort));
    }
    let mut inner_obs = Vec::new();
    if let Some(r) = range {
        wf_expr_inner(ctx, r, &q_env, current_fn, fuel, &mut inner_obs);
    }
    let range_guard = range.map(|r| lower_expr(ctx, r, &q_env, None));
    let mut body_obs = Vec::new();
    if let Some(t) = term {
        wf_expr_inner(ctx, t, &q_env, current_fn, fuel, &mut body_obs);
    }
    if let Some(v) = map_val {
        wf_expr_inner(ctx, v, &q_env, current_fn, fuel, &mut body_obs);
    }
    for item in body_obs {
        inner_obs.push(item.map_expr(|g| {
            if let Some(rg) = &range_guard {
                BoogieExpr::implies(rg.clone(), g)
            } else {
                g
            }
        }));
    }
    let mut folded_obs = Vec::new();
    fold_isolated_wf_items(inner_obs, &mut folded_obs);
    let tg = guards.into_iter().reduce(BoogieExpr::and);
    for item in folded_obs {
        out.push(item.map_expr(|g| {
            let guarded = if let Some(t) = &tg {
                BoogieExpr::implies(t.clone(), g)
            } else {
                g
            };
            if qvars.is_empty() {
                guarded
            } else {
                BoogieExpr::forall(qvars.clone(), Vec::new(), None, guarded)
            }
        }));
    }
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
    wf_expr_inner_body(ctx, expr, env, current_fn, fuel, out);
    ctx.in_codatatype_ctor = prev_co;
}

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
            for (_, r) in ops {
                wf_expr_inner(ctx, r, env, current_fn, fuel, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let was_co = ctx.in_codatatype_ctor;
            ctx.in_codatatype_ctor = false;
            wf_expr_inner(ctx, cond, env, current_fn, fuel, out);
            ctx.in_codatatype_ctor = was_co;
            let c_expr = lower_expr(ctx, cond, env, None);
            let mut t_obs = Vec::new();
            wf_expr_inner(ctx, then_branch, env, current_fn, fuel, &mut t_obs);
            for item in t_obs {
                out.push(item.map_expr(|g| BoogieExpr::implies(c_expr.clone(), g)));
            }
            let not_c = BoogieExpr::not(c_expr);
            let mut e_obs = Vec::new();
            wf_expr_inner(ctx, else_branch, env, current_fn, fuel, &mut e_obs);
            for item in e_obs {
                out.push(item.map_expr(|g| BoogieExpr::implies(not_c.clone(), g)));
            }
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
            for c in cases {
                let mut c_env = env.clone();
                wf_bind_pat_locals(ctx, &c.pattern, &mut c_env, out);
                wf_expr_inner(ctx, &c.body, &c_env, current_fn, fuel, out);
            }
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
            let target_heap = at_label
                .as_ref()
                .and_then(|l| ctx.label_heaps.get(l))
                .map_or_else(|| ctx.old_heap.clone(), BoogieExpr::var);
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
            if matches!(receiver.ty.unwrap_subset_base(), Ty::Arrow { .. }) && field == "reads" {
                return;
            }
            if matches!(receiver.ty.unwrap_newtype_and_subset_base(), Ty::Ordinal) {
                return;
            }
            let lr = lower_expr(ctx, receiver, env, None);
            let lr = ctx.coerce_to_ref(lr, &receiver.ty);
            out.push(WfItem::Assert(
                receiver.span,
                "target object might be null".to_owned(),
                BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
            ));
            if ctx.in_old_wf {
                wf_ref_allocated_assert(
                    ctx,
                    receiver.span,
                    "target object might not be allocated in the old state",
                    &lr,
                    out,
                );
            }
            if let Some(frames) = ctx.cur_reads_frames.as_deref()
                && !is_const_field(ctx, *owner, &receiver.ty, field)
            {
                out.push(WfItem::Assert(
                    receiver.span,
                    "insufficient reads clause to read field".to_owned(),
                    obj_in_lowered_frames(ctx, &lr, frames),
                ));
            }
            let val = lower_expr(ctx, expr, env, fuel.cloned());
            if let Some(tc) = ctx.type_constraint(&val, &expr.ty) {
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
            wf_stmt_in_expr(ctx, stmt, &mut stmt_env, current_fn, fuel, out);
            ctx.in_codatatype_ctor = was_co;
            wf_expr_inner(ctx, inner, &stmt_env, current_fn, fuel, out);
        }
        TypedExprKind::ArrayLength { receiver, .. } => {
            wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
            let lr = lower_expr(ctx, receiver, env, None);
            out.push(WfItem::Assert(
                receiver.span,
                "target object might be null".to_owned(),
                BoogieExpr::neq(lr, BoogieExpr::var("null")),
            ));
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
                    "array size might be negative".to_owned(),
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
            datatype, args: xs, ..
        } => {
            let is_co_ctor = ctx
                .datatypes_by_id
                .get(datatype)
                .is_some_and(|d| d.is_codatatype);
            let prev = ctx.in_codatatype_ctor;
            ctx.in_codatatype_ctor = prev || is_co_ctor;
            for x in xs {
                wf_expr_inner(ctx, x, env, current_fn, fuel, out);
            }
            ctx.in_codatatype_ctor = prev;
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs) => {
            for x in xs {
                wf_expr_inner(ctx, x, env, current_fn, fuel, out);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                wf_expr_inner(ctx, k, env, current_fn, fuel, out);
                wf_expr_inner(ctx, v, env, current_fn, fuel, out);
            }
        }
        TypedExprKind::IndexUpdate { .. } => {
            wf_index_update_expr(ctx, expr, env, current_fn, fuel, out);
        }
        TypedExprKind::SeqComprehension { len, init } => {
            wf_seq_comp_expr(ctx, len, init, env, current_fn, fuel, out);
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            reads_star,
            body,
        } => wf_lambda(
            ctx,
            expr,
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
        TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            wf_expr_inner(ctx, callee, env, current_fn, fuel, out);
            for a in args {
                wf_expr_inner(ctx, a, env, current_fn, fuel, out);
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
            if let Some(&dt) = ctx.datatypes_by_id.get(datatype)
                && dt.ctors.len() > 1
            {
                let lr = lower_expr(ctx, receiver, env, None);
                let cond = dt
                    .ctors
                    .iter()
                    .filter(|c| {
                        updates
                            .iter()
                            .all(|(fname, _)| c.params.iter().any(|p| p.name == *fname))
                    })
                    .map(|c| {
                        BoogieExpr::app(
                            format!("is#{}.{}", dt.boogie_name, c.name),
                            vec![lr.clone()],
                        )
                    })
                    .reduce(BoogieExpr::or)
                    .unwrap_or(BoogieExpr::BoolLit(false));
                out.push(WfItem::Assert(
                    sp,
                    "datatype update requires a value constructed by a constructor containing the updated fields".to_owned(),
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
            ..
        } => {
            wf_expr_inner(ctx, rec, env, current_fn, fuel, out);
            let lr = lower_expr(ctx, rec, env, None);
            let lr = ctx.coerce_to_ref(lr, &rec.ty);
            out.push(WfItem::Assert(
                rec.span,
                "target object might be null".to_owned(),
                BoogieExpr::neq(lr, BoogieExpr::var("null")),
            ));
        }
        TypedExprKind::Unary { op, expr: e } => {
            wf_expr_inner(ctx, e, env, current_fn, fuel, out);
            if matches!(op, UnOp::Neg) && matches!(expr.ty.unwrap_subset_base(), Ty::Newtype { .. })
            {
                let le = lower_expr(ctx, expr, env, fuel.cloned());
                if let Some(tc) = ctx.type_constraint(&le, &expr.ty) {
                    out.push(WfItem::Assert(
                        sp,
                        format!(
                            "result of operation might violate constraint for '{}'",
                            expr.ty
                        ),
                        tc,
                    ));
                }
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
        TypedExprKind::ConstRef(id, _, _) => {
            wf_const_ref(ctx, *id, expr, env, fuel, out);
        }
        TypedExprKind::Unreachable => {
            out.push(WfItem::Assert(
                sp,
                "missing case in match expression".to_owned(),
                BoogieExpr::BoolLit(false),
            ));
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(_, _)
        | TypedExprKind::StringLit(_, _)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::This
        | TypedExprKind::Null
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
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let generic_const = ctx
        .prog
        .program
        .consts
        .iter()
        .find(|c| c.id == id)
        .is_some_and(|c| ty_contains_type_param(&c.ty));
    if generic_const {
        let val = lower_expr(ctx, expr, env, fuel.cloned());
        if let Some(tc) = ctx.type_constraint(&val, &expr.ty) {
            out.push(WfItem::Assume(tc));
        }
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
            BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), li.clone()),
                BoogieExpr::bin(BBinOp::Lt, li, BoogieExpr::app("Seq#Length", vec![lr])),
            ),
        ));
    }
}

fn wf_seq_comp_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    len: &TypedExpr,
    init: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    wf_expr_inner(ctx, len, env, current_fn, fuel, out);
    let l_len = lower_expr(ctx, len, env, None);
    out.push(WfItem::Assert(
        len.span,
        "seq length might be negative".to_owned(),
        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), l_len.clone()),
    ));
    wf_expr_inner(ctx, init, env, current_fn, fuel, out);
    if let Ty::Arrow { kind, params, .. } = init.ty.unwrap_subset_base()
        && !matches!(kind, ArrowKind::Pure)
        && !params.is_empty()
    {
        let l_init = lower_expr(ctx, init, env, None);
        let idx_name = "$seq_i".to_owned();
        let iv = BoogieExpr::var(&idx_name);
        let boxed_i = ctx.box_expr(iv.clone(), &params[0]);
        let req_fn = ensure_requires_decl(ctx, 1);
        let req_call = BoogieExpr::app(req_fn, vec![l_init, boxed_i]);
        let bounds = BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), iv.clone()),
            BoogieExpr::bin(BBinOp::Lt, iv, l_len),
        );
        out.push(WfItem::Assert(
            init.span,
            "function precondition could not be proved".to_owned(),
            BoogieExpr::forall(
                vec![(idx_name, BoogieSort::Int)],
                Vec::new(),
                None,
                BoogieExpr::implies(bounds, req_call),
            ),
        ));
    }
}
