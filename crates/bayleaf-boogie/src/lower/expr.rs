use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::BuildHasher;

use bayleaf_core::Span;
use bayleaf_resolve::{
    DefId, LocalId, MapMemberKind, Ty, TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern,
    TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use bayleaf_syntax::{ArrowKind, BinOp, CompKind, FunctionKind, QuantKind, UnOp};

use crate::ast::{BBinOp, BUnOp, BoogieDecl, BoogieExpr, BoogieSort};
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
        if parsed.abs() > 200 {
            return "0.0".to_owned();
        }
        (m, parsed)
    } else {
        (rest, 0_isize)
    };
    let (int_raw, frac_raw) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let int_p: String = int_raw.chars().filter(char::is_ascii_digit).collect();
    let frac_p: String = frac_raw.chars().filter(char::is_ascii_digit).collect();
    let digits = format!("{int_p}{frac_p}");
    if digits.is_empty() {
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

#[allow(clippy::too_many_lines)]
pub fn lower_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    match &expr.kind {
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
        TypedExprKind::RealLit(s) => BoogieExpr::RealLit(normalize_real_lit(s)),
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
        TypedExprKind::StringLit(s, raw_units) => {
            let mut acc = BoogieExpr::app("Seq#Empty", Vec::new());
            if ctx.opts.unicode_char {
                for ch in s.chars() {
                    let code = BoogieExpr::int(i64::from(u32::from(ch)));
                    let ch_expr = BoogieExpr::app("char#FromInt", vec![code]);
                    acc = BoogieExpr::app(
                        "Seq#Build",
                        vec![acc, BoogieExpr::app("Box_Char", vec![ch_expr])],
                    );
                }
            } else if let Some(units) = raw_units {
                for &unit in units {
                    let code = BoogieExpr::int(i64::from(unit));
                    let ch_expr = BoogieExpr::app("char#FromInt", vec![code]);
                    acc = BoogieExpr::app(
                        "Seq#Build",
                        vec![acc, BoogieExpr::app("Box_Char", vec![ch_expr])],
                    );
                }
            } else {
                for unit in s.encode_utf16() {
                    let code = BoogieExpr::int(i64::from(unit));
                    let ch_expr = BoogieExpr::app("char#FromInt", vec![code]);
                    acc = BoogieExpr::app(
                        "Seq#Build",
                        vec![acc, BoogieExpr::app("Box_Char", vec![ch_expr])],
                    );
                }
            }
            BoogieExpr::app("LitSeq", vec![acc])
        }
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
        TypedExprKind::Null | TypedExprKind::NewObject { .. } | TypedExprKind::NewArray { .. } => {
            BoogieExpr::var("null")
        }
        TypedExprKind::Tuple(elems) => {
            let n = elems.len();
            if n == 0 {
                return BoogieExpr::int(0);
            }
            if n == 1 {
                return lower_expr(ctx, &elems[0], env, fuel);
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
        TypedExprKind::TupleIndex { receiver, index } => {
            let rec_ty = receiver.ty.clone();
            let rec = lower_expr(ctx, receiver, env, fuel);
            let arity = match &rec_ty {
                Ty::Tuple(ts) => ts.len(),
                _ => 2,
            };
            ctx.ensure_tuple_arity(arity);
            let proj = BoogieExpr::app(format!("_System.Tuple{arity}._{index}"), vec![rec]);
            ctx.unbox_expr(proj, &expr.ty)
        }
        TypedExprKind::SeqDisplay(elems) => {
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
        } => {
            let mut acc = BoogieExpr::app("Map#Empty", Vec::new());
            for (k, v) in entries {
                let lk = lower_expr(ctx, k, env, fuel.clone());
                let lv = lower_expr(ctx, v, env, fuel.clone());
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
                Ty::Set(_) => BoogieExpr::app("Set#Card", vec![li]),
                Ty::MultiSet(_) => BoogieExpr::app("MultiSet#Card", vec![li]),
                Ty::Map(_, _) => BoogieExpr::app("Map#Card", vec![li]),
                _ => BoogieExpr::int(0),
            }
        }
        TypedExprKind::Unary { op, expr: inner } => {
            if matches!(op, UnOp::Neg)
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
                UnOp::Neg => {
                    BoogieExpr::Unary(if is_bv { BUnOp::BvNeg } else { BUnOp::Neg }, Box::new(li))
                }
                UnOp::BitNot => {
                    BoogieExpr::Unary(if is_bv { BUnOp::BvNot } else { BUnOp::Neg }, Box::new(li))
                }
            }
        }
        TypedExprKind::Binary { op, left, right } => lower_binary(ctx, *op, left, right, env, fuel),
        TypedExprKind::PrefixEq {
            k,
            left,
            right,
            is_neq,
        } => {
            let lk = lower_expr(ctx, k, env, fuel.clone());
            let ll = lower_expr(ctx, left, env, fuel.clone());
            let lr = lower_expr(ctx, right, env, fuel.clone());
            let eff_fuel =
                fuel.unwrap_or_else(|| BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
            let eq = match left.ty.unwrap_subset_base() {
                Ty::Datatype { id, .. }
                    if ctx.datatypes_by_id.get(id).is_some_and(|d| d.is_codatatype) =>
                {
                    let bname = &ctx.datatypes_by_id[id].boogie_name;
                    BoogieExpr::app(format!("{bname}#EqualPrefix"), vec![eff_fuel, lk, ll, lr])
                }
                _ => ctx.eq_expr(ll, lr, left.ty.unwrap_subset_base()),
            };
            if *is_neq { BoogieExpr::not(eq) } else { eq }
        }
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
            match (
                inner.ty.unwrap_newtype_and_subset_base(),
                to.unwrap_newtype_and_subset_base(),
            ) {
                (Ty::Int | Ty::Nat | Ty::BitVec(0), Ty::Real) => {
                    BoogieExpr::app("Real#FromInt", vec![li])
                }
                (Ty::Real, Ty::Int | Ty::Nat) => BoogieExpr::app("Real#Floor", vec![li]),
                (Ty::Char, Ty::Int | Ty::Nat) => BoogieExpr::app("char#ToInt", vec![li]),
                (Ty::Char, Ty::Real) => BoogieExpr::app(
                    "Real#FromInt",
                    vec![BoogieExpr::app("char#ToInt", vec![li])],
                ),
                (Ty::Int | Ty::Nat | Ty::BitVec(0), Ty::Char) => {
                    BoogieExpr::app("char#FromInt", vec![li])
                }
                (Ty::BitVec(0), Ty::Int | Ty::Nat) => li,
                (Ty::BitVec(_), Ty::Int | Ty::Nat) => BoogieExpr::BvToInt(Box::new(li)),
                (Ty::BitVec(_), Ty::Real) => {
                    BoogieExpr::app("Real#FromInt", vec![BoogieExpr::BvToInt(Box::new(li))])
                }
                (Ty::Real, Ty::BitVec(w)) => {
                    coerce_bv_width(BoogieExpr::app("Real#Floor", vec![li]), &Ty::Int, *w)
                }
                (Ty::BitVec(_), Ty::Char) => {
                    BoogieExpr::app("char#FromInt", vec![BoogieExpr::BvToInt(Box::new(li))])
                }
                (Ty::Char, Ty::BitVec(w)) => {
                    coerce_bv_width(BoogieExpr::app("char#ToInt", vec![li]), &Ty::Int, *w)
                }
                (Ty::Int | Ty::Nat | Ty::BitVec(_), Ty::BitVec(w)) => {
                    coerce_bv_width(li, &inner.ty, *w)
                }
                _ => ctx.coerce_to_expected_sort(li, &inner.ty, to),
            }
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
        } => {
            let dt = ctx.datatypes_by_id.get(datatype).copied();
            let Some(dt) = dt else {
                return BoogieExpr::int(0);
            };
            let ctor = &dt.ctors[*ctor_idx];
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
                            let la = lower_expr(ctx, a, env, fuel.clone());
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
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            let dt = ctx.datatypes_by_id.get(datatype).copied();
            let Some(dt) = dt else {
                return BoogieExpr::BoolLit(false);
            };
            let ctor_name = dt.ctors[*ctor_idx].name.clone();
            let disc = format!("is#{}.{}", dt.boogie_name, ctor_name);
            let lr = lower_expr(ctx, receiver, env, fuel);
            BoogieExpr::app(disc, vec![lr])
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let dt = ctx.datatypes_by_id.get(datatype).copied();
            let dt_bname = dt.map_or_else(|| "DT".to_owned(), |d| d.boogie_name.clone());
            let lr = lower_expr(ctx, receiver, env, fuel);
            let raw = BoogieExpr::app(format!("{dt_bname}.{field_name}"), vec![lr]);
            if let Some(field) = dt.and_then(|d| {
                d.ctors
                    .iter()
                    .flat_map(|c| c.params.iter())
                    .find(|p| p.name == *field_name)
            }) {
                ctx.coerce_to_expected_sort(raw, &field.ty, &expr.ty)
            } else {
                raw
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => lower_datatype_update(ctx, receiver, *datatype, updates, env, fuel.as_ref()),
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            args,
            prefix_k,
        } => {
            let Some(f) = ctx.functions_by_id.get(func).copied() else {
                return BoogieExpr::int(0);
            };
            if is_function_value_ref(f, type_args, &expr.ty, args) {
                let lrec = receiver
                    .as_ref()
                    .map(|rec| lower_expr(ctx, rec, env, fuel.clone()));
                return lower_function_handle(ctx, f, type_args, lrec);
            }
            let bname = f.boogie_name.clone();
            let f_kind = f.kind;
            let is_rec = f.is_recursive;
            let callee_scc = f.scc_id;
            let tp_count = f.type_params.len();
            let ret_ty = f.return_ty.clone();
            let has_this_param = f.this_param.is_some();
            let this_param_ty = f.this_param.as_ref().map(|tp| tp.ty.clone());
            let f_params = f.params.clone();
            let is_static = f.is_static;
            let is_twostate = crate::lower::decls::is_twostate_fn(f);
            let same_rec_scc = |active: Option<(Option<usize>, bayleaf_resolve::DefId)>| -> bool {
                matches!(active, Some((scc, id)) if id == *func || (scc.is_some() && scc == callee_scc))
            };
            let in_def_other = ctx.def_rec_scc.is_some() && !same_rec_scc(ctx.def_rec_scc);
            let in_ens_same_scc = same_rec_scc(ctx.ensures_rec_scc);
            let wrap_lit = same_rec_scc(ctx.lit_unroll_scc) || (ctx.lit_unroll_all_rec && is_rec);
            let is_extreme = matches!(
                f_kind,
                bayleaf_syntax::FunctionKind::GreatestPredicate
                    | bayleaf_syntax::FunctionKind::LeastPredicate
            );
            let implicit_prefix = if prefix_k.is_none() && is_extreme {
                if let Some((active_scc, active_id, ref k_val)) = ctx.prefix_pred_ctx
                    && (*func == active_id || (active_scc.is_some() && active_scc == callee_scc))
                {
                    Some(k_val.clone())
                } else if let Some((ref focal_ids, ref k_val)) = ctx.focal_body_preds
                    && focal_ids.contains(func)
                {
                    Some(k_val.clone())
                } else {
                    None
                }
            } else {
                None
            };
            let explicit_prefix = prefix_k
                .as_ref()
                .map(|ke| lower_expr(ctx, ke, env, fuel.clone()));
            let prefix_k_val = explicit_prefix.or(implicit_prefix);
            let is_prefix_call = prefix_k_val.is_some();
            let mut full_args = Vec::new();
            if let Some(k_arg) = prefix_k_val {
                let eff_fuel = if in_def_other || in_ens_same_scc {
                    BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")])
                } else {
                    fuel.clone()
                        .unwrap_or_else(|| BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]))
                };
                full_args.push(eff_fuel);
                full_args.push(k_arg);
            } else if is_rec {
                let eff_fuel = if in_def_other || in_ens_same_scc {
                    BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")])
                } else {
                    fuel.clone()
                        .unwrap_or_else(|| BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]))
                };
                full_args.push(eff_fuel);
            }
            let callee_name = if is_prefix_call {
                format!("{bname}#")
            } else {
                bname
            };
            if is_twostate {
                full_args.push(ctx.old_heap.clone());
            }
            if ctx.heap_funcs.contains(func) {
                full_args.push(ctx.cur_heap.clone());
            }
            for i in 0..tp_count {
                let ta = type_args.get(i).cloned().unwrap_or(Ty::Int);
                full_args.push(ctx.type_tag_expr(&ta));
            }
            if let Some(rec) = receiver
                && !is_static
                && has_this_param
            {
                let lrec = lower_expr(ctx, rec, env, fuel.clone());
                let coerced = if let Some(ref tp_ty) = this_param_ty {
                    ctx.coerce_to_expected_sort(lrec, &rec.ty, tp_ty)
                } else {
                    lrec
                };
                let final_arg = if wrap_lit && let Some(ref tp_ty) = this_param_ty {
                    ctx.lit_wrap(coerced, tp_ty)
                } else {
                    coerced
                };
                full_args.push(final_arg);
            }
            for (i, a) in args.iter().enumerate() {
                let la = lower_expr(ctx, a, env, fuel.clone());
                let coerced = if let Some(p) = f_params.get(i) {
                    ctx.coerce_to_expected_sort(la, &a.ty, &p.ty)
                } else {
                    la
                };
                let target_ty = f_params.get(i).map_or(&a.ty, |p| &p.ty);
                let ground_wrap = is_rec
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
            let res = BoogieExpr::app(callee_name, full_args);
            ctx.coerce_to_expected_sort(res, &ret_ty, &expr.ty)
        }
        TypedExprKind::Apply { callee, args } => {
            let lc = lower_expr(ctx, callee, env, fuel.clone());
            let mut full_args = vec![lc];
            for a in args {
                let la = lower_expr(ctx, a, env, fuel.clone());
                full_args.push(ctx.box_expr(la, &a.ty));
            }
            let apply_fn = ensure_apply_decl(ctx, args.len());
            let res = BoogieExpr::app(apply_fn, full_args);
            ctx.unbox_expr(res, &expr.ty)
        }
        TypedExprKind::ArrowRequires { callee, args } => {
            if matches!(
                callee.ty.unwrap_subset_base(),
                Ty::Arrow {
                    kind: ArrowKind::Pure,
                    ..
                }
            ) {
                return BoogieExpr::BoolLit(true);
            }
            let lc = lower_expr(ctx, callee, env, fuel.clone());
            let mut full_args = vec![lc];
            for a in args {
                let la = lower_expr(ctx, a, env, fuel.clone());
                full_args.push(ctx.box_expr(la, &a.ty));
            }
            let req_fn = ensure_requires_decl(ctx, args.len());
            BoogieExpr::app(req_fn, full_args)
        }
        TypedExprKind::ArrowReads { callee, args } => {
            let lc = lower_expr(ctx, callee, env, fuel.clone());
            let mut full_args = vec![lc];
            for a in args {
                let la = lower_expr(ctx, a, env, fuel.clone());
                full_args.push(ctx.box_expr(la, &a.ty));
            }
            let reads_fn = ensure_reads_decl(ctx, args.len());
            BoogieExpr::app(reads_fn, full_args)
        }
        TypedExprKind::Index { receiver, indices } => {
            let rec_ty = receiver.ty.clone();
            let lr = lower_expr(ctx, receiver, env, fuel.clone());
            let idx_expr = indices.first().map_or_else(
                || BoogieExpr::int(0),
                |i| lower_expr(ctx, i, env, fuel.clone()),
            );
            match rec_ty.unwrap_subset_base() {
                Ty::Seq(elem_ty) => {
                    let raw = BoogieExpr::app("Seq#Index", vec![lr, idx_expr]);
                    ctx.unbox_expr(raw, elem_ty)
                }
                Ty::Map(k_ty, v_ty) | Ty::IMap(k_ty, v_ty) => {
                    let elts = BoogieExpr::app("Map#Elements", vec![lr]);
                    let raw =
                        BoogieExpr::Select(Box::new(elts), Box::new(ctx.box_expr(idx_expr, k_ty)));
                    ctx.unbox_expr(raw, v_ty)
                }
                Ty::MultiSet(k_ty) => {
                    BoogieExpr::Select(Box::new(lr), Box::new(ctx.box_expr(idx_expr, k_ty)))
                }
                Ty::Array { elem, .. } => {
                    let lowered_indices: Vec<BoogieExpr> = indices
                        .iter()
                        .map(|i| lower_expr(ctx, i, env, fuel.clone()))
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
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let rec_ty = receiver.ty.clone();
            let lr = lower_expr(ctx, receiver, env, fuel.clone());
            let li = lower_expr(ctx, index, env, fuel.clone());
            let lv = lower_expr(ctx, value, env, fuel);
            match rec_ty.unwrap_subset_base() {
                Ty::Seq(_) => {
                    BoogieExpr::app("Seq#Update", vec![lr, li, ctx.box_expr(lv, &value.ty)])
                }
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
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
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
            let li = lower_expr(ctx, inner, env, fuel);
            BoogieExpr::app("Real#Floor", vec![li])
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
                return lower_let_such_that(ctx, vars, rhs, body, env, fuel);
            }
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
                }
                inner_env.insert(v.id, BoogieExpr::var(vname));
            }
            let lbody = lower_expr(ctx, body, &inner_env, fuel);
            if binds.is_empty() {
                lbody
            } else {
                BoogieExpr::Let(binds, Box::new(lbody))
            }
        }
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            triggers,
            ..
        } => {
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
                fuel.clone()
            };
            let mut full_body = lower_expr(ctx, body, &q_env, q_fuel.clone());
            if let Some(r) = range {
                let lr = lower_expr(ctx, r, &q_env, q_fuel.clone());
                full_body = match kind {
                    QuantKind::Forall => BoogieExpr::implies(lr, full_body),
                    QuantKind::Exists => BoogieExpr::and(lr, full_body),
                };
            }
            if !binder_constraints.is_empty() {
                let guard = binder_constraints
                    .into_iter()
                    .reduce(BoogieExpr::and)
                    .unwrap_or(BoogieExpr::BoolLit(true));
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
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => lower_lambda_lifted(
            ctx,
            expr.span,
            params,
            requires,
            reads,
            body,
            env,
            fuel.as_ref(),
        ),
        TypedExprKind::FieldRead {
            receiver,
            owner,
            field,
        } => {
            let lr = lower_expr(ctx, receiver, env, fuel);
            if matches!(receiver.ty.unwrap_newtype_and_subset_base(), Ty::Ordinal) {
                return match field.as_str() {
                    "IsLimit" => BoogieExpr::app("ORD#IsLimit", vec![lr]),
                    "IsNat" => BoogieExpr::app("ORD#IsNat", vec![lr]),
                    "Offset" => BoogieExpr::app("ORD#Offset", vec![lr]),
                    _ => BoogieExpr::int(0),
                };
            }
            let fname = ctx.field_boogie_name(*owner, &receiver.ty, field);
            let raw = BoogieExpr::app(
                "read",
                vec![ctx.cur_heap.clone(), lr, BoogieExpr::var(fname)],
            );
            ctx.unbox_expr(raw, &expr.ty)
        }
        TypedExprKind::ArrayLength { receiver, dim } => {
            let lr = lower_expr(ctx, receiver, env, fuel);
            let len_name = match receiver.ty.unwrap_newtype_and_subset_base() {
                Ty::Array { dims, .. } if *dims > 1 => format!("_System.array{dims}.Length{dim}"),
                _ => "_System.array.Length".to_owned(),
            };
            BoogieExpr::app(len_name, vec![lr])
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            let _ = indices;
            if let Some(r) = receiver {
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
        TypedExprKind::Fresh { expr: inner, .. } => {
            let old_h = ctx.old_heap.clone();
            match inner.ty.unwrap_subset_base() {
                Ty::Set(_) | Ty::ISet(_) => lower_fresh_set(ctx, inner, &[], &old_h, env, fuel),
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
                        BoogieExpr::implies(bounds, is_fresh_ref_expr(&old_h, elem)),
                    )
                }
                _ => {
                    let le = lower_expr(ctx, inner, env, fuel);
                    is_fresh_ref_expr(&old_h, le)
                }
            }
        }
        TypedExprKind::Allocated(inner) => lower_allocated_expr(ctx, inner, env, fuel),
        TypedExprKind::Unchanged { at_label, exprs } => {
            let target_heap = at_label
                .as_ref()
                .and_then(|l| ctx.label_heaps.get(l))
                .map_or_else(|| ctx.old_heap.clone(), BoogieExpr::var);
            let cur_h = ctx.cur_heap.clone();
            let mut acc = BoogieExpr::BoolLit(true);
            for e in exprs {
                let le = lower_expr(ctx, e, env, fuel.clone());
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
                        let cur_sel =
                            BoogieExpr::Select(Box::new(cur_h.clone()), Box::new(o.clone()));
                        BoogieExpr::forall(
                            vec![("$o".to_owned(), BoogieSort::Ref)],
                            vec![vec![cur_sel]],
                            None,
                            BoogieExpr::implies(
                                BoogieExpr::and(
                                    BoogieExpr::neq(o.clone(), BoogieExpr::var("null")),
                                    mem,
                                ),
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
                        let cur_sel =
                            BoogieExpr::Select(Box::new(cur_h.clone()), Box::new(elem.clone()));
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
                    _ => BoogieExpr::implies(
                        BoogieExpr::neq(le.clone(), BoogieExpr::var("null")),
                        eq_ref(le),
                    ),
                };
                acc = BoogieExpr::and(acc, cond);
            }
            acc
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

#[allow(clippy::too_many_lines)]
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
    let rty = right.ty.unwrap_subset_base();
    let base_lty = left.ty.unwrap_newtype_and_subset_base();

    if let Ty::BitVec(w) = base_lty {
        if *w == 0 {
            if matches!(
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
            ) {
                return BoogieExpr::app("LitInt", vec![BoogieExpr::int(0)]);
            }
        } else if let Some(bv_res) = lower_bv_binary(op, *w, ll.clone(), lr.clone(), &right.ty) {
            return bv_res;
        }
    }

    match op {
        BinOp::Equiv => BoogieExpr::bin(BBinOp::Equiv, ll, lr),
        BinOp::Implies => BoogieExpr::implies(ll, lr),
        BinOp::Explies => BoogieExpr::implies(lr, ll),
        BinOp::And => BoogieExpr::and(ll, lr),
        BinOp::Or => BoogieExpr::or(ll, lr),
        BinOp::Eq | BinOp::Neq => {
            let lsort = ctx.sort_of_ty(&left.ty);
            let rsort = ctx.sort_of_ty(&right.ty);
            let (eq_lhs, eq_rhs, eq_ty) = if lsort == rsort {
                (ll, lr, lty)
            } else if rsort == BoogieSort::Box {
                (ctx.box_expr(ll, &left.ty), lr, rty)
            } else if lsort == BoogieSort::Box {
                (ll, ctx.box_expr(lr, &right.ty), lty)
            } else {
                (
                    ll,
                    ctx.coerce_to_expected_sort(lr, &right.ty, &left.ty),
                    lty,
                )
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
            Ty::Map(_, _) => BoogieExpr::app(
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
            Ty::Map(_, _) => BoogieExpr::app("Map#Merge", vec![ll, lr]),
            Ty::Char => BoogieExpr::app("char#Plus", vec![ll, lr]),
            _ => BoogieExpr::bin(BBinOp::Add, unwrap_lit_int(ll), unwrap_lit_int(lr)),
        },
        BinOp::Sub => match lty {
            Ty::Set(_) | Ty::ISet(_) => BoogieExpr::app("Set#Difference", vec![ll, lr]),
            Ty::MultiSet(_) => BoogieExpr::app("MultiSet#Difference", vec![ll, lr]),
            Ty::Map(_, _) => BoogieExpr::app("Map#Subtract", vec![ll, lr]),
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
        BinOp::Lt => match lty {
            Ty::Seq(_) => BoogieExpr::and(
                BoogieExpr::bin(
                    BBinOp::Lt,
                    BoogieExpr::app("Seq#Length", vec![ll.clone()]),
                    BoogieExpr::app("Seq#Length", vec![lr.clone()]),
                ),
                BoogieExpr::app(
                    "Seq#SameUntil",
                    vec![ll.clone(), lr, BoogieExpr::app("Seq#Length", vec![ll])],
                ),
            ),
            Ty::Set(_) | Ty::ISet(_) => BoogieExpr::and(
                BoogieExpr::app("Set#Subset", vec![ll.clone(), lr.clone()]),
                BoogieExpr::not(BoogieExpr::app("Set#Equal", vec![ll, lr])),
            ),
            Ty::Char => BoogieExpr::bin(
                BBinOp::Lt,
                BoogieExpr::app("char#ToInt", vec![ll]),
                BoogieExpr::app("char#ToInt", vec![lr]),
            ),
            Ty::Datatype { .. } if matches!(rty, Ty::Datatype { .. }) => BoogieExpr::bin(
                BBinOp::Lt,
                BoogieExpr::app("DtRank", vec![ll]),
                BoogieExpr::app("DtRank", vec![lr]),
            ),
            _ if matches!(
                (ctx.sort_of_ty(&left.ty), ctx.sort_of_ty(&right.ty)),
                (BoogieSort::Box | BoogieSort::Datatype, _)
                    | (_, BoogieSort::Box | BoogieSort::Datatype)
            ) =>
            {
                let rank_l = BoogieExpr::app("BoxRank", vec![ctx.box_expr(ll, &left.ty)]);
                let rank_r = BoogieExpr::app("BoxRank", vec![ctx.box_expr(lr, &right.ty)]);
                BoogieExpr::bin(BBinOp::Lt, rank_l, rank_r)
            }
            _ => BoogieExpr::bin(BBinOp::Lt, ll, lr),
        },
        BinOp::Le => match lty {
            Ty::Seq(_) => BoogieExpr::and(
                BoogieExpr::bin(
                    BBinOp::Le,
                    BoogieExpr::app("Seq#Length", vec![ll.clone()]),
                    BoogieExpr::app("Seq#Length", vec![lr.clone()]),
                ),
                BoogieExpr::app(
                    "Seq#SameUntil",
                    vec![ll.clone(), lr, BoogieExpr::app("Seq#Length", vec![ll])],
                ),
            ),
            Ty::Set(_) | Ty::ISet(_) => BoogieExpr::app("Set#Subset", vec![ll, lr]),
            Ty::Char => BoogieExpr::bin(
                BBinOp::Le,
                BoogieExpr::app("char#ToInt", vec![ll]),
                BoogieExpr::app("char#ToInt", vec![lr]),
            ),
            Ty::Datatype { .. } if matches!(rty, Ty::Datatype { .. }) => BoogieExpr::bin(
                BBinOp::Le,
                BoogieExpr::app("DtRank", vec![ll]),
                BoogieExpr::app("DtRank", vec![lr]),
            ),
            _ if matches!(
                (ctx.sort_of_ty(&left.ty), ctx.sort_of_ty(&right.ty)),
                (BoogieSort::Box | BoogieSort::Datatype, _)
                    | (_, BoogieSort::Box | BoogieSort::Datatype)
            ) =>
            {
                let rank_l = BoogieExpr::app("BoxRank", vec![ctx.box_expr(ll, &left.ty)]);
                let rank_r = BoogieExpr::app("BoxRank", vec![ctx.box_expr(lr, &right.ty)]);
                BoogieExpr::bin(BBinOp::Le, rank_l, rank_r)
            }
            _ => BoogieExpr::bin(BBinOp::Le, ll, lr),
        },
        BinOp::Gt => match lty {
            Ty::Seq(_) => BoogieExpr::and(
                BoogieExpr::bin(
                    BBinOp::Lt,
                    BoogieExpr::app("Seq#Length", vec![lr.clone()]),
                    BoogieExpr::app("Seq#Length", vec![ll.clone()]),
                ),
                BoogieExpr::app(
                    "Seq#SameUntil",
                    vec![lr.clone(), ll, BoogieExpr::app("Seq#Length", vec![lr])],
                ),
            ),
            Ty::Set(_) | Ty::ISet(_) => BoogieExpr::and(
                BoogieExpr::app("Set#Subset", vec![lr.clone(), ll.clone()]),
                BoogieExpr::not(BoogieExpr::app("Set#Equal", vec![lr, ll])),
            ),
            Ty::Char => BoogieExpr::bin(
                BBinOp::Gt,
                BoogieExpr::app("char#ToInt", vec![ll]),
                BoogieExpr::app("char#ToInt", vec![lr]),
            ),
            Ty::Datatype { .. } if matches!(rty, Ty::Datatype { .. }) => BoogieExpr::bin(
                BBinOp::Lt,
                BoogieExpr::app("DtRank", vec![lr]),
                BoogieExpr::app("DtRank", vec![ll]),
            ),
            _ if matches!(
                (ctx.sort_of_ty(&left.ty), ctx.sort_of_ty(&right.ty)),
                (BoogieSort::Box | BoogieSort::Datatype, _)
                    | (_, BoogieSort::Box | BoogieSort::Datatype)
            ) =>
            {
                let rank_l = BoogieExpr::app("BoxRank", vec![ctx.box_expr(ll, &left.ty)]);
                let rank_r = BoogieExpr::app("BoxRank", vec![ctx.box_expr(lr, &right.ty)]);
                BoogieExpr::bin(BBinOp::Lt, rank_r, rank_l)
            }
            _ => BoogieExpr::bin(BBinOp::Gt, ll, lr),
        },
        BinOp::Ge => match lty {
            Ty::Seq(_) => BoogieExpr::and(
                BoogieExpr::bin(
                    BBinOp::Le,
                    BoogieExpr::app("Seq#Length", vec![lr.clone()]),
                    BoogieExpr::app("Seq#Length", vec![ll.clone()]),
                ),
                BoogieExpr::app(
                    "Seq#SameUntil",
                    vec![lr.clone(), ll, BoogieExpr::app("Seq#Length", vec![lr])],
                ),
            ),
            Ty::Set(_) | Ty::ISet(_) => BoogieExpr::app("Set#Subset", vec![lr, ll]),
            Ty::Char => BoogieExpr::bin(
                BBinOp::Ge,
                BoogieExpr::app("char#ToInt", vec![ll]),
                BoogieExpr::app("char#ToInt", vec![lr]),
            ),
            Ty::Datatype { .. } if matches!(rty, Ty::Datatype { .. }) => BoogieExpr::bin(
                BBinOp::Le,
                BoogieExpr::app("DtRank", vec![lr]),
                BoogieExpr::app("DtRank", vec![ll]),
            ),
            _ if matches!(
                (ctx.sort_of_ty(&left.ty), ctx.sort_of_ty(&right.ty)),
                (BoogieSort::Box | BoogieSort::Datatype, _)
                    | (_, BoogieSort::Box | BoogieSort::Datatype)
            ) =>
            {
                let rank_l = BoogieExpr::app("BoxRank", vec![ctx.box_expr(ll, &left.ty)]);
                let rank_r = BoogieExpr::app("BoxRank", vec![ctx.box_expr(lr, &right.ty)]);
                BoogieExpr::bin(BBinOp::Le, rank_r, rank_l)
            }
            _ => BoogieExpr::bin(BBinOp::Ge, ll, lr),
        },
        BinOp::DecreasesTo => lower_decreases_pair(&ll, &lr, lty),
        _ => BoogieExpr::bin(BBinOp::Add, ll, lr),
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
        Ty::Map(_, _) => BoogieExpr::bin(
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
    let k = w.bit_width().min(w).max(1);
    let narrow = BoogieExpr::IntToBv(k, Box::new(inner));
    if k < w {
        BoogieExpr::BvZeroExtend(w - k, Box::new(narrow))
    } else {
        narrow
    }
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
                    || BoogieExpr::app(format!("{}.{}", dt.boogie_name, p.name), vec![lr.clone()]),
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

fn ensure_apply_decl(ctx: &mut LowerCtx<'_>, arity: usize) -> String {
    let name = format!("Apply#{arity}");
    if !ctx
        .decls
        .iter()
        .any(|d| matches!(d, BoogieDecl::Function { name: n, .. } if n == &name))
    {
        let mut params = vec![("h".to_owned(), BoogieSort::Handle)];
        for i in 0..arity {
            params.push((format!("a{i}"), BoogieSort::Box));
        }
        ctx.decls.push(BoogieDecl::Function {
            name: name.clone(),
            params,
            ret: BoogieSort::Box,
            body: None,
            uses: vec![name.clone()],
        });
    }
    name
}

fn ensure_requires_decl(ctx: &mut LowerCtx<'_>, arity: usize) -> String {
    let name = format!("Requires#{arity}");
    if !ctx
        .decls
        .iter()
        .any(|d| matches!(d, BoogieDecl::Function { name: n, .. } if n == &name))
    {
        let mut params = vec![("h".to_owned(), BoogieSort::Handle)];
        for i in 0..arity {
            params.push((format!("a{i}"), BoogieSort::Box));
        }
        ctx.decls.push(BoogieDecl::Function {
            name: name.clone(),
            params,
            ret: BoogieSort::Bool,
            body: None,
            uses: vec![name.clone()],
        });
    }
    name
}

fn ensure_reads_decl(ctx: &mut LowerCtx<'_>, arity: usize) -> String {
    let name = format!("Reads#{arity}");
    if !ctx
        .decls
        .iter()
        .any(|d| matches!(d, BoogieDecl::Function { name: n, .. } if n == &name))
    {
        let mut params = vec![("h".to_owned(), BoogieSort::Handle)];
        for i in 0..arity {
            params.push((format!("a{i}"), BoogieSort::Box));
        }
        ctx.decls.push(BoogieDecl::Function {
            name: name.clone(),
            params,
            ret: BoogieSort::Set,
            body: None,
            uses: vec![name.clone()],
        });
    }
    name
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

fn emit_unboxed_fn_handle_axiom(
    ctx: &mut LowerCtx<'_>,
    f: &bayleaf_resolve::FunctionHir,
    handle_fn: &str,
    apply_fn: &str,
    cap_params: &[(String, BoogieSort)],
    tag_exprs: &[BoogieExpr],
) {
    let mut u_qvars = cap_params.to_vec();
    let mut u_apply_args = vec![if cap_params.is_empty() {
        BoogieExpr::var(handle_fn)
    } else {
        BoogieExpr::app(
            handle_fn,
            cap_params.iter().map(|(n, _)| BoogieExpr::var(n)).collect(),
        )
    }];
    let mut u_fn_args = Vec::new();
    if f.is_recursive {
        u_fn_args.push(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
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
) {
    let apply_fn = ensure_apply_decl(ctx, f.params.len());
    let apply_call = BoogieExpr::app(&apply_fn, apply_args.clone());
    let f_call = BoogieExpr::app(&f.boogie_name, fn_args);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars.clone(),
            vec![vec![apply_call.clone()]],
            None,
            BoogieExpr::eq(apply_call, ctx.box_expr(f_call, &f.return_ty)),
        ),
        uses: vec![
            handle_fn.to_owned(),
            apply_fn.clone(),
            f.boogie_name.clone(),
        ],
    });
    if !f.params.is_empty() && !ctx.heap_funcs.contains(&f.id) {
        emit_unboxed_fn_handle_axiom(ctx, f, handle_fn, &apply_fn, cap_params, tag_exprs);
    }

    let req_fn = ensure_requires_decl(ctx, f.params.len());
    let req_call = BoogieExpr::app(&req_fn, apply_args.clone());
    let f_req_name = format!("{}#requires", f.boogie_name);
    let f_req_call = BoogieExpr::app(&f_req_name, req_args);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars.clone(),
            vec![vec![req_call.clone()]],
            None,
            BoogieExpr::eq(req_call, f_req_call),
        ),
        uses: vec![handle_fn.to_owned(), req_fn, f_req_name],
    });

    let reads_fn = ensure_reads_decl(ctx, f.params.len());
    let reads_call = BoogieExpr::app(&reads_fn, apply_args);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars,
            vec![vec![reads_call.clone()]],
            None,
            BoogieExpr::eq(reads_call, BoogieExpr::app("Set#Empty", Vec::new())),
        ),
        uses: vec![handle_fn.to_owned(), reads_fn],
    });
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

fn lower_function_handle(
    ctx: &mut LowerCtx<'_>,
    f: &bayleaf_resolve::FunctionHir,
    type_args: &[Ty],
    lrec: Option<BoogieExpr>,
) -> BoogieExpr {
    let mut cap_params = Vec::new();
    let mut cap_args = Vec::new();
    let has_self = if let (Some(tp), Some(rec_val)) = (&f.this_param, lrec) {
        let sort = ctx.sort_of_ty(&tp.ty);
        cap_params.push(("self".to_owned(), sort));
        cap_args.push(ctx.coerce_to_expected_sort(rec_val, &tp.ty, &tp.ty));
        true
    } else {
        false
    };
    let mut tag_exprs = Vec::with_capacity(f.type_params.len());
    for i in 0..f.type_params.len() {
        let ta = type_args.get(i).cloned().unwrap_or(Ty::Int);
        tag_exprs.push(ctx.type_tag_expr(&ta));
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
    let key = (f.id, format!("{tag_exprs:?}"), has_self);
    if let Some(existing) = ctx.fn_handles.get(&key).cloned() {
        return if cap_args.is_empty() {
            BoogieExpr::var(existing)
        } else {
            BoogieExpr::app(existing, cap_args)
        };
    }

    let handle_fn = ctx.fresh_var("FnHandle");
    ctx.fn_handles.insert(key, handle_fn.clone());

    let handle_expr = if cap_args.is_empty() {
        ctx.decls.push(BoogieDecl::Const {
            name: handle_fn.clone(),
            sort: BoogieSort::Handle,
            unique: false,
            uses: vec![handle_fn.clone()],
        });
        BoogieExpr::var(&handle_fn)
    } else {
        ctx.decls.push(BoogieDecl::Function {
            name: handle_fn.clone(),
            params: cap_params.clone(),
            ret: BoogieSort::Handle,
            body: None,
            uses: vec![handle_fn.clone()],
        });
        BoogieExpr::app(&handle_fn, cap_args)
    };

    let mut qvars = cap_params.clone();
    let mut apply_args = vec![if cap_params.is_empty() {
        BoogieExpr::var(&handle_fn)
    } else {
        BoogieExpr::app(
            &handle_fn,
            cap_params.iter().map(|(n, _)| BoogieExpr::var(n)).collect(),
        )
    }];
    let mut fn_args = Vec::new();
    let mut req_args = Vec::new();
    if f.is_recursive {
        fn_args.push(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
    }
    fn_args.extend(tag_exprs.iter().cloned());
    req_args.extend(tag_exprs.iter().cloned());
    if has_self {
        fn_args.push(BoogieExpr::var("self"));
        req_args.push(BoogieExpr::var("self"));
    }
    for (idx, p) in f.params.iter().enumerate() {
        let bvar_name = format!("la_{idx}");
        qvars.push((bvar_name.clone(), BoogieSort::Box));
        let bv = BoogieExpr::var(bvar_name);
        let unboxed = ctx.unbox_expr(bv.clone(), &p.ty);
        fn_args.push(unboxed.clone());
        req_args.push(unboxed);
        apply_args.push(bv);
    }

    emit_fn_handle_member_axioms(
        ctx,
        f,
        &handle_fn,
        &cap_params,
        &tag_exprs,
        qvars,
        apply_args,
        fn_args,
        req_args,
    );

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
        | TypedExprKind::ArrayLength { receiver: e, .. }
        | TypedExprKind::StmtExpr { expr: e, .. } => expr_any(e, pred),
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
        _ => false,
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
                || end.as_deref().is_some_and(|e| expr_any(e, pred))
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

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn lower_lambda_lifted<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    _span: bayleaf_core::Span,
    params: &[VarDeclHir],
    requires: &[TypedExpr],
    reads: &[TypedExpr],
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
    if let Some(existing) = ctx.lambda_handles.get(&key).cloned() {
        let mut args: Vec<BoogieExpr> = captured.into_iter().map(|(_, (e, _))| e).collect();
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
        return if args.is_empty() {
            BoogieExpr::var(existing)
        } else {
            BoogieExpr::app(existing, args)
        };
    }

    let handle_fn = ctx.fresh_var("LambdaHandle");
    ctx.lambda_handles.insert(key, handle_fn.clone());
    let mut cap_params = Vec::new();
    let mut cap_args = Vec::new();
    let mut axiom_env = HashMap::new();
    for (idx, (lid, (expr_val, ty))) in captured.into_iter().enumerate() {
        let cname = format!("c_{idx}");
        let sort = ctx.sort_of_ty(&ty);
        cap_params.push((cname.clone(), sort));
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

    let mut base_uses = vec![handle_fn.clone()];
    if uses_heap {
        base_uses.push("Heap".to_owned());
    }

    let handle_expr = if cap_args.is_empty() {
        ctx.decls.push(BoogieDecl::Const {
            name: handle_fn.clone(),
            sort: BoogieSort::Handle,
            unique: false,
            uses: base_uses.clone(),
        });
        BoogieExpr::var(&handle_fn)
    } else {
        ctx.decls.push(BoogieDecl::Function {
            name: handle_fn.clone(),
            params: cap_params.clone(),
            ret: BoogieSort::Handle,
            body: None,
            uses: base_uses.clone(),
        });
        BoogieExpr::app(&handle_fn, cap_args)
    };

    let mut qvars = cap_params.clone();
    let mut apply_args = vec![if cap_params.is_empty() {
        BoogieExpr::var(&handle_fn)
    } else {
        BoogieExpr::app(
            &handle_fn,
            cap_params.iter().map(|(n, _)| BoogieExpr::var(n)).collect(),
        )
    }];

    for (idx, p) in params.iter().enumerate() {
        let bvar_name = format!("la_{idx}");
        qvars.push((bvar_name.clone(), BoogieSort::Box));
        let bv = BoogieExpr::var(bvar_name);
        axiom_env.insert(p.id, ctx.unbox_expr(bv.clone(), &p.ty));
        apply_args.push(bv);
    }

    let apply_fn = ensure_apply_decl(ctx, params.len());
    let apply_call = BoogieExpr::app(&apply_fn, apply_args.clone());
    let lbody = lower_expr(ctx, body, &axiom_env, canon_fuel.clone());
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
    let req_expr = if requires.is_empty() {
        BoogieExpr::BoolLit(true)
    } else {
        requires
            .iter()
            .map(|r| lower_expr(ctx, r, &axiom_env, canon_fuel.clone()))
            .reduce(BoogieExpr::and)
            .unwrap_or(BoogieExpr::BoolLit(true))
    };
    let mut req_uses = base_uses.clone();
    req_uses.push(req_fn);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars.clone(),
            vec![vec![req_call.clone()]],
            None,
            BoogieExpr::eq(req_call, req_expr),
        ),
        uses: req_uses,
    });

    let reads_fn = ensure_reads_decl(ctx, params.len());
    let reads_call = BoogieExpr::app(&reads_fn, apply_args);
    let mut reads_uses = base_uses;
    reads_uses.push(reads_fn);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars,
            vec![vec![reads_call.clone()]],
            None,
            BoogieExpr::eq(reads_call, BoogieExpr::app("Set#Empty", Vec::new())),
        ),
        uses: reads_uses,
    });

    if let Some(pt) = prev_this {
        ctx.cur_this = Some(pt);
    }
    if let Some(ph) = prev_heap {
        ctx.cur_heap = ph;
    }
    ctx.heap_in_scope = prev_heap_in_scope;

    handle_expr
}

#[allow(clippy::too_many_lines)]
fn lower_seq_comprehension<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    len: &TypedExpr,
    init: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    let l_len = lower_expr(ctx, len, env, fuel.clone());
    if let TypedExprKind::Lambda { params, body, .. } = &init.kind
        && params.len() == 1
    {
        let p = &params[0];
        let bound = HashSet::from([p.id]);
        let mut captured = BTreeMap::new();
        collect_free_env_refs(body, &bound, env, &mut captured);

        let cap_ids: Vec<LocalId> = captured.keys().copied().collect();
        let key = (init.span, cap_ids);
        if ctx.active_type_param_tags.is_empty()
            && let Some(existing) = ctx.seq_gen_handles.get(&key).cloned()
        {
            let mut fargs = vec![l_len];
            fargs.extend(captured.into_values().map(|(e, _)| e));
            return BoogieExpr::app(existing, fargs);
        }

        let fn_name = ctx.fresh_var("SeqGen");
        if ctx.active_type_param_tags.is_empty() {
            ctx.seq_gen_handles.insert(key, fn_name.clone());
        }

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

        ctx.decls.push(BoogieDecl::Function {
            name: fn_name.clone(),
            params: fparams,
            ret: BoogieSort::Seq,
            body: None,
            uses: vec![fn_name.clone(), "Seq".to_owned()],
        });

        let app = BoogieExpr::app(&fn_name, qargs);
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
            uses: vec![fn_name.clone(), "Seq".to_owned()],
        });

        let iv = BoogieExpr::var("idx_i");
        axiom_env.insert(p.id, iv.clone());
        let canon_fuel = Some(fuel.unwrap_or_else(|| {
            BoogieExpr::app(
                "$LS",
                vec![BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")])],
            )
        }));
        let prev_heap_in_scope = ctx.heap_in_scope;
        ctx.heap_in_scope = false;
        let elem_val = lower_expr(ctx, body, &axiom_env, canon_fuel);
        ctx.heap_in_scope = prev_heap_in_scope;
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
            uses: vec![fn_name.clone(), "Seq".to_owned()],
        });

        return BoogieExpr::app(fn_name, fargs);
    }
    let l_init = lower_expr(ctx, init, env, fuel);
    ensure_seq_create_decl(ctx);
    BoogieExpr::app("Seq#Create", vec![l_len, l_init])
}

fn ensure_seq_create_decl(ctx: &mut LowerCtx<'_>) {
    if ctx.seq_create_emitted {
        return;
    }
    ctx.seq_create_emitted = true;
    let apply_fn = ensure_apply_decl(ctx, 1);
    let uses = vec!["Seq".to_owned(), "Seq#Create".to_owned(), apply_fn.clone()];
    ctx.decls.push(BoogieDecl::Function {
        name: "Seq#Create".to_owned(),
        params: vec![
            ("n".to_owned(), BoogieSort::Int),
            ("f".to_owned(), BoogieSort::Handle),
        ],
        ret: BoogieSort::Seq,
        body: None,
        uses: uses.clone(),
    });
    let vn = BoogieExpr::var("n");
    let vf = BoogieExpr::var("f");
    let vi = BoogieExpr::var("i");
    let app = BoogieExpr::app("Seq#Create", vec![vn.clone(), vf.clone()]);
    let len_app = BoogieExpr::app("Seq#Length", vec![app.clone()]);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("n".to_owned(), BoogieSort::Int),
                ("f".to_owned(), BoogieSort::Handle),
            ],
            vec![vec![len_app.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vn.clone()),
                BoogieExpr::eq(len_app, vn.clone()),
            ),
        ),
        uses: uses.clone(),
    });
    let idx_app = BoogieExpr::app("Seq#Index", vec![app, vi.clone()]);
    let call_app = BoogieExpr::app(
        apply_fn,
        vec![vf, BoogieExpr::app("Box_Int", vec![vi.clone()])],
    );
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("n".to_owned(), BoogieSort::Int),
                ("f".to_owned(), BoogieSort::Handle),
                ("i".to_owned(), BoogieSort::Int),
            ],
            vec![vec![idx_app.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), vi.clone()),
                    BoogieExpr::bin(BBinOp::Lt, vi, vn),
                ),
                BoogieExpr::eq(idx_app, call_app),
            ),
        ),
        uses,
    });
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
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
    if let Some(r) = range {
        collect_free_env_refs(r, &bound, env, &mut captured);
    }
    if let Some(t) = term {
        collect_free_env_refs(t, &bound, env, &mut captured);
    }
    if let Some(v) = map_val {
        collect_free_env_refs(v, &bound, env, &mut captured);
    }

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

    let cap_this = ctx.cur_this.is_some()
        && (range.is_some_and(expr_mentions_this)
            || term.is_some_and(expr_mentions_this)
            || map_val.is_some_and(expr_mentions_this));
    let uses_heap = range.is_some_and(|r| expr_mentions_heap(r, &ctx.heap_funcs))
        || term.is_some_and(|t| expr_mentions_heap(t, &ctx.heap_funcs))
        || map_val.is_some_and(|v| expr_mentions_heap(v, &ctx.heap_funcs))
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
    let prev_heap_in_scope = ctx.heap_in_scope;
    ctx.heap_in_scope = uses_heap;
    if fuel
        .as_ref()
        .is_some_and(|f| boogie_expr_mentions_var(f, "$ly"))
    {
        fparams.push(("$ly".to_owned(), BoogieSort::LayerType));
        qvars.push(("$ly".to_owned(), BoogieSort::LayerType));
        fargs.push(BoogieExpr::var("$ly"));
    }

    let mut base_uses = vec![fn_name.clone()];
    if uses_heap {
        base_uses.push("Heap".to_owned());
    }

    let coll_expr = if qvars.is_empty() {
        ctx.decls.push(BoogieDecl::Const {
            name: fn_name.clone(),
            sort: ret_sort,
            unique: false,
            uses: base_uses.clone(),
        });
        BoogieExpr::var(&fn_name)
    } else {
        ctx.decls.push(BoogieDecl::Function {
            name: fn_name.clone(),
            params: fparams,
            ret: ret_sort,
            body: None,
            uses: base_uses.clone(),
        });
        BoogieExpr::app(
            &fn_name,
            qvars.iter().map(|(n, _)| BoogieExpr::var(n)).collect(),
        )
    };

    if matches!(kind, CompKind::Map | CompKind::Imap) {
        let mut is_map_uses = base_uses.clone();
        is_map_uses.push("Map".to_owned());
        let is_map_expr = BoogieExpr::app("$IsMap", vec![coll_expr.clone()]);
        let ax_expr = if qvars.is_empty() {
            is_map_expr
        } else {
            BoogieExpr::forall(
                qvars.clone(),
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
        axiom_env.insert(b.id, bound_var.clone());
        let mut cond = range.map_or(BoogieExpr::BoolLit(true), |r| {
            lower_expr(ctx, r, &axiom_env, fuel.clone())
        });
        if let Some(tc) = ctx.type_constraint(&bound_var, &b.ty) {
            cond = BoogieExpr::and(tc, cond);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&bound_var, &b.ty, &ctx.cur_heap)
        {
            cond = BoogieExpr::and(ac, cond);
        }
        let mut set_uses = base_uses;
        set_uses.push("Set".to_owned());
        emit_set_comp_axioms(
            ctx, &coll_expr, &qvars, cx_sort, cond, term, &axiom_env, fuel, set_uses,
        );
    } else if matches!(kind, CompKind::Set | CompKind::Iset) && binders.len() >= 2 {
        let mut bx_vars = Vec::with_capacity(binders.len());
        let mut tcs = Vec::new();
        for (i, b) in binders.iter().enumerate() {
            let bname = format!("cx_{i}");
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
        let mut cond = range.map_or(BoogieExpr::BoolLit(true), |r| {
            lower_expr(ctx, r, &axiom_env, fuel.clone())
        });
        if let Some(tc) = tcs.into_iter().reduce(BoogieExpr::and) {
            cond = BoogieExpr::and(tc, cond);
        }
        let bt = if let Some(t_expr) = term {
            let lt = lower_expr(ctx, t_expr, &axiom_env, fuel);
            ctx.box_expr(lt, &t_expr.ty)
        } else {
            ctx.ensure_tuple_arity(binders.len());
            let tup_args: Vec<BoogieExpr> =
                bx_vars.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
            BoogieExpr::app(
                "Box_Dt",
                vec![BoogieExpr::app(
                    format!("#_System._tuple#{n}._#Make{n}", n = binders.len()),
                    tup_args,
                )],
            )
        };
        let mut set_uses = base_uses;
        set_uses.push("Set".to_owned());
        emit_multi_set_comp_axioms(ctx, &coll_expr, &qvars, &bx_vars, &cond, &bt, set_uses);
    } else if matches!(kind, CompKind::Map | CompKind::Imap) && binders.len() == 1 {
        let b = &binders[0];
        let xvar = BoogieExpr::var("cx");
        let unboxed_x = ctx.unbox_expr(xvar.clone(), &b.ty);
        axiom_env.insert(b.id, unboxed_x.clone());
        let mut cond = range.map_or(BoogieExpr::BoolLit(true), |r| {
            lower_expr(ctx, r, &axiom_env, fuel.clone())
        });
        if let Some(tc) = ctx.type_constraint(&unboxed_x, &b.ty) {
            cond = BoogieExpr::and(tc, cond);
        }
        if ctx.heap_in_scope
            && let Some(ac) = ctx.binder_alloc_constraint(&unboxed_x, &b.ty, &ctx.cur_heap)
        {
            cond = BoogieExpr::and(ac, cond);
        }
        let dom = BoogieExpr::app("Map#Domain", vec![coll_expr.clone()]);
        let in_dom = BoogieExpr::Select(Box::new(dom), Box::new(xvar.clone()));
        let mut aq = qvars.clone();
        aq.push(("cx".to_owned(), BoogieSort::Box));
        let is_identity_key = term.is_none()
            || matches!(term.map(|t| &t.kind), Some(TypedExprKind::Local(id, _)) if *id == b.id);
        if is_identity_key {
            let mut map_uses = base_uses;
            map_uses.push("Map".to_owned());
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    aq.clone(),
                    vec![vec![in_dom.clone()]],
                    None,
                    BoogieExpr::bin(BBinOp::Equiv, in_dom.clone(), cond),
                ),
                uses: map_uses.clone(),
            });
            if let Some(mv) = map_val {
                let lv = lower_expr(ctx, mv, &axiom_env, fuel);
                let get_v = BoogieExpr::Select(
                    Box::new(BoogieExpr::app("Map#Elements", vec![coll_expr])),
                    Box::new(xvar),
                );
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        aq,
                        vec![vec![get_v.clone()]],
                        None,
                        BoogieExpr::implies(
                            in_dom,
                            BoogieExpr::eq(get_v, ctx.box_expr(lv, &mv.ty)),
                        ),
                    ),
                    uses: map_uses,
                });
            }
        }
    }

    if let Some(pt) = prev_this {
        ctx.cur_this = Some(pt);
    }
    if let Some(ph) = prev_heap {
        ctx.cur_heap = ph;
    }
    ctx.heap_in_scope = prev_heap_in_scope;

    if fargs.is_empty() {
        BoogieExpr::var(fn_name)
    } else {
        BoogieExpr::app(fn_name, fargs)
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
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            aq_x,
            vec![vec![mem_bt.clone()]],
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
        | BoogieExpr::ConstArray(_, e) => boogie_expr_mentions_var(e, name),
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
pub(crate) fn obj_in_lowered_frames(obj: &BoogieExpr, frames: &[(BoogieExpr, Ty)]) -> BoogieExpr {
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
            _ => BoogieExpr::eq(obj.clone(), lme.clone()),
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
                (lower_expr(ctx, r, &q_env, None), fty)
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
        let cond = lower_expr(ctx, req, &q_env, None);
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
    let mut ax_uses = sk_names.clone();
    if uses_heap {
        ax_uses.push("Heap".to_owned());
    }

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
        | TypedExprKind::ArrayLength { receiver: e, .. }
        | TypedExprKind::StmtExpr { expr: e, .. } => {
            collect_free_env_refs(e, bound, env, out);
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
        _ => {}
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

fn strip_trigger_wrappers(mut expr: BoogieExpr) -> BoogieExpr {
    loop {
        match expr {
            BoogieExpr::App(ref name, ref mut args)
                if args.len() == 1 && (name.starts_with("Unbox_") || name.starts_with("Lit")) =>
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

pub fn collect_used_tuple_arities<S: BuildHasher>(expr: &TypedExpr, out: &mut HashSet<usize, S>) {
    if let Ty::Tuple(ts) = &expr.ty
        && ts.len() >= 2
    {
        out.insert(ts.len());
    }
    match &expr.kind {
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => {
            if matches!(expr.kind, TypedExprKind::Tuple(_)) && xs.len() >= 2 {
                out.insert(xs.len());
            }
            for x in xs {
                collect_used_tuple_arities(x, out);
            }
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => collect_used_tuple_arities(e, out),
        TypedExprKind::Unchanged { exprs, .. } | TypedExprKind::NewObject { args: exprs, .. } => {
            for e in exprs {
                collect_used_tuple_arities(e, out);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                collect_used_tuple_arities(d, out);
            }
            if let Some(i) = init {
                collect_used_tuple_arities(i, out);
            }
        }
        TypedExprKind::Binary { left, right, .. } => {
            collect_used_tuple_arities(left, out);
            collect_used_tuple_arities(right, out);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_used_tuple_arities(k, out);
            collect_used_tuple_arities(left, out);
            collect_used_tuple_arities(right, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_used_tuple_arities(cond, out);
            collect_used_tuple_arities(then_branch, out);
            collect_used_tuple_arities(else_branch, out);
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                collect_used_tuple_arities(k, out);
            }
            if let Some(r) = receiver {
                collect_used_tuple_arities(r, out);
            }
            for a in args {
                collect_used_tuple_arities(a, out);
            }
        }
        _ => {}
    }
}

#[derive(Debug, Clone)]
pub enum WfItem {
    Assert(Span, String, BoogieExpr),
    Assume(BoogieExpr),
}

impl WfItem {
    fn map_expr(self, f: impl FnOnce(BoogieExpr) -> BoogieExpr) -> Self {
        match self {
            Self::Assert(sp, msg, g) => Self::Assert(sp, msg, f(g)),
            Self::Assume(g) => Self::Assume(f(g)),
        }
    }
}

pub fn emit_wf_cmds(
    ctx: &mut LowerCtx<'_>,
    items: Vec<WfItem>,
    out: &mut Vec<crate::ast::BoogieCmd>,
) {
    for item in items {
        match item {
            WfItem::Assert(sp, msg, g) => {
                let meta = ctx.alloc_assert(sp, None, msg, "well-formedness");
                out.push(crate::ast::BoogieCmd::Assert(meta, g));
            }
            WfItem::Assume(g) => out.push(crate::ast::BoogieCmd::Assume(g)),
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

#[allow(clippy::too_many_lines)]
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
            let mut q_env = env.clone();
            let mut qvars = Vec::with_capacity(vars.len());
            let mut var_tcs = Vec::new();
            for v in vars {
                let vname = format!("wst_st_{}", v.id.0);
                let bv = BoogieExpr::var(&vname);
                if let Some(tc) = ctx.type_constraint(&bv, &v.ty) {
                    var_tcs.push(tc);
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
            if !*has_assume {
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
                    qvars,
                    exists_body,
                    fuel,
                );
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
                env.insert(v.id, cv);
            }
            out.push(WfItem::Assume(lower_expr(ctx, pred, env, fuel.cloned())));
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

#[allow(clippy::too_many_lines)]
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
                if let Some(f) = ctx.functions_by_id.get(tid) {
                    out.push(WfItem::Assume(BoogieExpr::var(format!(
                        "reveal_{}",
                        f.boogie_name
                    ))));
                }
            }
            for lbl in labels {
                out.push(WfItem::Assume(BoogieExpr::var(format!(
                    "$reveal_lbl_{lbl}"
                ))));
            }
        }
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
        TypedStmtKind::IfCase { cases } => {
            for (guard, body, _) in cases {
                wf_expr_inner(ctx, guard, env, current_fn, fuel, out);
                let g_boogie = lower_expr(ctx, guard, env, fuel.cloned());
                wf_branch_stmts_in_expr(ctx, body, env, current_fn, fuel, Some(&g_boogie), out);
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            let lhs_vars: Vec<bayleaf_resolve::hir::VarDeclHir> = lhs
                .iter()
                .filter_map(|l| {
                    if let bayleaf_resolve::hir::TypedAssignLhs::Local(id, name, ty, sp) = l {
                        Some(bayleaf_resolve::hir::VarDeclHir {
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
            let init_st = bayleaf_resolve::hir::TypedVarInit::SuchThat {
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
        _ => {}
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

fn wf_expr_inner<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(bayleaf_resolve::DefId, &[BoogieExpr], &[Ty])>,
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

#[allow(clippy::too_many_lines)]
fn wf_expr_inner_body<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
    current_fn: Option<(bayleaf_resolve::DefId, &[BoogieExpr], &[Ty])>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<WfItem>,
) {
    let sp = expr.span;
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::And | BinOp::Implies,
            left,
            right,
        } => {
            wf_expr_inner(ctx, left, env, current_fn, fuel, out);
            let l_guard = lower_expr(ctx, left, env, None);
            let mut r_obs = Vec::new();
            wf_expr_inner(ctx, right, env, current_fn, fuel, &mut r_obs);
            for item in r_obs {
                out.push(item.map_expr(|g| BoogieExpr::implies(l_guard.clone(), g)));
            }
        }
        TypedExprKind::Binary {
            op: BinOp::Or,
            left,
            right,
        } => {
            wf_expr_inner(ctx, left, env, current_fn, fuel, out);
            let l_guard = BoogieExpr::not(lower_expr(ctx, left, env, None));
            let mut r_obs = Vec::new();
            wf_expr_inner(ctx, right, env, current_fn, fuel, &mut r_obs);
            for item in r_obs {
                out.push(item.map_expr(|g| BoogieExpr::implies(l_guard.clone(), g)));
            }
        }
        TypedExprKind::Binary {
            op: BinOp::Explies,
            left,
            right,
        } => {
            wf_expr_inner(ctx, right, env, current_fn, fuel, out);
            let r_guard = lower_expr(ctx, right, env, None);
            let mut l_obs = Vec::new();
            wf_expr_inner(ctx, left, env, current_fn, fuel, &mut l_obs);
            for item in l_obs {
                out.push(item.map_expr(|g| BoogieExpr::implies(r_guard.clone(), g)));
            }
        }
        TypedExprKind::Binary { op, left, right } => {
            wf_expr_inner(ctx, left, env, current_fn, fuel, out);
            wf_expr_inner(ctx, right, env, current_fn, fuel, out);
            if matches!(op, BinOp::Div | BinOp::Mod)
                && !matches!(left.ty.unwrap_subset_base(), Ty::Real)
            {
                let lr = lower_expr(ctx, right, env, None);
                let zero = if let Ty::BitVec(w) = left.ty.unwrap_subset_base()
                    && *w > 0
                {
                    BoogieExpr::BvLit("0".to_owned(), *w)
                } else {
                    BoogieExpr::int(0)
                };
                out.push(WfItem::Assert(
                    sp,
                    "possible division by zero".to_owned(),
                    BoogieExpr::bin(BBinOp::Neq, lr, zero),
                ));
            } else if matches!(op, BinOp::Add | BinOp::Sub)
                && matches!(left.ty.unwrap_subset_base(), Ty::Char)
            {
                let ll = lower_expr(ctx, left, env, None);
                let lr = lower_expr(ctx, right, env, None);
                let bop = if *op == BinOp::Add {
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
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            ..
        } => {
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
            let range_guard = range.as_ref().map(|r| lower_expr(ctx, r, &q_env, None));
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
        TypedExprKind::Let {
            is_ghost,
            vars,
            is_such_that,
            rhs,
            body,
        } => {
            if *is_such_that {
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
                    qvars.push((vname, ctx.sort_of_ty(&v.ty)));
                    q_env.insert(v.id, bv);
                }
                if let Some(pred) = rhs.first() {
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
                    if !*is_ghost && !ctx.in_ghost_wf && !qvars.is_empty() {
                        let mut q_env2 = env.clone();
                        let mut qvars2 = Vec::with_capacity(vars.len());
                        let mut var_tcs2 = Vec::new();
                        for v in vars {
                            let vname2 = format!("wst2_{}", v.id.0);
                            let bv2 = BoogieExpr::var(&vname2);
                            if let Some(tc) = ctx.type_constraint(&bv2, &v.ty) {
                                var_tcs2.push(tc);
                            }
                            qvars2.push((vname2, ctx.sort_of_ty(&v.ty)));
                            q_env2.insert(v.id, bv2);
                        }
                        let lp2 = lower_expr(ctx, pred, &q_env2, None);
                        let exists_body2 = match var_tcs2.into_iter().reduce(BoogieExpr::and) {
                            Some(t) => BoogieExpr::and(t, lp2),
                            None => lp2,
                        };
                        let body1 = lower_expr(ctx, body, &q_env, fuel.cloned());
                        let body2 = lower_expr(ctx, body, &q_env2, fuel.cloned());
                        let mut all_qvars = qvars.clone();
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
                                    BoogieExpr::eq(body1, body2),
                                ),
                            ),
                        ));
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
                } else {
                    wf_expr_inner(ctx, body, &q_env, current_fn, fuel, out);
                }
            } else if vars.len() >= 2
                && rhs.len() == 1
                && let Some(r0) = rhs.first()
            {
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
            } else {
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
                        if let Some(tc) = ctx.type_constraint(&coerced, &v.ty) {
                            out.push(WfItem::Assert(
                                r.span,
                                format!("value might not satisfy type '{}'", v.ty),
                                tc,
                            ));
                        }
                        binds.push((vname.clone(), coerced));
                    }
                    l_env.insert(v.id, BoogieExpr::var(vname));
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
        }
        TypedExprKind::Index { receiver, indices } => {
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
                                BoogieExpr::bin(
                                    BBinOp::Lt,
                                    li,
                                    BoogieExpr::app("Seq#Length", vec![lr]),
                                ),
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
                    if let Some(frames) = ctx.cur_reads_frames.as_deref() {
                        out.push(WfItem::Assert(
                            receiver.span,
                            "insufficient reads clause to read array element".to_owned(),
                            obj_in_lowered_frames(&lr, frames),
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
                            BoogieExpr::and(
                                BoogieExpr::neq(lr, BoogieExpr::var("null")),
                                all_bounds,
                            ),
                            tc,
                        )));
                    }
                }
                _ => {}
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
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
                        obj_in_lowered_frames(&lr, frames),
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
                let base_cond = start.as_ref().map_or_else(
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
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
            if let Some(dt) = ctx.datatypes_by_id.get(datatype).copied() {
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
                            BoogieExpr::app(
                                format!("is#{}.{}", dt.boogie_name, cn),
                                vec![lr.clone()],
                            ),
                        );
                    }
                    out.push(WfItem::Assert(
                        sp,
                        format!(
                            "destructor '{}' can only be applied to datatype values constructed by {}",
                            field_name,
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
        }
        TypedExprKind::Cast { expr: inner, to } => {
            wf_expr_inner(ctx, inner, env, current_fn, fuel, out);
            let li = lower_expr(ctx, inner, env, None);
            match to.unwrap_subset_base() {
                Ty::Nat => out.push(WfItem::Assert(
                    sp,
                    "value of expression (of type 'int') is not guaranteed to be of type 'nat'"
                        .to_owned(),
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), li),
                )),
                Ty::Char => {
                    if !matches!(inner.ty.unwrap_subset_base(), Ty::Char) {
                        let arg = if matches!(inner.ty.unwrap_subset_base(), Ty::Real) {
                            BoogieExpr::app("Real#Floor", vec![li])
                        } else {
                            li
                        };
                        out.push(WfItem::Assert(
                            sp,
                            "result of conversion is not guaranteed to be of type 'char'"
                                .to_owned(),
                            BoogieExpr::app("char#IsChar", vec![arg]),
                        ));
                    }
                }
                Ty::BitVec(w) => {
                    if *w == 0
                        && matches!(inner.ty.unwrap_newtype_and_subset_base(), Ty::Int | Ty::Nat)
                    {
                        out.push(WfItem::Assert(
                            sp,
                            "value to be converted might not fit in bv0".to_owned(),
                            BoogieExpr::eq(li, BoogieExpr::int(0)),
                        ));
                    } else if *w < 63
                        && matches!(inner.ty.unwrap_newtype_and_subset_base(), Ty::Int | Ty::Nat)
                    {
                        let upper = 1_i64 << *w;
                        out.push(WfItem::Assert(
                            sp,
                            format!("value to be converted might not fit in bv{w}"),
                            BoogieExpr::and(
                                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), li.clone()),
                                BoogieExpr::bin(BBinOp::Lt, li, BoogieExpr::int(upper)),
                            ),
                        ));
                    }
                }
                _ => {
                    let coerced = ctx.coerce_to_expected_sort(li, &inner.ty, to);
                    if let Some(tc) = ctx.type_constraint(&coerced, to)
                        && matches!(to, Ty::Subset { .. } | Ty::Newtype { .. })
                    {
                        out.push(WfItem::Assert(
                            sp,
                            format!("conversion might not satisfy '{to}'"),
                            tc,
                        ));
                    }
                }
            }
        }
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            args,
            prefix_k,
        } => {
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
            if let Some(callee) = callee {
                let mut call_args = Vec::new();
                if ctx.heap_funcs.contains(func) {
                    if crate::lower::decls::is_twostate_fn(callee) {
                        call_args.push(ctx.old_heap.clone());
                    }
                    call_args.push(ctx.cur_heap.clone());
                }
                let tp_len = callee.type_params.len();
                for i in 0..tp_len {
                    let ta = type_args.get(i).cloned().unwrap_or(Ty::Int);
                    call_args.push(ctx.type_tag_expr(&ta));
                }
                if let Some(r) = receiver
                    && !callee.is_static
                    && callee.this_param.is_some()
                {
                    let lr = lower_expr(ctx, r, env, None);
                    if ctx.heap_funcs.contains(func) && ctx.is_ref_ty(&r.ty) {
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
                                r.span,
                                "target object might be null".to_owned(),
                                BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
                            ));
                        }
                        out.push(WfItem::Assert(
                            r.span,
                            "receiver argument could not be proved to be allocated in the state in which the function is invoked".to_owned(),
                            BoogieExpr::or(
                                BoogieExpr::eq(lr.clone(), BoogieExpr::var("null")),
                                BoogieExpr::app(
                                    "Unbox_Bool",
                                    vec![BoogieExpr::app(
                                        "read",
                                        vec![ctx.cur_heap.clone(), lr.clone(), BoogieExpr::var("alloc")],
                                    )],
                                ),
                            ),
                        ));
                        if ctx.heap_in_scope && crate::lower::decls::is_twostate_fn(callee) {
                            let old_h = ctx.old_heap.clone();
                            let old_alloc = lower_allocated_val(ctx, lr.clone(), &r.ty, &old_h);
                            out.push(WfItem::Assert(
                                r.span,
                                "receiver could not be proved to be allocated in the two-state function's previous state".to_owned(),
                                old_alloc,
                            ));
                        }
                    }
                    let coerced = if let Some(tp) = callee.this_param.as_ref() {
                        ctx.coerce_to_expected_sort(lr, &r.ty, &tp.ty)
                    } else {
                        lr
                    };
                    call_args.push(coerced);
                }
                for (i, a) in args.iter().enumerate() {
                    let la = lower_expr(ctx, a, env, None);
                    if ctx.heap_funcs.contains(func) && ctx.is_ref_ty(&a.ty) {
                        out.push(WfItem::Assert(
                            a.span,
                            "argument could not be proved to be allocated in the state in which the function is invoked".to_owned(),
                            BoogieExpr::or(
                                BoogieExpr::eq(la.clone(), BoogieExpr::var("null")),
                                BoogieExpr::app(
                                    "Unbox_Bool",
                                    vec![BoogieExpr::app(
                                        "read",
                                        vec![ctx.cur_heap.clone(), la.clone(), BoogieExpr::var("alloc")],
                                    )],
                                ),
                            ),
                        ));
                    }
                    if ctx.heap_funcs.contains(func)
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
                    call_args.push(coerced);
                }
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
                for (p_idx, p) in callee.params.iter().enumerate() {
                    if let Some(arg) = args.get(p_idx) {
                        let lowered_arg = lower_expr(ctx, arg, env, None);
                        if let Some(tc) = ctx.type_constraint(&lowered_arg, &p.ty) {
                            out.push(WfItem::Assert(
                                arg.span,
                                format!("argument might not satisfy parameter type '{}'", p.ty),
                                tc,
                            ));
                        }
                    }
                }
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
                            && !crate::lower::coinduction::has_unguarded_co_cycle(
                                ctx, cur_id, *func,
                            )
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
                            && callee.scc_id
                                == ctx.functions_by_id.get(&cur_id).and_then(|f| f.scc_id)))
                {
                    let (new_decs, new_tys) = crate::lower::stmt::eval_callee_decreases(
                        ctx,
                        callee,
                        receiver.as_deref(),
                        args,
                        env,
                    );
                    let cond = crate::lower::stmt::build_lex_decreases(
                        ctx, &new_decs, &new_tys, old_decs, dec_tys,
                    );
                    out.push(WfItem::Assert(
                        sp,
                        "decreases expression might not decrease".to_owned(),
                        cond,
                    ));
                }
                if !callee.type_params.is_empty() && ty_contains_type_param(&callee.return_ty) {
                    let call_expr = lower_expr(ctx, expr, env, fuel.cloned());
                    if let Some(tc) = ctx.type_constraint(&call_expr, &expr.ty) {
                        let can_call =
                            BoogieExpr::app(format!("{}#canCall", callee.boogie_name), call_args);
                        out.push(WfItem::Assume(BoogieExpr::implies(can_call, tc)));
                    }
                }
            }
        }
        TypedExprKind::Apply { callee, args } => {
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
                let caller_reads_star = current_fn.is_some_and(|(cur_id, _, _)| {
                    ctx.functions_by_id
                        .get(&cur_id)
                        .is_some_and(|f| f.reads_star)
                });
                if matches!(kind, ArrowKind::Total) && current_fn.is_some() && !caller_reads_star {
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
                            obj_in_lowered_frames(&o, frames)
                        });
                    out.push(WfItem::Assert(
                        sp,
                        "insufficient reads clause to invoke function".to_owned(),
                        BoogieExpr::forall(
                            vec![("$o".to_owned(), BoogieSort::Ref)],
                            vec![vec![mem.clone()]],
                            None,
                            BoogieExpr::implies(
                                BoogieExpr::and(mem, BoogieExpr::neq(o, BoogieExpr::var("null"))),
                                in_frames,
                            ),
                        ),
                    ));
                }
            }
        }
        TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            wf_expr_inner(ctx, callee, env, current_fn, fuel, out);
            for a in args {
                wf_expr_inner(ctx, a, env, current_fn, fuel, out);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
            for (_, v) in updates {
                wf_expr_inner(ctx, v, env, current_fn, fuel, out);
            }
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
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e) => wf_expr_inner(ctx, e, env, current_fn, fuel, out),
        TypedExprKind::Old { at_label, expr: e } => {
            let target_heap = at_label
                .as_ref()
                .and_then(|l| ctx.label_heaps.get(l))
                .map_or_else(|| ctx.old_heap.clone(), BoogieExpr::var);
            let prev = std::mem::replace(&mut ctx.cur_heap, target_heap);
            let prev_reads = ctx.cur_reads_frames.take();
            wf_expr_inner(ctx, e, env, current_fn, fuel, out);
            ctx.cur_reads_frames = prev_reads;
            ctx.cur_heap = prev;
        }
        TypedExprKind::FieldRead {
            receiver,
            owner,
            field,
        } => {
            wf_expr_inner(ctx, receiver, env, current_fn, fuel, out);
            if matches!(receiver.ty.unwrap_newtype_and_subset_base(), Ty::Ordinal) {
                return;
            }
            let lr = lower_expr(ctx, receiver, env, None);
            out.push(WfItem::Assert(
                receiver.span,
                "target object might be null".to_owned(),
                BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
            ));
            if let Some(frames) = ctx.cur_reads_frames.as_deref()
                && !is_const_field(ctx, *owner, &receiver.ty, field)
            {
                out.push(WfItem::Assert(
                    receiver.span,
                    "insufficient reads clause to read field".to_owned(),
                    obj_in_lowered_frames(&lr, frames),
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
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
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
        TypedExprKind::SeqComprehension { len, init } => {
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
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            reads_star,
            body,
        } => {
            wf_lambda(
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
            );
        }
        TypedExprKind::ConstRef(id, _, _) => {
            let generic_const = ctx
                .prog
                .program
                .consts
                .iter()
                .find(|c| c.id == *id)
                .is_some_and(|c| ty_contains_type_param(&c.ty));
            if generic_const {
                let val = lower_expr(ctx, expr, env, fuel.cloned());
                if let Some(tc) = ctx.type_constraint(&val, &expr.ty) {
                    out.push(WfItem::Assume(tc));
                }
            }
        }
        TypedExprKind::Unreachable => {
            out.push(WfItem::Assert(
                sp,
                "missing case in match expression".to_owned(),
                BoogieExpr::BoolLit(false),
            ));
        }
        _ => {}
    }
}
