//! Tag-parameterized datatype well-formedness predicates (`$Is_<dt>$P<k>(d, $t0, ...)`).
//!
//! When a generic datatype (especially a recursive one like `List<A>`) is used with
//! procedure-fixed type parameters (`constant_type_params`), global concrete instantiations
//! (`$Is_<dt>$I*`) cannot reference `$UnknownType(k)`. Instead, we normalize the type
//! arguments by replacing each fixed type parameter with a positional slot `$t0, $t1, ...`
//! (keeping concrete types in place), intern one global predicate per `(DefId, template)`,
//! and pass the caller's type tags at each use site.

use std::collections::{HashMap, HashSet};

use bayleaf_resolve::{DatatypeCtorHir, DatatypeHir, DefId, Ty};

use crate::ir::ast::{BBinOp, BoogieDecl, BoogieExpr, BoogieSort};

use super::{
    LowerCtx, canonical_ty_list_key, dt_destructor_name, each_element, expr, type_param_mapping,
};

const PARAM_DT_SLOT_BASE: u32 = 0xFFFF_0000;
const MAX_NORMALIZE_DEPTH: usize = 8;
const MAX_FIELD_DEPTH: usize = 6;

#[derive(Clone)]
pub(super) struct ParamDtSpec {
    pub(super) dt_id: DefId,
    pub(super) template_args: Vec<Ty>,
    pub(super) slot_count: usize,
    pub(super) pred_name: String,
}

fn slot_id(index: usize) -> Option<u32> {
    let offset = u32::try_from(index).ok()?;
    PARAM_DT_SLOT_BASE.checked_add(offset)
}

const fn is_slot_id(id: u32) -> bool {
    id >= PARAM_DT_SLOT_BASE
}

fn ty_has_slot(ty: &Ty) -> bool {
    match ty {
        Ty::TypeParam { id, .. } => is_slot_id(*id),
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Ghost(t) => ty_has_slot(t),
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_has_slot(k) || ty_has_slot(v),
        Ty::Tuple(ts) => ts.iter().any(ty_has_slot),
        Ty::Array { elem, .. } => ty_has_slot(elem),
        Ty::Arrow { params, ret, .. } => params.iter().any(ty_has_slot) || ty_has_slot(ret),
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => args.iter().any(ty_has_slot),
        Ty::Subset { base, args, .. } => ty_has_slot(base) || args.iter().any(ty_has_slot),
        Ty::Newtype { base, .. } => ty_has_slot(base),
        _ => false,
    }
}

struct Normalizer<'a, 'b> {
    ctx: &'a LowerCtx<'b>,
    /// If `Some`, normalize existing slot IDs (used while emitting axioms for an already-normalized template).
    /// If `None`, normalize `ctx.constant_type_params` into fresh slot IDs.
    slot_tags: Option<&'a HashMap<u32, BoogieExpr>>,
    seen: HashMap<u32, usize>,
    tags: Vec<BoogieExpr>,
}

impl Normalizer<'_, '_> {
    fn type_param(&mut self, ty: &Ty, id: u32, name: &str, depth: usize) -> Option<Ty> {
        if let Some(slot_tags) = self.slot_tags {
            let tag = slot_tags.get(&id)?;
            let slot = self.assign_slot(id, tag.clone());
            Some(Ty::TypeParam {
                id: slot_id(slot)?,
                name: name.to_owned(),
            })
        } else if self.ctx.constant_type_params.contains(&id)
            && !self.ctx.active_type_param_tys.contains_key(&id)
        {
            let slot = self.assign_slot(id, self.ctx.type_tag_expr(ty));
            Some(Ty::TypeParam {
                id: slot_id(slot)?,
                name: name.to_owned(),
            })
        } else if let Some(actual) = self.ctx.active_type_param_tys.get(&id) {
            self.ty(actual, depth + 1)
        } else {
            None
        }
    }

    fn assign_slot(&mut self, id: u32, tag: BoogieExpr) -> usize {
        if let Some(&existing) = self.seen.get(&id) {
            existing
        } else {
            let idx = self.tags.len();
            self.tags.push(tag);
            self.seen.insert(id, idx);
            idx
        }
    }

    fn ty(&mut self, ty: &Ty, depth: usize) -> Option<Ty> {
        if depth > MAX_NORMALIZE_DEPTH {
            return None;
        }
        match ty {
            Ty::TypeParam { id, name } => self.type_param(ty, *id, name, depth),
            Ty::Proxy(_) | Ty::Error => None,
            Ty::Seq(t) => Some(Ty::Seq(Box::new(self.ty(t, depth + 1)?))),
            Ty::Set(t) => Some(Ty::Set(Box::new(self.ty(t, depth + 1)?))),
            Ty::ISet(t) => Some(Ty::ISet(Box::new(self.ty(t, depth + 1)?))),
            Ty::MultiSet(t) => Some(Ty::MultiSet(Box::new(self.ty(t, depth + 1)?))),
            Ty::Ghost(t) => Some(Ty::Ghost(Box::new(self.ty(t, depth + 1)?))),
            Ty::Map(k, v) => Some(Ty::Map(
                Box::new(self.ty(k, depth + 1)?),
                Box::new(self.ty(v, depth + 1)?),
            )),
            Ty::IMap(k, v) => Some(Ty::IMap(
                Box::new(self.ty(k, depth + 1)?),
                Box::new(self.ty(v, depth + 1)?),
            )),
            Ty::Tuple(ts) => Some(Ty::Tuple(self.slice(ts, depth + 1)?)),
            Ty::Array {
                dims,
                elem,
                nullable,
            } => Some(Ty::Array {
                dims: *dims,
                elem: Box::new(self.ty(elem, depth + 1)?),
                nullable: *nullable,
            }),
            Ty::Arrow { params, ret, kind } => Some(Ty::Arrow {
                params: self.slice(params, depth + 1)?,
                ret: Box::new(self.ty(ret, depth + 1)?),
                kind: *kind,
            }),
            Ty::Datatype { id, name, args } => Some(Ty::Datatype {
                id: *id,
                name: name.clone(),
                args: self.slice(args, depth + 1)?,
            }),
            Ty::Class {
                id,
                name,
                args,
                nullable,
            } => Some(Ty::Class {
                id: *id,
                name: name.clone(),
                args: self.slice(args, depth + 1)?,
                nullable: *nullable,
            }),
            Ty::Trait {
                id,
                name,
                args,
                nullable,
            } => Some(Ty::Trait {
                id: *id,
                name: name.clone(),
                args: self.slice(args, depth + 1)?,
                nullable: *nullable,
            }),
            Ty::Opaque { id, name, args } => Some(Ty::Opaque {
                id: *id,
                name: name.clone(),
                args: self.slice(args, depth + 1)?,
            }),
            Ty::Subset {
                id,
                name,
                base,
                args,
            } => Some(Ty::Subset {
                id: *id,
                name: name.clone(),
                base: Box::new(self.ty(base, depth + 1)?),
                args: self.slice(args, depth + 1)?,
            }),
            Ty::Newtype { id, name, base } => Some(Ty::Newtype {
                id: *id,
                name: name.clone(),
                base: Box::new(self.ty(base, depth + 1)?),
            }),
            _ => Some(ty.clone()),
        }
    }

    fn slice(&mut self, tys: &[Ty], depth: usize) -> Option<Vec<Ty>> {
        tys.iter().map(|t| self.ty(t, depth)).collect()
    }
}

impl LowerCtx<'_> {
    pub(super) fn intern_param_dt_pred(
        &self,
        dt: &DatatypeHir,
        template_args: Vec<Ty>,
        slot_count: usize,
    ) -> String {
        let key = (dt.id, canonical_ty_list_key(&template_args));
        let mut map = self.param_dt_preds.borrow_mut();
        if let Some(existing) = map.get(&key) {
            return existing.pred_name.clone();
        }
        let pred_name = format!("$Is_{}$P{}", dt.boogie_name, map.len());
        map.insert(
            key,
            ParamDtSpec {
                dt_id: dt.id,
                template_args,
                slot_count,
                pred_name: pred_name.clone(),
            },
        );
        pred_name
    }

    /// Returns `$Is_<dt>$P<k>(expr, tag_0, ...)` when `args` references at least one
    /// `constant_type_params` parameter (not overridden by `active_type_param_tys`) and
    /// contains no unscoped type parameters.
    pub(super) fn param_datatype_constraint(
        &self,
        expr: &BoogieExpr,
        dt: &DatatypeHir,
        args: &[Ty],
    ) -> Option<BoogieExpr> {
        if self.strict_type_tests.get() || args.is_empty() || dt.type_params.len() != args.len() {
            return None;
        }
        let mut norm = Normalizer {
            ctx: self,
            slot_tags: None,
            seen: HashMap::new(),
            tags: Vec::new(),
        };
        let template_args = norm.slice(args, 0)?;
        if norm.tags.is_empty() {
            return None;
        }
        let slot_count = norm.tags.len();
        let pred_name = self.intern_param_dt_pred(dt, template_args, slot_count);
        let mut call_args = Vec::with_capacity(1 + slot_count);
        call_args.push(expr.clone());
        call_args.extend(norm.tags);
        Some(BoogieExpr::app(pred_name, call_args))
    }

    /// Emits declarations and constructor/destructor axioms for all interned
    /// tag-parameterized datatype predicates, looping until fixpoint for nested datatypes.
    pub(super) fn emit_param_datatype_predicates(&mut self) {
        let mut emitted: HashSet<(DefId, String)> = HashSet::new();
        loop {
            let next = self
                .param_dt_preds
                .borrow()
                .iter()
                .find(|(key, _)| !emitted.contains(*key))
                .map(|(key, spec)| (key.clone(), spec.clone()));
            let Some((key, spec)) = next else { break };
            emitted.insert(key);
            emit_single_param_dt_pred(self, &spec);
        }
    }
}

fn emit_single_param_dt_pred(ctx: &mut LowerCtx<'_>, spec: &ParamDtSpec) {
    let Some(dt) = ctx.datatypes_by_id.get(&spec.dt_id).copied() else {
        return;
    };
    let inst_uses = vec![spec.pred_name.clone()];
    let tag_vars: Vec<(String, BoogieSort)> = (0..spec.slot_count)
        .map(|i| (format!("$t{i}"), BoogieSort::Int))
        .collect();
    let tag_exprs: Vec<BoogieExpr> = tag_vars.iter().map(|(n, _)| BoogieExpr::var(n)).collect();

    let mut params = Vec::with_capacity(1 + tag_vars.len());
    params.push(("d".to_owned(), BoogieSort::Datatype));
    params.extend(tag_vars.clone());
    ctx.decls.push(BoogieDecl::Function {
        name: spec.pred_name.clone(),
        params,
        ret: BoogieSort::Bool,
        body: None,
        uses: inst_uses.clone(),
    });

    let d_var = BoogieExpr::var("d");
    let mut inst_d_args = Vec::with_capacity(1 + tag_exprs.len());
    inst_d_args.push(d_var.clone());
    inst_d_args.extend(tag_exprs.iter().cloned());
    let inst_d = BoogieExpr::app(&spec.pred_name, inst_d_args);

    let mut q_d_tags = vec![("d".to_owned(), BoogieSort::Datatype)];
    q_d_tags.extend(tag_vars.clone());
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            q_d_tags,
            vec![vec![inst_d.clone()]],
            None,
            BoogieExpr::implies(
                inst_d,
                BoogieExpr::app(format!("$Is_{}", dt.boogie_name), vec![d_var]),
            ),
        ),
        uses: inst_uses.clone(),
    });

    let mut slot_tags = HashMap::new();
    for (i, tag_expr) in tag_exprs.iter().enumerate() {
        if let Some(sid) = slot_id(i) {
            slot_tags.insert(sid, tag_expr.clone());
        }
    }
    let mapping = type_param_mapping(&dt.type_params, &spec.template_args);
    for ctor in &dt.ctors {
        emit_param_ctor_axioms(
            ctx,
            dt,
            ctor,
            &mapping,
            &spec.pred_name,
            &tag_vars,
            &tag_exprs,
            &slot_tags,
            &inst_uses,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_param_ctor_axioms(
    ctx: &mut LowerCtx<'_>,
    dt: &DatatypeHir,
    ctor: &DatatypeCtorHir,
    mapping: &[(u32, Ty)],
    pred_name: &str,
    tag_vars: &[(String, BoogieSort)],
    tag_exprs: &[BoogieExpr],
    slot_tags: &HashMap<u32, BoogieExpr>,
    inst_uses: &[String],
) {
    let c_fn = format!("{}.{}", dt.boogie_name, ctor.name);
    let disc_fn = format!("is#{}.{}", dt.boogie_name, ctor.name);
    let arg_vars: Vec<(String, BoogieSort)> = ctor
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (format!("$a{i}"), ctx.sort_of_ty(&p.ty)))
        .collect();
    let arg_exprs: Vec<BoogieExpr> = arg_vars.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
    let ctor_term = if ctor.params.is_empty() {
        BoogieExpr::var(&c_fn)
    } else {
        BoogieExpr::app(&c_fn, arg_exprs.clone())
    };

    let mut prem: Option<BoogieExpr> = None;
    for (f_idx, field) in ctor.params.iter().enumerate() {
        let inst_ty = field.ty.substitute_params(mapping);
        if let Some(fc) =
            param_field_constraint(ctx, &arg_exprs[f_idx], &field.ty, &inst_ty, slot_tags, 0)
        {
            prem = Some(match prem {
                None => fc,
                Some(acc) => BoogieExpr::and(acc, fc),
            });
        }
    }
    let mut inst_ctor_args = Vec::with_capacity(1 + tag_exprs.len());
    inst_ctor_args.push(ctor_term);
    inst_ctor_args.extend(tag_exprs.iter().cloned());
    let inst_ctor = BoogieExpr::app(pred_name, inst_ctor_args);
    let mut intro_qvars = arg_vars;
    intro_qvars.extend(tag_vars.iter().cloned());
    let intro_body = prem.map_or_else(
        || inst_ctor.clone(),
        |p| BoogieExpr::implies(p, inst_ctor.clone()),
    );
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(intro_qvars, vec![vec![inst_ctor]], None, intro_body),
        uses: inst_uses.to_vec(),
    });

    let d_var = BoogieExpr::var("d");
    let mut inst_d_args = Vec::with_capacity(1 + tag_exprs.len());
    inst_d_args.push(d_var.clone());
    inst_d_args.extend(tag_exprs.iter().cloned());
    let inst_d = BoogieExpr::app(pred_name, inst_d_args);
    let mut elim_qvars = vec![("d".to_owned(), BoogieSort::Datatype)];
    elim_qvars.extend(tag_vars.iter().cloned());
    for field in &ctor.params {
        let inst_ty = field.ty.substitute_params(mapping);
        let f_expr = BoogieExpr::app(dt_destructor_name(dt, &field.name), vec![d_var.clone()]);
        if let Some(fc) = param_field_constraint(ctx, &f_expr, &field.ty, &inst_ty, slot_tags, 0) {
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    elim_qvars.clone(),
                    vec![vec![inst_d.clone(), f_expr]],
                    None,
                    BoogieExpr::implies(
                        BoogieExpr::and(
                            inst_d.clone(),
                            BoogieExpr::app(&disc_fn, vec![d_var.clone()]),
                        ),
                        fc,
                    ),
                ),
                uses: inst_uses.to_vec(),
            });
        }
    }
}

fn param_field_constraint(
    ctx: &mut LowerCtx<'_>,
    raw_expr: &BoogieExpr,
    raw_ty: &Ty,
    inst_ty: &Ty,
    slot_tags: &HashMap<u32, BoogieExpr>,
    depth: usize,
) -> Option<BoogieExpr> {
    let raw_is_box = ctx.sort_of_ty(raw_ty) == BoogieSort::Box;
    let inst_sort = ctx.sort_of_ty(inst_ty);
    let coerced = ctx.coerce_to_expected_sort(raw_expr.clone(), raw_ty, inst_ty);
    let roundtrip = if raw_is_box && inst_sort != BoogieSort::Box {
        let reboxed = ctx.box_expr(coerced.clone(), inst_ty);
        Some(BoogieExpr::eq(reboxed, raw_expr.clone()))
    } else {
        None
    };
    let inner = param_value_constraint(ctx, &coerced, inst_ty, slot_tags, depth);
    match (roundtrip, inner) {
        (None, None) => None,
        (Some(rt), None) => Some(rt),
        (None, Some(c)) => Some(c),
        (Some(rt), Some(c)) => Some(BoogieExpr::and(rt, c)),
    }
}

fn param_seq_constraint(
    ctx: &mut LowerCtx<'_>,
    expr_val: &BoogieExpr,
    inner: &Ty,
    slot_tags: &HashMap<u32, BoogieExpr>,
    depth: usize,
) -> Option<BoogieExpr> {
    let idx_name = format!("$idx_p{depth}");
    let idx = BoogieExpr::var(&idx_name);
    let elem_box = BoogieExpr::app("Seq#Index", vec![expr_val.clone(), idx.clone()]);
    let elem_c = param_boxed_constraint(ctx, &elem_box, inner, slot_tags, depth + 1)?;
    let length = BoogieExpr::app("Seq#Length", vec![expr_val.clone()]);
    let range = expr::index_in_range(idx, length.clone());
    let elements = each_element(&(idx_name, BoogieSort::Int), &elem_box, &range, elem_c);
    let el_name = format!("$el_p{depth}");
    let el_var = BoogieExpr::var(&el_name);
    let witness = param_boxed_constraint(ctx, &el_var, inner, slot_tags, depth + 1).map(|wc| {
        let nonempty = BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), length);
        let inhabited = BoogieExpr::Quant {
            is_forall: false,
            vars: vec![(el_name, BoogieSort::Box)],
            triggers: Vec::new(),
            weight: None,
            body: Box::new(wc),
        };
        BoogieExpr::implies(nonempty, inhabited)
    });
    Some(match witness {
        Some(w) => BoogieExpr::and(elements, w),
        None => elements,
    })
}

fn param_value_constraint(
    ctx: &mut LowerCtx<'_>,
    expr_val: &BoogieExpr,
    ty: &Ty,
    slot_tags: &HashMap<u32, BoogieExpr>,
    depth: usize,
) -> Option<BoogieExpr> {
    if depth > MAX_FIELD_DEPTH {
        return None;
    }
    let ty = ty.unwrap_ghost();
    if !ty_has_slot(ty) {
        return ctx.slot_constraint_at(expr_val, ty, depth);
    }
    match ty {
        Ty::TypeParam { id, .. } => {
            let tag = slot_tags.get(id)?;
            Some(BoogieExpr::app(
                super::instance::IS_TYPE,
                vec![ctx.box_expr(expr_val.clone(), ty), tag.clone()],
            ))
        }
        Ty::Seq(inner) => param_seq_constraint(ctx, expr_val, inner, slot_tags, depth),
        Ty::Set(inner) => {
            let el_name = format!("$el_p{depth}");
            let el_var = BoogieExpr::var(&el_name);
            let elem_c = param_boxed_constraint(ctx, &el_var, inner, slot_tags, depth + 1)?;
            let member = BoogieExpr::app("Set#Contains", vec![expr_val.clone(), el_var]);
            Some(each_element(
                &(el_name, BoogieSort::Box),
                &member,
                &member,
                elem_c,
            ))
        }
        Ty::MultiSet(inner) => {
            let el_name = format!("$el_p{depth}");
            let el_var = BoogieExpr::var(&el_name);
            let elem_c = param_boxed_constraint(ctx, &el_var, inner, slot_tags, depth + 1)?;
            let count = BoogieExpr::app("MapSelect", vec![expr_val.clone(), el_var]);
            let pos = BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), count.clone());
            Some(each_element(
                &(el_name, BoogieSort::Box),
                &count,
                &pos,
                elem_c,
            ))
        }
        Ty::Tuple(elems) if elems.is_empty() || elems.len() >= 2 => {
            ctx.ensure_tuple_arity(elems.len());
            let mut acc =
                BoogieExpr::app(format!("$Is_Tuple{}", elems.len()), vec![expr_val.clone()]);
            for (i, e_ty) in elems.iter().enumerate() {
                let proj = BoogieExpr::app(
                    format!("_System.Tuple{}._{i}", elems.len()),
                    vec![expr_val.clone()],
                );
                if let Some(ec) = param_boxed_constraint(ctx, &proj, e_ty, slot_tags, depth + 1) {
                    acc = BoogieExpr::and(acc, ec);
                }
            }
            Some(acc)
        }
        Ty::Datatype { id, args, .. } => {
            let dt = ctx.datatypes_by_id.get(id).copied()?;
            if args.is_empty() || dt.type_params.len() != args.len() {
                return Some(BoogieExpr::app(
                    format!("$Is_{}", dt.boogie_name),
                    vec![expr_val.clone()],
                ));
            }
            let mut norm = Normalizer {
                ctx,
                slot_tags: Some(slot_tags),
                seen: HashMap::new(),
                tags: Vec::new(),
            };
            let template_args = norm.slice(args, 0)?;
            if norm.tags.is_empty() {
                return ctx.slot_constraint_at(expr_val, ty, depth);
            }
            let slot_count = norm.tags.len();
            let pred_name = ctx.intern_param_dt_pred(dt, template_args, slot_count);
            let mut call_args = Vec::with_capacity(1 + slot_count);
            call_args.push(expr_val.clone());
            call_args.extend(norm.tags);
            Some(BoogieExpr::app(pred_name, call_args))
        }
        _ => None,
    }
}

fn param_boxed_constraint(
    ctx: &mut LowerCtx<'_>,
    box_expr: &BoogieExpr,
    ty: &Ty,
    slot_tags: &HashMap<u32, BoogieExpr>,
    depth: usize,
) -> Option<BoogieExpr> {
    let sort = ctx.sort_of_ty(ty);
    if sort == BoogieSort::Box {
        param_value_constraint(ctx, box_expr, ty, slot_tags, depth)
    } else {
        let unboxed = ctx.unbox_expr(box_expr.clone(), ty);
        let roundtrip = BoogieExpr::eq(ctx.box_expr(unboxed.clone(), ty), box_expr.clone());
        match param_value_constraint(ctx, &unboxed, ty, slot_tags, depth) {
            Some(c) => Some(BoogieExpr::and(roundtrip, c)),
            None => Some(roundtrip),
        }
    }
}
