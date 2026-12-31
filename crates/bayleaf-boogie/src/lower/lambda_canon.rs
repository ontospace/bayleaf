use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::hash::BuildHasher;

use bayleaf_resolve::{
    LocalId, Ty, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
    VarDeclHir,
};
use bayleaf_syntax::CompKind;

use crate::ir::ast::BoogieExpr;
use crate::lower::{LowerCtx, UNKNOWN_TYPE, canonical_ty_key};

/// Alpha-canonical structural key for lifted lambda handles.
///
/// Lambda expressions that differ only in source span, bound parameter names/IDs,
/// or captured variable IDs produce the same key so Boogie reuses a single
/// `LambdaHandle` function symbol (needed e.g. for `ensures` vs body assertions
/// and across generic lemma invocations).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LambdaCanonKey {
    sig_and_body: String,
    cap_this: bool,
    uses_heap: bool,
    cap_ly: bool,
    type_tag_vars: Vec<String>,
}

/// Alpha-canonical structural key for lifted set/map comprehension symbols.
///
/// Matches comprehensions that differ only in source span, bound variable IDs,
/// or captured variable IDs so Boogie reuses a single `Comp_*` function symbol
/// (needed for `DafnySet` uninterpreted sort equality across lemmas and calls).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CompCanonKey {
    kind_and_body: String,
    cap_this: bool,
    uses_heap: bool,
    cap_ly: bool,
    type_tag_vars: Vec<String>,
}

/// Collects free captured locals from a comprehension's parts in deterministic first-use AST order.
pub(crate) fn collect_comp_captures_ordered<S: BuildHasher>(
    binders: &[VarDeclHir],
    exprs: [Option<&TypedExpr>; 3],
    env: &HashMap<LocalId, BoogieExpr, S>,
) -> Vec<(LocalId, (BoogieExpr, Ty))> {
    let mut bound: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    for e in exprs.into_iter().flatten() {
        collect_expr_ordered(e, &mut bound, env, &mut seen, &mut out);
    }
    out
}

/// Builds an alpha-canonical [`CompCanonKey`] for the given lifted set/map comprehension.
#[allow(clippy::too_many_arguments)]
pub(crate) fn make_comp_canon_key(
    ctx: &LowerCtx<'_>,
    kind: CompKind,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    term: Option<&TypedExpr>,
    map_val: Option<&TypedExpr>,
    captured: &[(LocalId, (BoogieExpr, Ty))],
    cap_this: bool,
    uses_heap: bool,
    cap_ly: bool,
    type_tag_vars: Vec<String>,
) -> CompCanonKey {
    let mut enc = CanonEncoder {
        ctx,
        cap_slots: captured
            .iter()
            .enumerate()
            .map(|(i, (lid, _))| (*lid, i))
            .collect(),
        binders: HashMap::new(),
        next_depth: 0,
        nat_is_distinct: false,
        buf: String::with_capacity(256),
    };
    let tag = match kind {
        CompKind::Set => "set",
        CompKind::Iset => "iset",
        CompKind::Map => "map",
        CompKind::Imap => "imap",
    };
    let _ = write!(enc.buf, "(comp {tag}");
    if cap_this {
        let _ = write!(enc.buf, " this:{:?}", ctx.cur_this_sort);
    }
    for (_, (_, cty)) in captured {
        enc.push_str(" :");
        enc.push_ty_key(normalize_cap_ty(cty));
    }
    enc.push_str(" | ");
    for b in binders {
        enc.push_binder(b.id, &b.ty);
        match b.ty {
            Ty::Nat => enc.push_str(":N"),
            Ty::Subset { id, .. } => {
                let _ = write!(enc.buf, ":S{}", id.0);
            }
            _ => {}
        }
    }
    for (label, expr) in [(" range[", range), (" term[", term), (" val[", map_val)] {
        enc.push_str(label);
        if let Some(e) = expr {
            enc.encode_expr(e);
        }
        enc.push_str("]");
    }
    enc.push_str(")");

    CompCanonKey {
        kind_and_body: enc.buf,
        cap_this,
        uses_heap,
        cap_ly,
        type_tag_vars,
    }
}

/// Collects free captured locals from a lambda's specs and body in deterministic first-use AST order.
pub(crate) fn collect_captures_ordered<S: BuildHasher>(
    params: &[VarDeclHir],
    requires: &[TypedExpr],
    reads: &[TypedExpr],
    body: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr, S>,
) -> Vec<(LocalId, (BoogieExpr, Ty))> {
    let mut bound: HashSet<LocalId> = params.iter().map(|p| p.id).collect();
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    for r in requires {
        collect_expr_ordered(r, &mut bound, env, &mut seen, &mut out);
    }
    for r in reads {
        collect_expr_ordered(r, &mut bound, env, &mut seen, &mut out);
    }
    collect_expr_ordered(body, &mut bound, env, &mut seen, &mut out);
    out
}

/// Builds an alpha-canonical [`LambdaCanonKey`] for the given lifted lambda.
#[allow(clippy::too_many_arguments)]
pub(crate) fn make_lambda_canon_key(
    ctx: &LowerCtx<'_>,
    params: &[VarDeclHir],
    requires: &[TypedExpr],
    reads: &[TypedExpr],
    body: &TypedExpr,
    ret_ty: &Ty,
    captured: &[(LocalId, (BoogieExpr, Ty))],
    cap_this: bool,
    uses_heap: bool,
    cap_ly: bool,
    type_tag_vars: Vec<String>,
) -> LambdaCanonKey {
    let mut enc = CanonEncoder {
        ctx,
        cap_slots: captured
            .iter()
            .enumerate()
            .map(|(i, (lid, _))| (*lid, i))
            .collect(),
        binders: HashMap::new(),
        next_depth: 0,
        nat_is_distinct: false,
        buf: String::with_capacity(256),
    };
    enc.push_str("(lam ");
    enc.push_ty_key(ret_ty);
    for (_, (_, cty)) in captured {
        enc.push_str(" :");
        enc.push_ty_key(normalize_cap_ty(cty));
    }
    enc.push_str(" | ");
    for p in params {
        enc.push_binder(p.id, &p.ty);
        match p.ty {
            Ty::Nat => enc.push_str(":N"),
            Ty::Subset { id, .. } => {
                let _ = write!(enc.buf, ":S{}", id.0);
            }
            _ => {}
        }
    }
    enc.push_str(" req[");
    for r in requires {
        enc.encode_expr(r);
    }
    enc.push_str("] reads[");
    for r in reads {
        enc.encode_expr(r);
    }
    enc.push_str("] body[");
    enc.encode_expr(body);
    enc.push_str("])");

    LambdaCanonKey {
        sig_and_body: enc.buf,
        cap_this,
        uses_heap,
        cap_ly,
        type_tag_vars,
    }
}

/// Adds `ids` to `bound`, returning those that were newly added.
fn bind(bound: &mut HashSet<LocalId>, ids: impl IntoIterator<Item = LocalId>) -> Vec<LocalId> {
    ids.into_iter().filter(|id| bound.insert(*id)).collect()
}

fn unbind(bound: &mut HashSet<LocalId>, added: &[LocalId]) {
    for id in added {
        bound.remove(id);
    }
}

#[allow(clippy::too_many_lines)]
fn collect_expr_ordered<S: BuildHasher>(
    expr: &TypedExpr,
    bound: &mut HashSet<LocalId>,
    env: &HashMap<LocalId, BoogieExpr, S>,
    seen: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, (BoogieExpr, Ty))>,
) {
    match &expr.kind {
        TypedExprKind::Local(id, _) => {
            if !bound.contains(id)
                && let Some(val) = env.get(id)
                && seen.insert(*id)
            {
                out.push((*id, (val.clone(), expr.ty.clone())));
            }
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for r in rhs {
                collect_expr_ordered(r, bound, env, seen, out);
            }
            let added = bind(bound, vars.iter().map(|v| v.id));
            collect_expr_ordered(body, bound, env, seen, out);
            unbind(bound, &added);
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            let added = bind(bound, binders.iter().map(|b| b.id));
            if let Some(r) = range {
                collect_expr_ordered(r, bound, env, seen, out);
            }
            collect_expr_ordered(body, bound, env, seen, out);
            for tg in triggers {
                for t in tg {
                    collect_expr_ordered(t, bound, env, seen, out);
                }
            }
            unbind(bound, &added);
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            let added = bind(bound, params.iter().map(|p| p.id));
            for r in requires {
                collect_expr_ordered(r, bound, env, seen, out);
            }
            for r in reads {
                collect_expr_ordered(r, bound, env, seen, out);
            }
            collect_expr_ordered(body, bound, env, seen, out);
            unbind(bound, &added);
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            ..
        } => {
            let added = bind(bound, binders.iter().map(|b| b.id));
            if let Some(r) = range {
                collect_expr_ordered(r, bound, env, seen, out);
            }
            if let Some(t) = term {
                collect_expr_ordered(t, bound, env, seen, out);
            }
            if let Some(v) = map_val {
                collect_expr_ordered(v, bound, env, seen, out);
            }
            unbind(bound, &added);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_expr_ordered(scrutinee, bound, env, seen, out);
            for c in cases {
                let mut pat_ids = HashSet::new();
                collect_pattern_ids(&c.pattern, &mut pat_ids);
                let added = bind(bound, pat_ids);
                collect_expr_ordered(&c.body, bound, env, seen, out);
                unbind(bound, &added);
            }
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            collect_stmt_ordered(stmt, bound, env, seen, out);
            collect_expr_ordered(inner, bound, env, seen, out);
        }
        _ => collect_expr_simple_children(expr, bound, env, seen, out),
    }
}

#[allow(clippy::too_many_lines)]
fn collect_expr_simple_children<S: BuildHasher>(
    expr: &TypedExpr,
    bound: &mut HashSet<LocalId>,
    env: &HashMap<LocalId, BoogieExpr, S>,
    seen: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, (BoogieExpr, Ty))>,
) {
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
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            collect_expr_ordered(e, bound, env, seen, out);
        }
        TypedExprKind::Binary { left, right, .. } => {
            collect_expr_ordered(left, bound, env, seen, out);
            collect_expr_ordered(right, bound, env, seen, out);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_expr_ordered(k, bound, env, seen, out);
            collect_expr_ordered(left, bound, env, seen, out);
            collect_expr_ordered(right, bound, env, seen, out);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_expr_ordered(first, bound, env, seen, out);
            for (_, r) in ops {
                collect_expr_ordered(r, bound, env, seen, out);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                collect_expr_ordered(k, bound, env, seen, out);
            }
            if let Some(r) = receiver {
                collect_expr_ordered(r, bound, env, seen, out);
            }
            for a in args {
                collect_expr_ordered(a, bound, env, seen, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_expr_ordered(callee, bound, env, seen, out);
            for a in args {
                collect_expr_ordered(a, bound, env, seen, out);
            }
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. }
        | TypedExprKind::Unchanged { exprs: xs, .. }
        | TypedExprKind::NewObject { args: xs, .. } => {
            for x in xs {
                collect_expr_ordered(x, bound, env, seen, out);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            collect_expr_ordered(len, bound, env, seen, out);
            collect_expr_ordered(init, bound, env, seen, out);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_expr_ordered(k, bound, env, seen, out);
                collect_expr_ordered(v, bound, env, seen, out);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_expr_ordered(receiver, bound, env, seen, out);
            for (_, v) in updates {
                collect_expr_ordered(v, bound, env, seen, out);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_expr_ordered(receiver, bound, env, seen, out);
            for i in indices {
                collect_expr_ordered(i, bound, env, seen, out);
            }
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                collect_expr_ordered(r, bound, env, seen, out);
            }
            for i in indices {
                collect_expr_ordered(i, bound, env, seen, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            collect_expr_ordered(receiver, bound, env, seen, out);
            collect_expr_ordered(index, bound, env, seen, out);
            collect_expr_ordered(value, bound, env, seen, out);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_expr_ordered(receiver, bound, env, seen, out);
            if let Some(s) = start {
                collect_expr_ordered(s, bound, env, seen, out);
            }
            if let Some(e) = end {
                collect_expr_ordered(e, bound, env, seen, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_ordered(cond, bound, env, seen, out);
            collect_expr_ordered(then_branch, bound, env, seen, out);
            collect_expr_ordered(else_branch, bound, env, seen, out);
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                collect_expr_ordered(d, bound, env, seen, out);
            }
            if let Some(i) = init {
                collect_expr_ordered(i, bound, env, seen, out);
            }
        }
        _ => {}
    }
}

fn collect_stmt_ordered<S: BuildHasher>(
    stmt: &TypedStmt,
    bound: &mut HashSet<LocalId>,
    env: &HashMap<LocalId, BoogieExpr, S>,
    seen: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, (BoogieExpr, Ty))>,
) {
    match &stmt.kind {
        TypedStmtKind::Block(ss) | TypedStmtKind::Opaque { body: ss, .. } => {
            for s in ss {
                collect_stmt_ordered(s, bound, env, seen, out);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            collect_stmt_ordered(inner, bound, env, seen, out);
        }
        TypedStmtKind::VarDecl { vars, init } => {
            match init {
                Some(TypedVarInit::Assign(rs)) => {
                    for r in rs {
                        if let bayleaf_resolve::TypedAssignRhs::Expr(e) = r {
                            collect_expr_ordered(e, bound, env, seen, out);
                        }
                    }
                }
                Some(TypedVarInit::SuchThat { predicate, .. }) => {
                    collect_expr_ordered(predicate, bound, env, seen, out);
                }
                None => {}
            }
            for v in vars {
                bound.insert(v.id);
            }
        }
        TypedStmtKind::Assert { expr, .. }
        | TypedStmtKind::Assume { expr, .. }
        | TypedStmtKind::AssumeWf { expr }
        | TypedStmtKind::ExprStmt(expr) => {
            collect_expr_ordered(expr, bound, env, seen, out);
        }
        TypedStmtKind::MethodCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                collect_expr_ordered(k, bound, env, seen, out);
            }
            if let Some(r) = receiver {
                collect_expr_ordered(r, bound, env, seen, out);
            }
            for a in args {
                collect_expr_ordered(a, bound, env, seen, out);
            }
        }
        _ => {}
    }
}

fn collect_pattern_ids(pat: &TypedPattern, out: &mut HashSet<LocalId>) {
    match pat {
        TypedPattern::Var(v) => {
            out.insert(v.id);
        }
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                collect_pattern_ids(a, out);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            collect_pattern_ids(left, out);
            collect_pattern_ids(right, out);
        }
        _ => {}
    }
}

fn normalize_cap_ty(ty: &Ty) -> &Ty {
    if matches!(ty, Ty::Nat) { &Ty::Int } else { ty }
}

struct CanonEncoder<'a> {
    ctx: &'a LowerCtx<'a>,
    cap_slots: HashMap<LocalId, usize>,
    binders: HashMap<LocalId, usize>,
    next_depth: usize,
    nat_is_distinct: bool,
    buf: String,
}

impl CanonEncoder<'_> {
    fn push_str(&mut self, s: &str) {
        self.buf.push_str(s);
    }

    fn push_ty_key(&mut self, ty: &Ty) {
        let resolved = self.ctx.substitute_active_tys(ty);
        self.push_resolved_ty_key(&resolved);
    }

    fn push_unary_ty_key(&mut self, prefix: &str, inner: &Ty) {
        self.buf.push_str(prefix);
        self.push_resolved_ty_key(inner);
        self.buf.push(')');
    }

    fn push_binary_ty_key(&mut self, prefix: &str, first: &Ty, second: &Ty) {
        self.buf.push_str(prefix);
        self.push_resolved_ty_key(first);
        self.buf.push(',');
        self.push_resolved_ty_key(second);
        self.buf.push(')');
    }

    fn push_resolved_ty_key(&mut self, ty: &Ty) {
        match ty {
            Ty::TypeParam { id, .. } => {
                if let Some(tag_expr) = self.ctx.active_type_param_tags.get(id)
                    && !matches!(tag_expr, BoogieExpr::IntLit(_))
                    && !matches!(tag_expr, BoogieExpr::App(f, _) if f == UNKNOWN_TYPE)
                {
                    let _ = write!(self.buf, "Ttag({tag_expr:?})");
                } else {
                    self.buf.push_str(&canonical_ty_key(ty));
                }
            }
            Ty::Seq(inner) => self.push_unary_ty_key("Seq(", inner),
            Ty::Set(inner) => self.push_unary_ty_key("Set(", inner),
            Ty::ISet(inner) => self.push_unary_ty_key("ISet(", inner),
            Ty::MultiSet(inner) => self.push_unary_ty_key("MSet(", inner),
            Ty::Ghost(inner) => self.push_unary_ty_key("Ghost(", inner),
            Ty::Map(k, v) => self.push_binary_ty_key("Map(", k, v),
            Ty::IMap(k, v) => self.push_binary_ty_key("IMap(", k, v),
            Ty::Array {
                dims,
                elem,
                nullable,
            } => self.push_unary_ty_key(&format!("Arr({dims},{nullable},"), elem),
            Ty::Tuple(es) => {
                self.buf.push_str("Tup(");
                self.push_resolved_ty_list(es);
                self.buf.push(')');
            }
            Ty::Arrow { params, ret, .. } => {
                self.buf.push_str("Arrow(");
                self.push_resolved_ty_list(params);
                self.buf.push_str("->");
                self.push_resolved_ty_key(ret);
                self.buf.push(')');
            }
            Ty::Datatype { id, args, .. } => {
                let _ = write!(self.buf, "Dt({},", id.0);
                self.push_resolved_ty_list(args);
                self.buf.push(')');
            }
            Ty::Opaque { id, args, .. } => {
                let _ = write!(self.buf, "Op({},", id.0);
                self.push_resolved_ty_list(args);
                self.buf.push(')');
            }
            Ty::Class {
                id, args, nullable, ..
            } => {
                let _ = write!(self.buf, "Cls({},{nullable},", id.0);
                self.push_resolved_ty_list(args);
                self.buf.push(')');
            }
            Ty::Trait {
                id, args, nullable, ..
            } => {
                let _ = write!(self.buf, "Tr({},{nullable},", id.0);
                self.push_resolved_ty_list(args);
                self.buf.push(')');
            }
            Ty::Nat if !self.nat_is_distinct => self.buf.push('I'),
            Ty::Subset { base, .. } => self.push_resolved_ty_key(base),
            _ => self.buf.push_str(&canonical_ty_key(ty)),
        }
    }

    fn push_resolved_ty_list(&mut self, tys: &[Ty]) {
        for (i, t) in tys.iter().enumerate() {
            if i > 0 {
                self.buf.push(',');
            }
            self.push_resolved_ty_key(t);
        }
    }

    fn push_binder(&mut self, id: LocalId, ty: &Ty) -> Option<usize> {
        let slot = self.next_depth;
        self.next_depth += 1;
        let _ = write!(self.buf, "(b{slot}:");
        self.push_ty_key(ty);
        self.buf.push(')');
        self.binders.insert(id, slot)
    }

    /// Runs `encode` with `vars` bound, then restores the outer bindings.
    fn with_binders(&mut self, vars: &[VarDeclHir], encode: impl FnOnce(&mut Self)) {
        let prev: Vec<(LocalId, Option<usize>)> = vars
            .iter()
            .map(|v| (v.id, self.push_binder(v.id, &v.ty)))
            .collect();
        encode(self);
        for (id, old) in prev {
            if let Some(old) = old {
                self.binders.insert(id, old);
            } else {
                self.binders.remove(&id);
            }
        }
    }

    /// Encodes each of `exprs` preceded by a space.
    fn encode_spaced(&mut self, exprs: &[TypedExpr]) {
        for e in exprs {
            self.buf.push(' ');
            self.encode_expr(e);
        }
    }

    fn encode_indices(&mut self, indices: &[TypedExpr]) {
        for i in indices {
            self.buf.push('[');
            self.encode_expr(i);
            self.buf.push(']');
        }
    }

    /// Encodes the type arguments of a member. They select its value, so `nat` and `int` differ.
    fn push_type_args(&mut self, type_args: &[Ty]) {
        let prev = std::mem::replace(&mut self.nat_is_distinct, true);
        self.buf.push('[');
        for ta in type_args {
            self.push_ty_key(ta);
            self.buf.push(',');
        }
        self.buf.push(']');
        self.nat_is_distinct = prev;
    }

    fn encode_expr(&mut self, expr: &TypedExpr) {
        self.buf.push('(');
        let enc_ty = if matches!(
            &expr.kind,
            TypedExprKind::Local(id, _)
                if !self.binders.contains_key(id) && self.cap_slots.contains_key(id)
        ) {
            normalize_cap_ty(&expr.ty)
        } else {
            &expr.ty
        };
        self.push_ty_key(enc_ty);
        self.buf.push(':');
        match &expr.kind {
            TypedExprKind::BoolLit(b) => {
                let _ = write!(self.buf, "bool:{b}");
            }
            TypedExprKind::IntLit(s) => {
                let _ = write!(self.buf, "int:{s}");
            }
            TypedExprKind::RealLit(s) => {
                let _ = write!(self.buf, "real:{s}");
            }
            TypedExprKind::CharLit(c, raw) => {
                let _ = write!(self.buf, "char:{c}:{raw:?}");
            }
            TypedExprKind::StringLit(s, raw) => {
                let _ = write!(self.buf, "str:{s:?}:{raw:?}");
            }
            TypedExprKind::Local(id, _) => {
                if let Some(lvl) = self.binders.get(id) {
                    let _ = write!(self.buf, "B{lvl}");
                } else if let Some(cap) = self.cap_slots.get(id) {
                    let _ = write!(self.buf, "C{cap}");
                } else {
                    let _ = write!(self.buf, "L{}", id.0);
                }
            }
            TypedExprKind::ConstRef(id, _, receiver, owner_args) => {
                let _ = write!(self.buf, "G{}", id.0);
                self.push_type_args(owner_args);
                if let Some(r) = receiver {
                    self.buf.push('.');
                    self.encode_expr(r);
                }
            }
            TypedExprKind::This => self.buf.push_str("this"),
            TypedExprKind::Null => self.buf.push_str("null"),
            TypedExprKind::Error => self.buf.push_str("err"),
            TypedExprKind::Unreachable => self.buf.push_str("unreach"),
            TypedExprKind::MemLoc {
                receiver,
                field,
                indices,
            } => {
                let _ = write!(self.buf, "mem:{field:?} ");
                if let Some(r) = receiver {
                    self.encode_expr(r);
                }
                self.encode_indices(indices);
            }
            _ => self.encode_expr_compound(expr),
        }
        self.buf.push(')');
    }

    #[allow(clippy::too_many_lines)]
    fn encode_expr_compound(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::Unary { op, expr: e } => {
                let _ = write!(self.buf, "un:{op:?} ");
                self.encode_expr(e);
            }
            TypedExprKind::Binary { op, left, right } => {
                let _ = write!(self.buf, "bin:{op:?} ");
                self.encode_expr(left);
                self.buf.push(' ');
                self.encode_expr(right);
            }
            TypedExprKind::PrefixEq {
                k,
                left,
                right,
                is_neq,
            } => {
                let _ = write!(self.buf, "peq:{is_neq} ");
                self.encode_expr(k);
                self.buf.push(' ');
                self.encode_expr(left);
                self.buf.push(' ');
                self.encode_expr(right);
            }
            TypedExprKind::FunctionCall {
                at_label,
                func,
                owner_args,
                type_args,
                receiver,
                args,
                prefix_k,
            } => {
                let _ = write!(self.buf, "call:{}", func.0);
                if let Some(label) = at_label {
                    let _ = write!(self.buf, "@{label}");
                }
                self.push_type_args(owner_args);
                self.push_type_args(type_args);
                if let Some(k) = prefix_k {
                    self.buf.push('#');
                    self.encode_expr(k);
                }
                if let Some(r) = receiver {
                    self.buf.push('.');
                    self.encode_expr(r);
                }
                self.encode_spaced(args);
            }
            TypedExprKind::Apply { callee, args }
            | TypedExprKind::ArrowRequires { callee, args }
            | TypedExprKind::ArrowReads { callee, args } => {
                let tag = match &expr.kind {
                    TypedExprKind::Apply { .. } => "apply ",
                    TypedExprKind::ArrowRequires { .. } => "req ",
                    _ => "reads ",
                };
                self.buf.push_str(tag);
                self.encode_expr(callee);
                self.encode_spaced(args);
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.buf.push_str("if ");
                self.encode_expr(cond);
                self.buf.push(' ');
                self.encode_expr(then_branch);
                self.buf.push(' ');
                self.encode_expr(else_branch);
            }
            TypedExprKind::Let {
                is_ghost,
                vars,
                is_such_that,
                rhs,
                body,
            } => {
                let _ = write!(self.buf, "let:{is_ghost}:{is_such_that}[");
                for r in rhs {
                    self.encode_expr(r);
                    self.buf.push(',');
                }
                self.buf.push(']');
                self.with_binders(vars, |enc| enc.encode_expr(body));
            }
            TypedExprKind::Quantifier {
                kind,
                binders,
                range,
                body,
                triggers,
                has_induction,
                ..
            } => {
                let _ = write!(self.buf, "q:{kind:?}:{has_induction}");
                self.with_binders(binders, |enc| {
                    if let Some(r) = range {
                        enc.buf.push('|');
                        enc.encode_expr(r);
                    }
                    for tg in triggers {
                        enc.buf.push('{');
                        for t in tg {
                            enc.encode_expr(t);
                        }
                        enc.buf.push('}');
                    }
                    enc.encode_expr(body);
                });
            }
            _ => self.encode_expr_containers(expr),
        }
    }

    #[allow(clippy::too_many_lines)]
    fn encode_expr_containers(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::DatatypeCtor {
                datatype,
                ctor_idx,
                type_args,
                args,
            } => {
                let _ = write!(self.buf, "ctor:{}:{ctor_idx}", datatype.0);
                self.push_type_args(type_args);
                self.encode_spaced(args);
            }
            TypedExprKind::DatatypeDiscriminator {
                receiver,
                datatype,
                ctor_idx,
            } => {
                let _ = write!(self.buf, "disc:{}:{ctor_idx} ", datatype.0);
                self.encode_expr(receiver);
            }
            TypedExprKind::DatatypeDestructor {
                receiver,
                datatype,
                field_name,
            } => {
                let _ = write!(self.buf, "dtor:{}:{field_name} ", datatype.0);
                self.encode_expr(receiver);
            }
            TypedExprKind::DatatypeUpdate {
                receiver,
                datatype,
                updates,
            } => {
                let _ = write!(self.buf, "dtupd:{} ", datatype.0);
                self.encode_expr(receiver);
                for (f, v) in updates {
                    let _ = write!(self.buf, " {f}=");
                    self.encode_expr(v);
                }
            }
            TypedExprKind::Tuple(xs)
            | TypedExprKind::SeqDisplay(xs)
            | TypedExprKind::MultiSetDisplay(xs) => {
                let tag = match &expr.kind {
                    TypedExprKind::Tuple(_) => "tup",
                    TypedExprKind::SeqDisplay(_) => "seq",
                    _ => "mset",
                };
                self.buf.push_str(tag);
                self.encode_spaced(xs);
            }
            TypedExprKind::SetDisplay { is_iset, elems } => {
                let _ = write!(self.buf, "set:{is_iset}");
                self.encode_spaced(elems);
            }
            TypedExprKind::MapDisplay { is_imap, entries } => {
                let _ = write!(self.buf, "map:{is_imap}");
                for (k, v) in entries {
                    self.buf.push(' ');
                    self.encode_expr(k);
                    self.buf.push_str("=>");
                    self.encode_expr(v);
                }
            }
            TypedExprKind::SeqComprehension { len, init } => {
                self.buf.push_str("seqcomp ");
                self.encode_expr(len);
                self.buf.push(' ');
                self.encode_expr(init);
            }
            TypedExprKind::Index { receiver, indices } => {
                self.buf.push_str("idx ");
                self.encode_expr(receiver);
                self.encode_indices(indices);
            }
            TypedExprKind::IndexUpdate {
                receiver,
                index,
                value,
            } => {
                self.buf.push_str("idxu ");
                self.encode_expr(receiver);
                self.buf.push(' ');
                self.encode_expr(index);
                self.buf.push(' ');
                self.encode_expr(value);
            }
            TypedExprKind::Slice {
                receiver,
                start,
                end,
            } => {
                self.buf.push_str("slice ");
                self.encode_expr(receiver);
                if let Some(s) = start {
                    self.buf.push_str(" s:");
                    self.encode_expr(s);
                }
                if let Some(e) = end {
                    self.buf.push_str(" e:");
                    self.encode_expr(e);
                }
            }
            TypedExprKind::TupleIndex { receiver, index } => {
                let _ = write!(self.buf, "tidx:{index} ");
                self.encode_expr(receiver);
            }
            TypedExprKind::MapMember { receiver, member } => {
                let _ = write!(self.buf, "mm:{member:?} ");
                self.encode_expr(receiver);
            }
            TypedExprKind::Cardinality(e)
            | TypedExprKind::MultiSetFrom(e)
            | TypedExprKind::RealFloor(e)
            | TypedExprKind::Allocated(e)
            | TypedExprKind::Assigned(e) => {
                let tag = match &expr.kind {
                    TypedExprKind::Cardinality(_) => "card ",
                    TypedExprKind::MultiSetFrom(_) => "mfrom ",
                    TypedExprKind::RealFloor(_) => "floor ",
                    _ => "alloc ",
                };
                self.buf.push_str(tag);
                self.encode_expr(e);
            }
            TypedExprKind::Cast { expr: e, to } => {
                self.buf.push_str("cast:");
                self.push_ty_key(to);
                self.buf.push(' ');
                self.encode_expr(e);
            }
            TypedExprKind::IsType { expr: e, target } => {
                self.buf.push_str("is:");
                self.push_ty_key(target);
                self.buf.push(' ');
                self.encode_expr(e);
            }
            TypedExprKind::FieldRead {
                receiver,
                owner,
                field,
            } => {
                let _ = write!(self.buf, "fld:{}:{field} ", owner.map_or(0, |o| o.0));
                self.encode_expr(receiver);
            }
            TypedExprKind::Old { at_label, expr: e } => {
                let _ = write!(self.buf, "old:{at_label:?} ");
                self.encode_expr(e);
            }
            TypedExprKind::Fresh { at_label, expr: e } => {
                let _ = write!(self.buf, "fresh:{at_label:?} ");
                self.encode_expr(e);
            }
            TypedExprKind::ArrayLength { receiver, dim } => {
                let _ = write!(self.buf, "alen:{dim} ");
                self.encode_expr(receiver);
            }
            TypedExprKind::Lambda {
                params,
                requires,
                reads,
                reads_star,
                body,
            } => {
                let _ = write!(self.buf, "lam:{reads_star}");
                self.with_binders(params, |enc| {
                    for e in requires.iter().chain(reads) {
                        enc.encode_expr(e);
                    }
                    enc.encode_expr(body);
                });
            }
            TypedExprKind::SetComprehension {
                kind,
                binders,
                range,
                term,
                map_val,
                ..
            } => {
                let _ = write!(self.buf, "scomp:{kind:?}");
                self.with_binders(binders, |enc| {
                    for e in [range, term, map_val].into_iter().flatten() {
                        enc.encode_expr(e);
                    }
                });
            }
            TypedExprKind::Unchanged {
                at_label, exprs, ..
            } => {
                let _ = write!(self.buf, "unch:{at_label:?}");
                for e in exprs {
                    self.encode_expr(e);
                }
            }
            _ => {
                let _ = write!(self.buf, "other");
            }
        }
    }
}
