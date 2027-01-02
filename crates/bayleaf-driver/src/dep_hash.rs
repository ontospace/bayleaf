use std::collections::{BTreeSet, HashMap, VecDeque};

use bayleaf_core::{DafnyOptions, FunctionSyntax, GeneralTraits, QuantifierSyntax, Sha256};
use bayleaf_resolve::{
    ConstHir, DefId, FieldHir, FunctionHir, LocalId, MapMemberKind, MethodHir, ResolvedProgram,
    SpecClauseHir, SpecKind, Ty, TypeParamHir, TypedAssignLhs, TypedAssignRhs, TypedCalcLine,
    TypedDecreases, TypedExpr, TypedExprKind, TypedMatchCaseExpr, TypedMatchCaseStmt, TypedPattern,
    TypedStmt, TypedStmtKind, TypedVarInit, TypedWitness, VarDeclHir,
};

/// Span-free, dependency-aware member hashes keyed by canonical `boogie_name`.
#[derive(Debug, Clone, Default)]
pub struct MemberDepHashes {
    by_boogie_name: HashMap<String, String>,
}

impl MemberDepHashes {
    /// Strip known `CheckWellformed$$` / `Impl$$` procedure prefixes.
    #[must_use]
    pub fn strip_proc_prefix(proc_name: &str) -> &str {
        proc_name
            .strip_prefix("CheckWellformed$$")
            .or_else(|| proc_name.strip_prefix("Impl$$"))
            .unwrap_or(proc_name)
    }

    /// Look up the transitive dependency hash for a `BoogieProc` name.
    ///
    /// Strips known `CheckWellformed$$` / `Impl$$` procedure prefixes.
    #[must_use]
    pub fn lookup_proc(&self, proc_name: &str) -> Option<&str> {
        self.by_boogie_name
            .get(Self::strip_proc_prefix(proc_name))
            .map(String::as_str)
    }

    /// Compute transitive dependency hashes only for members whose `boogie_name` is in `needed`.
    #[must_use]
    pub fn compute_for(
        prog: &ResolvedProgram,
        opts: &DafnyOptions,
        needed: &std::collections::HashSet<String>,
    ) -> Self {
        if needed.is_empty() {
            return Self::default();
        }
        let def_names = build_def_name_map(prog);
        let ambient = compute_ambient(prog, opts, &def_names);

        let reference_type_ids: BTreeSet<DefId> = prog
            .classes
            .iter()
            .map(|c| c.id)
            .chain(prog.traits.iter().map(|t| t.id))
            .collect();

        let functions: HashMap<DefId, (&FunctionHir, MemberSummary)> = prog
            .functions
            .iter()
            .map(|f| {
                let summary = summarize_function(
                    f,
                    &def_names,
                    &reference_type_ids,
                    prog.has_fuel_scope(f.span),
                );
                (f.id, (f, summary))
            })
            .collect();
        let methods: HashMap<DefId, MemberSummary> = prog
            .methods
            .iter()
            .map(|m| {
                (
                    m.id,
                    summarize_method(
                        m,
                        &def_names,
                        &reference_type_ids,
                        prog.has_fuel_scope(m.span),
                    ),
                )
            })
            .collect();
        let consts: HashMap<DefId, (&ConstHir, MemberSummary)> = prog
            .consts
            .iter()
            .map(|c| (c.id, (c, summarize_const(c, &def_names))))
            .collect();

        let graph = DepGraph {
            ambient,
            overrides: Overrides::new(prog),
            all_bodies_digest: compute_all_bodies_digest(prog, &functions, &consts),
            components: component_digests(prog),
            functions,
            methods,
            consts,
            def_names: &def_names,
        };

        // A partial proof cannot be reused for a whole member. The span-free digest
        // intentionally has no token positions, so it cannot describe an `{:only}` range.
        let cacheable = |id, span: bayleaf_core::Span| {
            prog.assertion_selections(span).next().is_none()
                && (!prog.verify_only_files.contains(&span.file.source())
                    || prog.verify_only_defs.contains(&id))
        };
        let mut by_boogie_name = HashMap::with_capacity(needed.len());
        for f in &prog.functions {
            if !needed.contains(&f.boogie_name) || !cacheable(f.id, f.span) {
                continue;
            }
            if let Some((_, summary)) = graph.functions.get(&f.id) {
                let digest = graph.transitive_digest(f.id, summary, f.scc_id, f.by_method_scc_id);
                by_boogie_name.insert(f.boogie_name.clone(), digest);
            }
        }
        for m in &prog.methods {
            if !needed.contains(&m.boogie_name) || !cacheable(m.id, m.span) {
                continue;
            }
            if let Some(summary) = graph.methods.get(&m.id) {
                let digest = graph.transitive_digest(m.id, summary, m.scc_id, None);
                by_boogie_name.insert(m.boogie_name.clone(), digest);
            }
        }

        Self { by_boogie_name }
    }
}

struct MemberSummary {
    interface_hash: [u8; 32],
    body_hash: [u8; 32],
    /// What the signature and the contract mention.
    interface_deps: BTreeSet<DefId>,
    direct_deps: BTreeSet<DefId>,
    direct_reveals: BTreeSet<DefId>,
    conservative_all_bodies: bool,
}

/// What the axioms about all types mention, for example the constraints of subset types.
struct Ambient {
    hash: [u8; 32],
    deps: BTreeSet<DefId>,
    reveals: BTreeSet<DefId>,
}

struct DepGraph<'a> {
    ambient: Ambient,
    overrides: Overrides,
    all_bodies_digest: [u8; 32],
    /// See [`component_digests`].
    components: HashMap<usize, [u8; 32]>,
    functions: HashMap<DefId, (&'a FunctionHir, MemberSummary)>,
    methods: HashMap<DefId, MemberSummary>,
    consts: HashMap<DefId, (&'a ConstHir, MemberSummary)>,
    def_names: &'a HashMap<DefId, String>,
}

struct HashCtx<'a> {
    h: Sha256,
    def_names: &'a HashMap<DefId, String>,
    locals: HashMap<LocalId, u32>,
    next_local: u32,
    tparams: HashMap<u32, u32>,
    next_tparam: u32,
    deps: BTreeSet<DefId>,
    reveals: BTreeSet<DefId>,
    conservative_all_bodies: bool,
}

impl<'a> HashCtx<'a> {
    fn new(def_names: &'a HashMap<DefId, String>) -> Self {
        Self {
            h: Sha256::new(),
            def_names,
            locals: HashMap::new(),
            next_local: 0,
            tparams: HashMap::new(),
            next_tparam: 0,
            deps: BTreeSet::new(),
            reveals: BTreeSet::new(),
            conservative_all_bodies: false,
        }
    }

    fn local_id(&mut self, id: LocalId) -> u32 {
        if let Some(&canon) = self.locals.get(&id) {
            return canon;
        }
        let canon = self.next_local;
        self.next_local = self.next_local.saturating_add(1);
        self.locals.insert(id, canon);
        canon
    }

    fn tparam_id(&mut self, id: u32) -> u32 {
        if let Some(&canon) = self.tparams.get(&id) {
            return canon;
        }
        let canon = self.next_tparam;
        self.next_tparam = self.next_tparam.saturating_add(1);
        self.tparams.insert(id, canon);
        canon
    }

    fn def_ref(&mut self, id: DefId) {
        self.deps.insert(id);
        if let Some(name) = self.def_names.get(&id) {
            self.h.update_u8(1);
            self.h.update_str(name);
        } else {
            self.h.update_u8(2);
            self.h.update_u32(id.0);
        }
    }

    fn opt<T>(&mut self, v: Option<T>, f: impl FnOnce(&mut Self, T)) {
        match v {
            None => self.h.update_u8(0),
            Some(v) => {
                self.h.update_u8(1);
                f(self, v);
            }
        }
    }

    fn seq<T>(&mut self, xs: &[T], mut f: impl FnMut(&mut Self, &T)) {
        self.h.update_usize(xs.len());
        for x in xs {
            f(self, x);
        }
    }

    fn opt_str(&mut self, s: Option<&str>) {
        self.opt(s, |ctx, v| ctx.h.update_str(v));
    }

    fn opt_u64(&mut self, v: Option<u64>) {
        self.opt(v, |ctx, n| ctx.h.update_u64(n));
    }

    fn opt_usize(&mut self, v: Option<usize>) {
        self.opt(v, |ctx, n| ctx.h.update_usize(n));
    }

    fn hash_type_param(&mut self, tp: &TypeParamHir) {
        let cid = self.tparam_id(tp.id);
        self.h.update_u32(cid);
        self.h.update_str(&tp.name);
        self.h.update_bool(tp.is_no_ref);
        self.h.update_bool(tp.is_auto_init);
        self.h.update_bool(tp.is_nonempty);
    }

    #[allow(clippy::too_many_lines)]
    fn hash_ty(&mut self, ty: &Ty) {
        match ty {
            Ty::Bool => self.h.update_u8(1),
            Ty::Int => self.h.update_u8(2),
            Ty::Nat => self.h.update_u8(3),
            Ty::Real => self.h.update_u8(4),
            Ty::Fp32 => self.h.update_u8(200),
            Ty::Fp64 => self.h.update_u8(201),
            Ty::Char => self.h.update_u8(5),
            Ty::Seq(t) => {
                self.h.update_u8(6);
                self.hash_ty(t);
            }
            Ty::Set(t) => {
                self.h.update_u8(7);
                self.hash_ty(t);
            }
            Ty::ISet(t) => {
                self.h.update_u8(8);
                self.hash_ty(t);
            }
            Ty::MultiSet(t) => {
                self.h.update_u8(9);
                self.hash_ty(t);
            }
            Ty::Map(k, v) => {
                self.h.update_u8(10);
                self.hash_ty(k);
                self.hash_ty(v);
            }
            Ty::IMap(k, v) => {
                self.h.update_u8(11);
                self.hash_ty(k);
                self.hash_ty(v);
            }
            Ty::Tuple(ts) => {
                self.h.update_u8(12);
                self.seq(ts, Self::hash_ty);
            }
            Ty::Ghost(t) => {
                self.h.update_u8(13);
                self.hash_ty(t);
            }
            Ty::Arrow { kind, params, ret } => {
                self.h.update_u8(14);
                self.h.update_str(&format!("{kind:?}"));
                self.seq(params, Self::hash_ty);
                self.hash_ty(ret);
            }
            Ty::Datatype { id, name, args } => {
                self.h.update_u8(15);
                self.def_ref(*id);
                self.h.update_str(name);
                self.seq(args, Self::hash_ty);
            }
            Ty::Subset {
                id,
                name,
                base,
                args,
            } => {
                self.h.update_u8(16);
                self.def_ref(*id);
                self.h.update_str(name);
                self.hash_ty(base);
                self.seq(args, Self::hash_ty);
            }
            Ty::Newtype { id, name, base } => {
                self.h.update_u8(17);
                self.def_ref(*id);
                self.h.update_str(name);
                self.hash_ty(base);
            }
            Ty::Opaque { id, name, args } => {
                self.h.update_u8(18);
                self.def_ref(*id);
                self.h.update_str(name);
                self.seq(args, Self::hash_ty);
            }
            Ty::Class {
                id,
                name,
                args,
                nullable,
            } => {
                self.h.update_u8(19);
                self.def_ref(*id);
                self.h.update_str(name);
                self.h.update_bool(*nullable);
                self.seq(args, Self::hash_ty);
            }
            Ty::Trait {
                id,
                name,
                args,
                nullable,
            } => {
                self.h.update_u8(20);
                self.def_ref(*id);
                self.h.update_str(name);
                self.h.update_bool(*nullable);
                self.seq(args, Self::hash_ty);
            }
            Ty::Array {
                dims,
                elem,
                nullable,
            } => {
                self.h.update_u8(21);
                self.h.update_usize(*dims);
                self.hash_ty(elem);
                self.h.update_bool(*nullable);
            }
            Ty::BitVec(w) => {
                self.h.update_u8(22);
                self.h.update_u32(*w);
            }
            Ty::Ordinal => self.h.update_u8(23),
            Ty::Field => self.h.update_u8(24),
            Ty::Object { nullable } => {
                self.h.update_u8(25);
                self.h.update_bool(*nullable);
            }
            Ty::TypeParam { id, name } => {
                self.h.update_u8(26);
                let cid = self.tparam_id(*id);
                self.h.update_u32(cid);
                self.h.update_str(name);
            }
            Ty::Proxy(p) => {
                self.h.update_u8(27);
                self.h.update_u32(*p);
            }
            Ty::Error => self.h.update_u8(28),
        }
    }

    fn hash_var_decl(&mut self, v: &VarDeclHir) {
        let cid = self.local_id(v.id);
        self.h.update_u32(cid);
        self.h.update_str(&v.name);
        self.hash_ty(&v.ty);
        self.h.update_bool(v.is_ghost);
        self.h.update_bool(v.is_assumption);
        self.h.update_bool(v.is_new);
        self.h.update_bool(v.is_older);
        self.opt(v.default.as_ref(), |ctx, def| ctx.hash_expr(def));
    }

    fn hash_spec(&mut self, s: &SpecClauseHir) {
        let tag = match s.kind {
            SpecKind::Requires => 1,
            SpecKind::Ensures => 2,
            SpecKind::Invariant => 3,
        };
        self.h.update_u8(tag);
        self.h.update_bool(s.is_free);
        self.opt_str(s.label.as_deref());
        self.opt_str(s.error_message.as_deref());
        self.hash_expr(&s.expr);
    }

    fn hash_decreases(&mut self, d: &TypedDecreases) {
        match d {
            TypedDecreases::Star(_) => self.h.update_u8(0),
            TypedDecreases::Expr(e) => {
                self.h.update_u8(1);
                self.hash_expr(e);
            }
        }
    }

    fn hash_witness(&mut self, w: &TypedWitness) {
        match w {
            TypedWitness::Default => self.h.update_u8(0),
            TypedWitness::Star => self.h.update_u8(1),
            TypedWitness::Expr(e) => {
                self.h.update_u8(2);
                self.hash_expr(e);
            }
            TypedWitness::Ghost(e) => {
                self.h.update_u8(3);
                self.hash_expr(e);
            }
        }
    }

    fn hash_pattern(&mut self, pat: &TypedPattern) {
        match pat {
            TypedPattern::Wildcard(ty, _) => {
                self.h.update_u8(1);
                self.hash_ty(ty);
            }
            TypedPattern::Var(v) => {
                self.h.update_u8(2);
                self.hash_var_decl(v);
            }
            TypedPattern::Lit(e) => {
                self.h.update_u8(3);
                self.hash_expr(e);
            }
            TypedPattern::Ctor {
                datatype,
                ctor_idx,
                type_args,
                args,
                ty,
                ..
            } => {
                self.h.update_u8(4);
                self.def_ref(*datatype);
                self.h.update_usize(*ctor_idx);
                self.seq(type_args, Self::hash_ty);
                self.seq(args, Self::hash_pattern);
                self.hash_ty(ty);
            }
            TypedPattern::Tuple { elems, ty, .. } => {
                self.h.update_u8(5);
                self.seq(elems, Self::hash_pattern);
                self.hash_ty(ty);
            }
            TypedPattern::Or {
                left, right, ty, ..
            } => {
                self.h.update_u8(6);
                self.hash_pattern(left);
                self.hash_pattern(right);
                self.hash_ty(ty);
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn hash_expr(&mut self, expr: &TypedExpr) {
        // A refining member assumes the inherited parts and proves its own.
        self.h.update_bool(expr.span.is_copy());
        self.hash_ty(&expr.ty);
        match &expr.kind {
            TypedExprKind::BoolLit(b) => {
                self.h.update_u8(1);
                self.h.update_bool(*b);
            }
            TypedExprKind::IntLit(s) => {
                self.h.update_u8(2);
                self.h.update_str(s);
            }
            TypedExprKind::RealLit(s) => {
                self.h.update_u8(3);
                self.h.update_str(s);
            }
            TypedExprKind::ApproxLit { text, is_neg } => {
                self.h.update_u8(200);
                self.h.update_u8(u8::from(*is_neg));
                self.h.update_str(text);
            }
            TypedExprKind::FpConst(k, c) => {
                self.h.update_u8(201);
                self.h.update_u8(*k as u8);
                self.h.update_u8(*c as u8);
            }
            TypedExprKind::FpBuiltin(k, op, args) => {
                self.h.update_u8(202);
                self.h.update_u8(*k as u8);
                self.h.update_u8(*op as u8);
                self.seq(args, Self::hash_expr);
            }
            TypedExprKind::CharLit(s, code) => {
                self.h.update_u8(4);
                self.h.update_str(s);
                self.opt(*code, |ctx, c| ctx.h.update_u32(u32::from(c)));
            }
            TypedExprKind::StringLit(s, units) => {
                self.h.update_u8(5);
                self.h.update_str(s);
                self.opt(units.as_deref(), |ctx, units| {
                    ctx.seq(units, |ctx, u| ctx.h.update_u32(u32::from(*u)));
                });
            }
            TypedExprKind::Local(id, name) => {
                self.h.update_u8(6);
                let cid = self.local_id(*id);
                self.h.update_u32(cid);
                self.h.update_str(name);
            }
            TypedExprKind::ConstRef(id, name, recv, owner_args) => {
                self.h.update_u8(7);
                self.def_ref(*id);
                self.h.update_str(name);
                self.hash_opt_expr(recv.as_deref());
                self.hash_tys(owner_args);
            }
            TypedExprKind::This => self.h.update_u8(8),
            TypedExprKind::Null => self.h.update_u8(9),
            TypedExprKind::Tuple(xs) => {
                self.h.update_u8(10);
                self.hash_exprs(xs);
            }
            TypedExprKind::TupleIndex { receiver, index } => {
                self.h.update_u8(11);
                self.hash_expr(receiver);
                self.h.update_usize(*index);
            }
            TypedExprKind::SeqDisplay(xs) => {
                self.h.update_u8(12);
                self.hash_exprs(xs);
            }
            TypedExprKind::SeqComprehension { len, init } => {
                self.h.update_u8(13);
                self.hash_expr(len);
                self.hash_expr(init);
            }
            TypedExprKind::SetDisplay { is_iset, elems } => {
                self.h.update_u8(14);
                self.h.update_bool(*is_iset);
                self.hash_exprs(elems);
            }
            TypedExprKind::MultiSetDisplay(xs) => {
                self.h.update_u8(15);
                self.hash_exprs(xs);
            }
            TypedExprKind::MultiSetFrom(e) => {
                self.h.update_u8(16);
                self.hash_expr(e);
            }
            TypedExprKind::MapDisplay { is_imap, entries } => {
                self.h.update_u8(17);
                self.h.update_bool(*is_imap);
                self.h.update_usize(entries.len());
                for (k, v) in entries {
                    self.hash_expr(k);
                    self.hash_expr(v);
                }
            }
            TypedExprKind::SetComprehension {
                kind,
                binders,
                range,
                term,
                map_val,
                triggers,
            } => {
                self.h.update_u8(18);
                self.h.update_str(&format!("{kind:?}"));
                self.seq(binders, Self::hash_var_decl);
                self.hash_opt_expr(range.as_deref());
                self.hash_opt_expr(term.as_deref());
                self.hash_opt_expr(map_val.as_deref());
                self.hash_triggers(triggers);
            }
            TypedExprKind::Cardinality(e) => {
                self.h.update_u8(19);
                self.hash_expr(e);
            }
            TypedExprKind::Unary { op, expr } => {
                self.h.update_u8(20);
                self.h.update_str(&format!("{op:?}"));
                self.hash_expr(expr);
            }
            TypedExprKind::Binary { op, left, right } => {
                self.h.update_u8(21);
                self.h.update_str(&format!("{op:?}"));
                self.hash_expr(left);
                self.hash_expr(right);
            }
            TypedExprKind::ChainedRel { first, ops } => {
                self.h.update_u8(22);
                self.hash_expr(first);
                self.h.update_usize(ops.len());
                for (op, e) in ops {
                    self.h.update_str(&format!("{op:?}"));
                    self.hash_expr(e);
                }
            }
            TypedExprKind::Cast { expr, to } => {
                self.h.update_u8(23);
                self.hash_expr(expr);
                self.hash_ty(to);
            }
            TypedExprKind::IsType { expr, target } => {
                self.h.update_u8(24);
                self.hash_expr(expr);
                self.hash_ty(target);
            }
            TypedExprKind::DatatypeCtor {
                datatype,
                ctor_idx,
                type_args,
                args,
            } => {
                self.h.update_u8(25);
                self.def_ref(*datatype);
                self.h.update_usize(*ctor_idx);
                self.hash_tys(type_args);
                self.hash_exprs(args);
            }
            TypedExprKind::DatatypeDiscriminator {
                receiver,
                datatype,
                ctor_idx,
            } => {
                self.h.update_u8(26);
                self.hash_expr(receiver);
                self.def_ref(*datatype);
                self.h.update_usize(*ctor_idx);
            }
            TypedExprKind::DatatypeDestructor {
                receiver,
                datatype,
                field_name,
            } => {
                self.h.update_u8(27);
                self.hash_expr(receiver);
                self.def_ref(*datatype);
                self.h.update_str(field_name);
            }
            TypedExprKind::DatatypeUpdate {
                receiver,
                datatype,
                updates,
            } => {
                self.h.update_u8(28);
                self.hash_expr(receiver);
                self.def_ref(*datatype);
                self.h.update_usize(updates.len());
                for (name, val) in updates {
                    self.h.update_str(name);
                    self.hash_expr(val);
                }
            }
            TypedExprKind::FunctionCall {
                at_label,
                func,
                owner_args,
                type_args,
                receiver,
                prefix_k,
                args,
            } => {
                self.h.update_u8(29);
                self.opt_str(at_label.as_deref());
                self.def_ref(*func);
                self.hash_tys(owner_args);
                self.hash_tys(type_args);
                self.hash_opt_expr(receiver.as_deref());
                self.hash_opt_expr(prefix_k.as_deref());
                self.hash_exprs(args);
            }
            TypedExprKind::PrefixEq {
                k,
                left,
                right,
                is_neq,
            } => {
                self.h.update_u8(30);
                self.hash_expr(k);
                self.hash_expr(left);
                self.hash_expr(right);
                self.h.update_bool(*is_neq);
            }
            TypedExprKind::Apply { callee, args } => {
                self.h.update_u8(31);
                self.hash_expr(callee);
                self.hash_exprs(args);
            }
            TypedExprKind::ArrowRequires { callee, args } => {
                self.h.update_u8(32);
                self.hash_expr(callee);
                self.hash_exprs(args);
            }
            TypedExprKind::ArrowReads { callee, args } => {
                self.h.update_u8(33);
                self.hash_expr(callee);
                self.hash_exprs(args);
            }
            TypedExprKind::Index { receiver, indices } => {
                self.h.update_u8(34);
                self.hash_expr(receiver);
                self.hash_exprs(indices);
            }
            TypedExprKind::IndexUpdate {
                receiver,
                index,
                value,
            } => {
                self.h.update_u8(35);
                self.hash_expr(receiver);
                self.hash_expr(index);
                self.hash_expr(value);
            }
            TypedExprKind::Slice {
                receiver,
                start,
                end,
            } => {
                self.h.update_u8(36);
                self.hash_expr(receiver);
                self.hash_opt_expr(start.as_deref());
                self.hash_opt_expr(end.as_deref());
            }
            TypedExprKind::MapMember { receiver, member } => {
                self.h.update_u8(37);
                self.hash_expr(receiver);
                let tag = match member {
                    MapMemberKind::Keys => 1,
                    MapMemberKind::Values => 2,
                    MapMemberKind::Items => 3,
                };
                self.h.update_u8(tag);
            }
            TypedExprKind::RealFloor(e) => {
                self.h.update_u8(38);
                self.hash_expr(e);
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.h.update_u8(39);
                self.hash_expr(cond);
                self.hash_expr(then_branch);
                self.hash_expr(else_branch);
            }
            TypedExprKind::Let {
                is_ghost,
                vars,
                is_such_that,
                rhs,
                body,
            } => {
                self.h.update_u8(40);
                self.h.update_bool(*is_ghost);
                self.h.update_bool(*is_such_that);
                self.seq(vars, Self::hash_var_decl);
                self.hash_exprs(rhs);
                self.hash_expr(body);
            }
            TypedExprKind::Match { scrutinee, cases } => {
                self.h.update_u8(41);
                self.hash_expr(scrutinee);
                self.h.update_usize(cases.len());
                for TypedMatchCaseExpr { pattern, body, .. } in cases {
                    self.hash_pattern(pattern);
                    self.hash_expr(body);
                }
            }
            TypedExprKind::Quantifier {
                kind,
                binders,
                range,
                body,
                triggers,
                has_induction,
                induction_disabled,
                no_split,
                allow_matching_loop,
                no_matching_loop_rewrite,
                no_auto_triggers,
            } => {
                self.h.update_u8(42);
                self.h.update_str(&format!("{kind:?}"));
                self.seq(binders, Self::hash_var_decl);
                self.hash_opt_expr(range.as_deref());
                self.hash_expr(body);
                self.hash_triggers(triggers);
                self.h.update_bool(*has_induction);
                self.h.update_bool(*induction_disabled);
                self.h.update_bool(*no_split);
                self.h.update_bool(*allow_matching_loop);
                self.h.update_bool(*no_matching_loop_rewrite);
                self.h.update_bool(*no_auto_triggers);
            }
            TypedExprKind::Lambda {
                params,
                requires,
                reads,
                reads_star,
                body,
            } => {
                self.h.update_u8(43);
                self.seq(params, Self::hash_var_decl);
                self.hash_exprs(requires);
                self.hash_exprs(reads);
                self.h.update_bool(*reads_star);
                self.hash_expr(body);
            }
            TypedExprKind::Old { at_label, expr } => {
                self.h.update_u8(44);
                self.opt_str(at_label.as_deref());
                self.hash_expr(expr);
            }
            TypedExprKind::Fresh { at_label, expr } => {
                self.h.update_u8(45);
                self.opt_str(at_label.as_deref());
                self.hash_expr(expr);
            }
            TypedExprKind::Allocated(e) => {
                self.h.update_u8(46);
                self.hash_expr(e);
            }
            TypedExprKind::Assigned(e) => {
                self.h.update_u8(56);
                self.hash_expr(e);
            }
            TypedExprKind::StmtExpr { stmt, expr } => {
                self.h.update_u8(47);
                self.hash_stmt(stmt);
                self.hash_expr(expr);
            }
            TypedExprKind::FieldRead {
                receiver,
                owner,
                field,
            } => {
                self.h.update_u8(48);
                self.hash_expr(receiver);
                self.opt(*owner, Self::def_ref);
                self.h.update_str(field);
            }
            TypedExprKind::MemLoc {
                receiver,
                field,
                indices,
            } => {
                self.h.update_u8(49);
                self.hash_opt_expr(receiver.as_deref());
                self.opt_str(field.as_deref());
                self.hash_exprs(indices);
            }
            TypedExprKind::ArrayLength { receiver, dim } => {
                self.h.update_u8(50);
                self.hash_expr(receiver);
                self.h.update_usize(*dim);
            }
            TypedExprKind::NewObject {
                class_id,
                ctor_id,
                type_args,
                args,
            } => {
                self.h.update_u8(51);
                self.opt(*class_id, Self::def_ref);
                self.opt(*ctor_id, Self::def_ref);
                self.hash_tys(type_args);
                self.hash_exprs(args);
            }
            TypedExprKind::NewArray {
                elem_ty,
                dims,
                init,
            } => {
                self.h.update_u8(52);
                self.hash_ty(elem_ty);
                self.hash_exprs(dims);
                self.hash_opt_expr(init.as_deref());
            }
            TypedExprKind::Unchanged { at_label, exprs } => {
                self.h.update_u8(53);
                self.opt_str(at_label.as_deref());
                self.hash_exprs(exprs);
            }
            TypedExprKind::Unreachable => self.h.update_u8(54),
            TypedExprKind::Error => self.h.update_u8(55),
        }
    }

    fn hash_assign_lhs(&mut self, lhs: &TypedAssignLhs) {
        match lhs {
            TypedAssignLhs::Local(id, name, ty, _) => {
                self.h.update_u8(1);
                let cid = self.local_id(*id);
                self.h.update_u32(cid);
                self.h.update_str(name);
                self.hash_ty(ty);
            }
            TypedAssignLhs::Field {
                receiver,
                owner,
                const_id,
                field,
                ty,
                ..
            } => {
                self.h.update_u8(2);
                self.hash_expr(receiver);
                self.opt(*owner, Self::def_ref);
                self.opt(*const_id, Self::def_ref);
                self.h.update_str(field);
                self.hash_ty(ty);
            }
            TypedAssignLhs::Index {
                receiver,
                indices,
                ty,
                ..
            } => {
                self.h.update_u8(3);
                self.hash_expr(receiver);
                self.hash_exprs(indices);
                self.hash_ty(ty);
            }
        }
    }

    fn hash_assign_rhs(&mut self, rhs: &TypedAssignRhs) {
        match rhs {
            TypedAssignRhs::Expr(e) => {
                self.h.update_u8(1);
                self.hash_expr(e);
            }
            TypedAssignRhs::Havoc(_) => self.h.update_u8(2),
        }
    }

    #[allow(clippy::too_many_lines)]
    fn hash_stmt(&mut self, stmt: &TypedStmt) {
        self.h.update_bool(stmt.span.is_copy());
        match &stmt.kind {
            TypedStmtKind::Block(xs) => {
                self.h.update_u8(1);
                self.hash_stmts(xs);
            }
            TypedStmtKind::ConstructorDivider => self.h.update_u8(28),
            TypedStmtKind::VarDecl { vars, init } => {
                self.h.update_u8(2);
                self.seq(vars, Self::hash_var_decl);
                match init {
                    None => self.h.update_u8(0),
                    Some(TypedVarInit::Assign(rhss)) => {
                        self.h.update_u8(1);
                        self.seq(rhss, Self::hash_assign_rhs);
                    }
                    Some(TypedVarInit::SuchThat {
                        predicate,
                        has_assume,
                    }) => {
                        self.h.update_u8(2);
                        self.h.update_bool(*has_assume);
                        self.hash_expr(predicate);
                    }
                }
            }
            TypedStmtKind::Assign { lhs, rhs } => {
                self.h.update_u8(3);
                self.seq(lhs, Self::hash_assign_lhs);
                self.seq(rhs, Self::hash_assign_rhs);
            }
            TypedStmtKind::AssignSuchThat { lhs, predicate } => {
                self.h.update_u8(4);
                self.seq(lhs, Self::hash_assign_lhs);
                self.hash_expr(predicate);
            }
            TypedStmtKind::MethodCall {
                at_label,
                method,
                owner_args,
                type_args,
                receiver,
                prefix_k,
                args,
                outs,
                by_block,
            } => {
                self.h.update_u8(5);
                self.opt_str(at_label.as_deref());
                self.def_ref(*method);
                self.hash_tys(owner_args);
                self.hash_tys(type_args);
                self.hash_opt_expr(receiver.as_ref());
                self.hash_opt_expr(prefix_k.as_deref());
                self.hash_exprs(args);
                self.seq(outs, Self::hash_assign_lhs);
                self.hash_opt_stmts(by_block.as_deref());
            }
            TypedStmtKind::ExprStmt(e) => {
                self.h.update_u8(6);
                self.hash_expr(e);
            }
            TypedStmtKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.h.update_u8(7);
                self.hash_opt_expr(cond.as_ref());
                self.hash_stmts(then_branch);
                self.opt(else_branch.as_deref(), Self::hash_stmt);
            }
            TypedStmtKind::IfCase { cases } => {
                self.h.update_u8(8);
                self.h.update_usize(cases.len());
                for (cond, body, _) in cases {
                    self.hash_expr(cond);
                    self.hash_stmts(body);
                }
            }
            TypedStmtKind::While {
                cond,
                invariants,
                decreases,
                modifies,
                body,
            } => {
                self.h.update_u8(9);
                self.hash_opt_expr(cond.as_ref());
                self.hash_specs(invariants);
                self.hash_decreases_list(decreases);
                self.hash_exprs(modifies);
                self.hash_opt_stmts(body.as_deref());
            }
            TypedStmtKind::For {
                var,
                start,
                dir,
                end,
                invariants,
                decreases,
                modifies,
                body,
            } => {
                self.h.update_u8(10);
                self.hash_var_decl(var);
                self.hash_expr(start);
                self.h.update_str(&format!("{dir:?}"));
                self.hash_opt_expr(end.as_ref());
                self.hash_specs(invariants);
                self.hash_decreases_list(decreases);
                self.hash_exprs(modifies);
                self.hash_opt_stmts(body.as_deref());
            }
            TypedStmtKind::Match { scrutinee, cases } => {
                self.h.update_u8(11);
                self.hash_expr(scrutinee);
                self.h.update_usize(cases.len());
                for TypedMatchCaseStmt { pattern, body, .. } in cases {
                    self.hash_pattern(pattern);
                    self.hash_stmts(body);
                }
            }
            TypedStmtKind::Assert {
                label,
                expr,
                by_block,
                is_split_here,
                is_focus,
                is_calc_step: _,
                is_contradiction,
                from_by_block,
                error_message,
            } => {
                self.h.update_u8(12);
                self.opt_str(label.as_deref());
                self.hash_expr(expr);
                self.hash_opt_stmts(by_block.as_deref());
                self.h.update_bool(*is_split_here);
                self.h.update_bool(*is_focus);
                self.h.update_bool(*is_contradiction);
                self.h.update_bool(*from_by_block);
                self.opt_str(error_message.as_deref());
            }
            TypedStmtKind::Assume {
                expr,
                assume_wf,
                origin,
            } => {
                self.h.update_u8(13);
                self.hash_expr(expr);
                self.h.update_bool(*assume_wf);
                self.h.update_u8(match origin {
                    bayleaf_resolve::AssumeOrigin::User => 0,
                    bayleaf_resolve::AssumeOrigin::AssumedAssert => 1,
                    bayleaf_resolve::AssumeOrigin::Synthetic => 2,
                    bayleaf_resolve::AssumeOrigin::NamedInduction => 3,
                    bayleaf_resolve::AssumeOrigin::CalcConclusion => 4,
                    bayleaf_resolve::AssumeOrigin::ForallConclusion => 5,
                });
            }
            TypedStmtKind::AssumeWf { expr } => {
                self.h.update_u8(14);
                self.hash_expr(expr);
            }
            TypedStmtKind::Expect { expr, msg } => {
                self.h.update_u8(15);
                self.hash_expr(expr);
                self.hash_opt_expr(msg.as_ref());
            }
            TypedStmtKind::Reveal {
                targets,
                consts,
                labels,
            } => {
                self.h.update_u8(16);
                if targets.is_empty() || !labels.is_empty() {
                    self.conservative_all_bodies = true;
                }
                self.h.update_usize(targets.len());
                for &t in targets {
                    self.reveals.insert(t);
                    self.def_ref(t);
                }
                self.hash_exprs(consts);
                self.h.update_usize(labels.len());
                for l in labels {
                    self.h.update_str(l);
                }
            }
            TypedStmtKind::Calc {
                default_op,
                default_op_k,
                lines,
            } => {
                self.h.update_u8(17);
                self.h.update_str(&format!("{default_op:?}"));
                self.hash_opt_expr(default_op_k.as_ref());
                self.h.update_usize(lines.len());
                for TypedCalcLine {
                    expr,
                    op,
                    op_k,
                    hints,
                    span: _,
                } in lines
                {
                    self.hash_expr(expr);
                    self.opt(op.as_ref(), |ctx, o| ctx.h.update_str(&format!("{o:?}")));
                    self.hash_opt_expr(op_k.as_ref());
                    self.seq(hints, |ctx, hint| ctx.hash_stmts(hint));
                }
            }
            TypedStmtKind::Forall {
                binders,
                range,
                ensures,
                body,
            } => {
                self.h.update_u8(18);
                self.seq(binders, Self::hash_var_decl);
                self.hash_opt_expr(range.as_ref());
                self.hash_exprs(ensures);
                self.hash_opt_stmts(body.as_deref());
            }
            TypedStmtKind::Return { values } => {
                self.h.update_u8(19);
                self.hash_exprs(values);
            }
            TypedStmtKind::Break { label, count } => {
                self.h.update_u8(20);
                self.opt_str(label.as_deref());
                self.h.update_usize(*count);
            }
            TypedStmtKind::Continue { label, count } => {
                self.h.update_u8(21);
                self.opt_str(label.as_deref());
                self.h.update_usize(*count);
            }
            TypedStmtKind::Label { label, stmt } => {
                self.h.update_u8(22);
                self.h.update_str(label);
                self.hash_stmt(stmt);
            }
            TypedStmtKind::Print(xs) => {
                self.h.update_u8(23);
                self.hash_exprs(xs);
            }
            TypedStmtKind::Yield(xs) => {
                self.h.update_u8(24);
                self.hash_exprs(xs);
            }
            TypedStmtKind::Hide { targets, hide_all } => {
                self.h.update_u8(25);
                self.conservative_all_bodies = true;
                self.h.update_bool(*hide_all);
                self.h.update_usize(targets.len());
                for &t in targets {
                    self.def_ref(t);
                }
            }
            TypedStmtKind::Modify {
                frames,
                is_block_start,
            } => {
                self.h.update_u8(27);
                self.h.update_bool(*is_block_start);
                self.hash_exprs(frames);
            }
            TypedStmtKind::Opaque {
                modifies,
                ensures,
                body,
            } => {
                self.h.update_u8(26);
                self.hash_exprs(modifies);
                self.hash_specs(ensures);
                self.hash_stmts(body);
            }
        }
    }

    fn hash_exprs(&mut self, xs: &[TypedExpr]) {
        self.seq(xs, Self::hash_expr);
    }

    fn hash_opt_expr(&mut self, x: Option<&TypedExpr>) {
        self.opt(x, Self::hash_expr);
    }

    fn hash_tys(&mut self, xs: &[Ty]) {
        self.seq(xs, Self::hash_ty);
    }

    fn hash_stmts(&mut self, xs: &[TypedStmt]) {
        self.seq(xs, Self::hash_stmt);
    }

    fn hash_opt_stmts(&mut self, xs: Option<&[TypedStmt]>) {
        self.opt(xs, Self::hash_stmts);
    }

    fn hash_specs(&mut self, xs: &[SpecClauseHir]) {
        self.seq(xs, Self::hash_spec);
    }

    fn hash_decreases_list(&mut self, xs: &[TypedDecreases]) {
        self.seq(xs, Self::hash_decreases);
    }

    fn hash_triggers(&mut self, tgs: &[Vec<TypedExpr>]) {
        self.seq(tgs, |ctx, tg| ctx.hash_exprs(tg));
    }

    fn hash_field(&mut self, f: &FieldHir) {
        self.h.update_str(&f.name);
        self.hash_ty(&f.ty);
        self.h.update_bool(f.is_ghost);
    }

    fn hash_named_tys(&mut self, tys: &HashMap<DefId, Ty>) {
        let def_names = self.def_names;
        let mut digests: Vec<_> = tys
            .iter()
            .map(|(id, ty)| {
                let mut ctx = HashCtx::new(def_names);
                ctx.hash_ty(ty);
                (def_name(def_names, *id), ctx.h.finish())
            })
            .collect();
        digests.sort_unstable();
        self.seq(&digests, |ctx, (name, digest)| {
            ctx.h.update_str(name);
            ctx.h.update(digest);
        });
    }
}

fn def_name(def_names: &HashMap<DefId, String>, id: DefId) -> &str {
    def_names.get(&id).map_or("", String::as_str)
}

fn sorted_by_name<'a, T: 'a>(
    items: impl IntoIterator<Item = &'a T>,
    name: fn(&T) -> &str,
) -> Vec<&'a T> {
    let mut items: Vec<_> = items.into_iter().collect();
    items.sort_by(|a, b| name(a).cmp(name(b)));
    items
}

fn build_def_name_map(prog: &ResolvedProgram) -> HashMap<DefId, String> {
    let mut map = HashMap::new();
    map.extend(prog.datatypes.iter().map(|d| (d.id, d.boogie_name.clone())));
    map.extend(prog.classes.iter().map(|c| (c.id, c.boogie_name.clone())));
    map.extend(prog.traits.iter().map(|t| (t.id, t.boogie_name.clone())));
    map.extend(prog.newtypes.iter().map(|n| (n.id, n.boogie_name.clone())));
    map.extend(prog.subsets.iter().map(|s| (s.id, s.boogie_name.clone())));
    map.extend(prog.opaques.iter().map(|o| (o.id, o.boogie_name.clone())));
    map.extend(prog.consts.iter().map(|c| (c.id, c.boogie_name.clone())));
    map.extend(prog.functions.iter().map(|f| (f.id, f.boogie_name.clone())));
    map.extend(prog.methods.iter().map(|m| (m.id, m.boogie_name.clone())));
    map
}

#[allow(clippy::too_many_lines)]
fn compute_ambient(
    prog: &ResolvedProgram,
    opts: &DafnyOptions,
    def_names: &HashMap<DefId, String>,
) -> Ambient {
    let mut ctx = HashCtx::new(def_names);
    ctx.h.update_str("bayleaf-ambient-v2");

    // Verification-affecting compiler semantics options.
    ctx.h.update_bool(opts.unicode_char);
    ctx.h.update_bool(opts.unicode_char_explicit_false);
    ctx.h.update_u8(match opts.function_syntax {
        FunctionSyntax::V3 => 0,
        FunctionSyntax::V4 => 1,
        FunctionSyntax::Migration3To4 => 2,
        FunctionSyntax::ExperimentalDefaultGhost => 3,
        FunctionSyntax::ExperimentalDefaultCompiled => 4,
        FunctionSyntax::ExperimentalPredicateAlwaysGhost => 5,
    });
    ctx.h.update_u8(match opts.quantifier_syntax {
        QuantifierSyntax::Version3 => 0,
        QuantifierSyntax::Version4 => 1,
    });
    ctx.h.update_bool(opts.type_system_refresh);
    ctx.h.update_bool(opts.general_newtypes);
    ctx.h.update_u8(match opts.general_traits {
        GeneralTraits::Legacy => 0,
        GeneralTraits::Datatype => 1,
        GeneralTraits::Full => 2,
    });
    ctx.h.update_bool(opts.disable_nonlinear_arithmetic);
    ctx.h.update_bool(opts.manual_lemma_induction);
    ctx.h.update_bool(opts.manual_triggers);
    ctx.opt(opts.induction_mode, |ctx, m| ctx.h.update_u8(m));
    ctx.h.update_bool(opts.reads_clauses_on_methods);
    ctx.h.update_bool(opts.enforce_determinism);
    ctx.h.update_bool(opts.track_print_effects);
    ctx.h.update_bool(opts.relax_definite_assignment);
    ctx.opt_str(opts.default_function_opacity.as_deref());
    ctx.h.update_bool(opts.allow_axioms);
    ctx.h.update_bool(opts.allow_external_contracts);
    ctx.h.update_bool(opts.referrers);
    ctx.h.update_bool(opts.optimize_erasable_datatype_wrappers);

    // Datatypes sorted by boogie_name.
    let dts = sorted_by_name(&prog.datatypes, |x| &x.boogie_name);
    ctx.h.update_usize(dts.len());
    for d in dts {
        ctx.h.update_str(&d.boogie_name);
        ctx.h.update_bool(d.is_codatatype);
        ctx.seq(&d.type_params, HashCtx::hash_type_param);
        ctx.hash_tys(&d.extends);
        ctx.seq(&d.ctors, |ctx, ctor| {
            ctx.h.update_bool(ctor.is_ghost);
            ctx.h.update_str(&ctor.name);
            ctx.seq(&ctor.params, |ctx, field| {
                ctx.h.update_str(&field.name);
                ctx.hash_ty(&field.ty);
                ctx.h.update_bool(field.is_ghost);
                ctx.h.update_bool(field.is_declared_ghost);
                ctx.hash_opt_expr(field.default.as_deref());
            });
        });
    }

    // Subsets sorted by boogie_name.
    let subsets = sorted_by_name(&prog.subsets, |x| &x.boogie_name);
    ctx.h.update_usize(subsets.len());
    for s in subsets {
        ctx.h.update_str(&s.boogie_name);
        ctx.seq(&s.type_params, HashCtx::hash_type_param);
        ctx.hash_var_decl(&s.binder);
        ctx.hash_ty(&s.base);
        ctx.hash_expr(&s.constraint);
        ctx.hash_witness(&s.witness);
        ctx.h.update_bool(prog.ghost_witnesses.contains(&s.id));
    }

    // Newtypes sorted by boogie_name.
    let newtypes = sorted_by_name(&prog.newtypes, |x| &x.boogie_name);
    ctx.h.update_usize(newtypes.len());
    for n in newtypes {
        ctx.h.update_str(&n.boogie_name);
        ctx.seq(&n.type_params, HashCtx::hash_type_param);
        ctx.hash_tys(&n.extends);
        ctx.hash_ty(&n.base);
        ctx.opt(n.binder.as_ref(), HashCtx::hash_var_decl);
        ctx.hash_opt_expr(n.constraint.as_ref());
        ctx.hash_witness(&n.witness);
        ctx.h.update_bool(prog.ghost_witnesses.contains(&n.id));
    }

    // Classes sorted by boogie_name.
    let classes = sorted_by_name(&prog.classes, |x| &x.boogie_name);
    ctx.h.update_usize(classes.len());
    for c in classes {
        ctx.h.update_str(&c.boogie_name);
        ctx.seq(&c.type_params, HashCtx::hash_type_param);
        ctx.hash_tys(&c.extends);
        ctx.seq(&c.fields, HashCtx::hash_field);
        ctx.seq(&c.immutable_fields, |ctx, im| ctx.h.update_str(im));
        ctx.h.update_bool(c.is_iterator);
        ctx.hash_opt_stmts(c.iterator_body.as_deref());
        ctx.seq(&c.iterator_yields, |ctx, y| ctx.h.update_str(y));
        ctx.hash_specs(&c.yield_ensures);
        ctx.seq(&c.iterator_reads, HashCtx::hash_expr);
        ctx.seq(&c.iterator_modifies, HashCtx::hash_expr);
        ctx.seq(&c.iterator_decreases, HashCtx::hash_expr);
    }

    // Traits sorted by boogie_name.
    let traits = sorted_by_name(&prog.traits, |x| &x.boogie_name);
    ctx.h.update_usize(traits.len());
    for t in traits {
        ctx.h.update_str(&t.boogie_name);
        ctx.seq(&t.type_params, HashCtx::hash_type_param);
        ctx.hash_tys(&t.extends);
        ctx.seq(&t.fields, HashCtx::hash_field);
    }

    // Opaque types sorted by boogie_name.
    let opaques = sorted_by_name(&prog.opaques, |x| &x.boogie_name);
    ctx.h.update_usize(opaques.len());
    for o in opaques {
        ctx.h.update_str(&o.boogie_name);
        ctx.seq(&o.type_params, HashCtx::hash_type_param);
        ctx.h.update_bool(o.is_no_ref);
        ctx.h.update_bool(o.is_auto_init);
        ctx.h.update_bool(o.is_nonempty);
        ctx.hash_tys(&o.extends);
    }

    // Refinement & synonym maps sorted by canonical name.
    ctx.hash_named_tys(&prog.refined_opaque_tys);
    ctx.hash_named_tys(&prog.synonym_tys);
    let mut characteristics: Vec<_> = prog
        .type_characteristics
        .iter()
        .map(|(id, c)| (def_name(ctx.def_names, *id), c))
        .collect();
    characteristics.sort_unstable_by_key(|(name, _)| *name);
    ctx.seq(&characteristics, |ctx, (name, c)| {
        ctx.h.update_str(name);
        ctx.h.update_bool(c.is_no_ref);
        ctx.h.update_bool(c.is_auto_init);
        ctx.h.update_bool(c.is_nonempty);
    });

    // Ambient axiom functions/methods and consts.
    let axiom_funcs = sorted_by_name(prog.functions.iter().filter(|f| f.is_axiom), |x| {
        &x.boogie_name
    });
    ctx.h.update_usize(axiom_funcs.len());
    for f in axiom_funcs {
        hash_function_interface(&mut ctx, f);
    }

    let axiom_methods = sorted_by_name(prog.methods.iter().filter(|m| m.is_axiom), |x| {
        &x.boogie_name
    });
    ctx.h.update_usize(axiom_methods.len());
    for m in axiom_methods {
        hash_method_interface(&mut ctx, m);
    }

    let sorted_consts = sorted_by_name(&prog.consts, |x| &x.boogie_name);
    ctx.h.update_usize(sorted_consts.len());
    for c in sorted_consts {
        hash_const_interface(&mut ctx, c);
        if !c.is_opaque {
            ctx.hash_opt_expr(c.init.as_ref());
        }
    }

    Ambient {
        hash: ctx.h.finish(),
        deps: ctx.deps,
        reveals: ctx.reveals,
    }
}

fn hash_const_interface(ctx: &mut HashCtx<'_>, c: &ConstHir) {
    ctx.h.update_str(&c.boogie_name);
    ctx.opt(c.enclosing_type, HashCtx::def_ref);
    ctx.h.update_bool(c.is_static);
    ctx.hash_ty(&c.ty);
    ctx.h.update_bool(c.is_ghost);
    ctx.h.update_bool(c.is_opaque);
    ctx.h.update_bool(c.is_axiom);
}

fn hash_function_interface(ctx: &mut HashCtx<'_>, f: &FunctionHir) {
    ctx.h.update_str(&f.boogie_name);
    ctx.h.update_str(&f.full_name);
    ctx.h.update_str(&format!("{:?}", f.kind));
    ctx.opt(f.enclosing_datatype, HashCtx::def_ref);
    ctx.h.update_bool(f.is_static);
    ctx.h.update_bool(f.is_ghost);
    ctx.h.update_bool(f.is_opaque);
    ctx.h.update_bool(f.is_abstemious);
    ctx.h.update_bool(f.is_axiom);
    ctx.h.update_bool(f.is_concurrent);
    ctx.h.update_bool(f.verify_disabled);
    ctx.h.update_bool(f.span.is_copy());
    ctx.h.update_bool(f.is_recursive);
    ctx.opt_usize(f.fuel);
    ctx.opt_u64(f.resource_limit);
    ctx.h.update_bool(f.isolate_assertions);
    ctx.opt_u64(f.time_limit);
    ctx.opt_usize(f.auto_reveal_depth);
    ctx.seq(&f.type_params, HashCtx::hash_type_param);
    ctx.opt(f.k_param, |ctx, kp| {
        let cid = ctx.local_id(kp);
        ctx.h.update_u32(cid);
    });
    ctx.opt(f.this_param.as_ref(), HashCtx::hash_var_decl);
    ctx.seq(&f.params, HashCtx::hash_var_decl);
    ctx.opt(f.return_var.as_ref(), HashCtx::hash_var_decl);
    ctx.hash_ty(&f.return_ty);
    ctx.hash_specs(&f.requires);
    ctx.hash_specs(&f.ensures);
    ctx.hash_exprs(&f.reads);
    ctx.h.update_bool(f.reads_star);
    ctx.h.update_bool(f.reads_star_star);
    ctx.hash_decreases_list(&f.decreases);
    ctx.h.update_bool(f.has_explicit_decreases);
}

fn hash_method_interface(ctx: &mut HashCtx<'_>, m: &MethodHir) {
    ctx.h.update_str(&m.boogie_name);
    ctx.h.update_str(&m.full_name);
    ctx.h.update_str(&format!("{:?}", m.kind));
    ctx.opt(m.enclosing_datatype, HashCtx::def_ref);
    ctx.h.update_bool(m.is_static);
    ctx.h.update_bool(m.is_ghost);
    ctx.h.update_bool(m.is_test);
    ctx.h.update_bool(m.is_opaque);
    ctx.h.update_bool(m.is_axiom);
    ctx.h.update_bool(m.is_concurrent);
    ctx.h.update_bool(m.verify_disabled);
    ctx.h.update_bool(m.span.is_copy());
    ctx.h.update_bool(m.is_recursive);
    ctx.h.update_bool(m.induction_disabled);
    ctx.h.update_usize(m.induction_vars.len());
    for &vid in &m.induction_vars {
        let cid = ctx.local_id(vid);
        ctx.h.update_u32(cid);
    }
    ctx.opt_u64(m.resource_limit);
    ctx.h.update_bool(m.isolate_assertions);
    ctx.opt_u64(m.time_limit);
    ctx.opt_usize(m.auto_reveal_depth);
    ctx.seq(&m.type_params, HashCtx::hash_type_param);
    ctx.opt(m.k_param, |ctx, kp| {
        let cid = ctx.local_id(kp);
        ctx.h.update_u32(cid);
    });
    ctx.opt(m.this_param.as_ref(), HashCtx::hash_var_decl);
    ctx.seq(&m.params, HashCtx::hash_var_decl);
    ctx.seq(&m.returns, HashCtx::hash_var_decl);
    ctx.hash_specs(&m.requires);
    ctx.hash_specs(&m.ensures);
    ctx.hash_exprs(&m.reads);
    ctx.h.update_bool(m.has_explicit_reads);
    ctx.h.update_bool(m.reads_star);
    ctx.h.update_bool(m.reads_star_star);
    ctx.hash_exprs(&m.modifies);
    ctx.hash_decreases_list(&m.decreases);
    ctx.h.update_bool(m.has_explicit_decreases);
}

fn summarize(
    def_names: &HashMap<DefId, String>,
    hash_interface: impl FnOnce(&mut HashCtx<'_>),
    hash_body: impl FnOnce(&mut HashCtx<'_>),
) -> MemberSummary {
    let mut iface = HashCtx::new(def_names);
    hash_interface(&mut iface);
    let mut body = HashCtx::new(def_names);
    hash_body(&mut body);

    let interface_deps = iface.deps.clone();
    let mut direct_deps = iface.deps;
    direct_deps.extend(body.deps);
    let mut direct_reveals = iface.reveals;
    direct_reveals.extend(body.reveals);

    MemberSummary {
        interface_hash: iface.h.finish(),
        body_hash: body.h.finish(),
        interface_deps,
        direct_deps,
        direct_reveals,
        conservative_all_bodies: iface.conservative_all_bodies || body.conservative_all_bodies,
    }
}

/// Members whose dependencies cannot be tracked precisely hash every body.
fn needs_all_bodies(
    auto_reveal_depth: Option<usize>,
    enclosing_datatype: Option<DefId>,
    reference_type_ids: &BTreeSet<DefId>,
) -> bool {
    auto_reveal_depth.is_some_and(|d| d > 0)
        || enclosing_datatype.is_some_and(|eid| reference_type_ids.contains(&eid))
}

fn summarize_function(
    f: &FunctionHir,
    def_names: &HashMap<DefId, String>,
    reference_type_ids: &BTreeSet<DefId>,
    has_fuel_scope: bool,
) -> MemberSummary {
    let mut summary = summarize(
        def_names,
        |ctx| hash_function_interface(ctx, f),
        |ctx| {
            ctx.h.update_bool(has_fuel_scope);
            ctx.hash_opt_expr(f.body.as_ref());
            ctx.hash_opt_stmts(f.by_method.as_deref());
        },
    );
    summary.conservative_all_bodies |= needs_all_bodies(
        f.auto_reveal_depth,
        f.enclosing_datatype,
        reference_type_ids,
    );
    summary
}

fn summarize_method(
    m: &MethodHir,
    def_names: &HashMap<DefId, String>,
    reference_type_ids: &BTreeSet<DefId>,
    has_fuel_scope: bool,
) -> MemberSummary {
    let mut summary = summarize(
        def_names,
        |ctx| hash_method_interface(ctx, m),
        |ctx| {
            ctx.h.update_bool(has_fuel_scope);
            ctx.hash_opt_stmts(m.body.as_deref());
        },
    );
    summary.conservative_all_bodies |= needs_all_bodies(
        m.auto_reveal_depth,
        m.enclosing_datatype,
        reference_type_ids,
    );
    summary
}

fn summarize_const(c: &ConstHir, def_names: &HashMap<DefId, String>) -> MemberSummary {
    summarize(
        def_names,
        |ctx| hash_const_interface(ctx, c),
        |ctx| ctx.hash_opt_expr(c.init.as_ref()),
    )
}

fn compute_all_bodies_digest(
    prog: &ResolvedProgram,
    functions: &HashMap<DefId, (&FunctionHir, MemberSummary)>,
    consts: &HashMap<DefId, (&ConstHir, MemberSummary)>,
) -> [u8; 32] {
    let mut h = Sha256::new();
    let funcs = sorted_by_name(&prog.functions, |x| &x.boogie_name);
    h.update_usize(funcs.len());
    for f in funcs {
        if let Some((_, info)) = functions.get(&f.id) {
            h.update_str(&f.boogie_name);
            h.update(&info.interface_hash);
            h.update(&info.body_hash);
        }
    }
    let sorted_consts = sorted_by_name(&prog.consts, |x| &x.boogie_name);
    h.update_usize(sorted_consts.len());
    for c in sorted_consts {
        if let Some((_, info)) = consts.get(&c.id) {
            h.update_str(&c.boogie_name);
            h.update(&info.interface_hash);
            h.update(&info.body_hash);
        }
    }
    h.finish()
}

/// The members of each component of the call graph. The calls between them have termination checks.
fn component_digests(prog: &ResolvedProgram) -> HashMap<usize, [u8; 32]> {
    let functions = (prog.functions.iter()).map(|f| (f.scc_id, "function", &f.boogie_name));
    let by_methods =
        (prog.functions.iter()).map(|f| (f.by_method_scc_id, "by method", &f.boogie_name));
    let methods = (prog.methods.iter()).map(|m| (m.scc_id, "method", &m.boogie_name));
    let mut members: HashMap<usize, BTreeSet<(&str, &str)>> = HashMap::new();
    for (scc, kind, name) in functions.chain(by_methods).chain(methods) {
        if let Some(scc) = scc {
            members.entry(scc).or_default().insert((kind, name));
        }
    }
    (members.into_iter())
        .map(|(scc, members)| {
            let mut h = Sha256::new();
            h.update_bool(prog.mixed_sccs.contains(&scc));
            h.update_usize(members.len());
            for (kind, name) in members {
                h.update_str(kind);
                h.update_str(name);
            }
            (scc, h.finish())
        })
        .collect()
}

impl DepGraph<'_> {
    fn transitive_digest(
        &self,
        id: DefId,
        self_summary: &MemberSummary,
        self_scc: Option<usize>,
        by_method_scc: Option<usize>,
    ) -> String {
        let mut h = Sha256::new();
        h.update_str("bayleaf-member-dep-v4");
        for scc in [self_scc, by_method_scc] {
            let component = scc.and_then(|scc| self.components.get(&scc));
            h.update_bool(component.is_some());
            if let Some(component) = component {
                h.update(component);
            }
        }
        h.update(&self.ambient.hash);
        h.update(&self_summary.interface_hash);
        h.update(&self_summary.body_hash);

        let mut all_bodies = self_summary.conservative_all_bodies;
        let mut revealed = self_summary.direct_reveals.clone();
        revealed.extend(&self.ambient.reveals);
        let mut seen_iface: BTreeSet<DefId> = BTreeSet::new();
        let mut expanded_body: BTreeSet<DefId> = BTreeSet::new();
        let mut queue: VecDeque<DefId> = self_summary.direct_deps.iter().copied().collect();
        queue.extend(&self.ambient.deps);
        queue.extend(&revealed);
        // An override is checked against the contracts of all traits that declare the member.
        queue.extend(self.overrides.parents(id));
        let mut dep_records: Vec<(&str, u8, [u8; 32])> = Vec::new();

        while let Some(dep_id) = queue.pop_front() {
            let (info, has_body, tag) = if let Some(info) = self.methods.get(&dep_id) {
                (info, false, 1)
            } else if let Some((f, info)) = self.functions.get(&dep_id) {
                let same_scc = self_scc.is_some() && self_scc == f.scc_id;
                (info, !f.is_opaque || same_scc, 2)
            } else if let Some((c, info)) = self.consts.get(&dep_id) {
                (info, !c.is_opaque, 4)
            } else {
                continue;
            };
            let name = def_name(self.def_names, dep_id);
            if seen_iface.insert(dep_id) {
                dep_records.push((name, tag, info.interface_hash));
                queue.extend(&info.interface_deps);
                // The value of a call depends on the overrides for the dynamic type.
                if tag == 2 {
                    queue.extend(self.overrides.children(dep_id));
                }
            }
            let include_body = has_body || (tag != 1 && revealed.contains(&dep_id));
            if include_body && expanded_body.insert(dep_id) {
                all_bodies |= info.conservative_all_bodies;
                dep_records.push((name, tag + 1, info.body_hash));
                for &next in &info.direct_reveals {
                    if revealed.insert(next) {
                        queue.push_back(next);
                    }
                }
                queue.extend(&info.direct_deps);
            }
        }

        h.update_bool(all_bodies);
        if all_bodies {
            h.update(&self.all_bodies_digest);
        }
        dep_records.sort_unstable();
        h.update_usize(dep_records.len());
        for (name, tag, digest) in dep_records {
            h.update_u8(tag);
            h.update_str(name);
            h.update(&digest);
        }

        h.finish_hex()
    }
}

/// Which member of a trait each member overrides.
struct Overrides {
    parents: HashMap<DefId, Vec<DefId>>,
    children: HashMap<DefId, Vec<DefId>>,
}

impl Overrides {
    fn new(prog: &ResolvedProgram) -> Self {
        let functions = (prog.functions.iter()).map(|f| (f.id, f.enclosing_datatype, &f.name));
        let methods = (prog.methods.iter()).map(|m| (m.id, m.enclosing_datatype, &m.name));
        let members: Vec<_> = functions
            .chain(methods)
            .filter_map(|(id, owner, name)| Some((id, owner?, name.as_str())))
            .collect();
        let traits: BTreeSet<DefId> = prog.traits.iter().map(|t| t.id).collect();
        let of_traits: HashMap<(DefId, &str), DefId> = members
            .iter()
            .filter(|(_, owner, _)| traits.contains(owner))
            .map(|&(id, owner, name)| ((owner, name), id))
            .collect();
        let extends: HashMap<DefId, &[Ty]> = (prog.classes.iter().map(|c| (c.id, &c.extends[..])))
            .chain(prog.traits.iter().map(|t| (t.id, &t.extends[..])))
            .chain(prog.datatypes.iter().map(|d| (d.id, &d.extends[..])))
            .chain(prog.newtypes.iter().map(|n| (n.id, &n.extends[..])))
            .chain(prog.opaques.iter().map(|o| (o.id, &o.extends[..])))
            .collect();
        let mut ancestors: HashMap<DefId, Vec<DefId>> = HashMap::new();
        let mut overrides = Self {
            parents: HashMap::new(),
            children: HashMap::new(),
        };
        for (id, owner, name) in members {
            let ancestors = ancestors
                .entry(owner)
                .or_insert_with(|| all_parent_traits(owner, &extends));
            for &parent in ancestors.iter() {
                if let Some(&declared) = of_traits.get(&(parent, name)) {
                    overrides.parents.entry(id).or_default().push(declared);
                    overrides.children.entry(declared).or_default().push(id);
                }
            }
        }
        overrides
    }

    fn parents(&self, id: DefId) -> &[DefId] {
        self.parents.get(&id).map_or(&[], Vec::as_slice)
    }

    fn children(&self, id: DefId) -> &[DefId] {
        self.children.get(&id).map_or(&[], Vec::as_slice)
    }
}

/// The traits that `owner` extends, directly or through other traits.
fn all_parent_traits(owner: DefId, extends: &HashMap<DefId, &[Ty]>) -> Vec<DefId> {
    let mut found = Vec::new();
    let mut queue = vec![owner];
    while let Some(ty) = queue.pop() {
        for parent in extends.get(&ty).copied().unwrap_or_default() {
            if let Ty::Trait { id, .. } = parent
                && !found.contains(id)
            {
                found.push(*id);
                queue.push(*id);
            }
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::MemberDepHashes;

    #[test]
    fn strip_proc_prefix_handles_known_prefixes_and_preserves_suffixes() {
        assert_eq!(
            MemberDepHashes::strip_proc_prefix("CheckWellformed$$_module.Foo"),
            "_module.Foo"
        );
        assert_eq!(
            MemberDepHashes::strip_proc_prefix("Impl$$_module.Bar#split2"),
            "_module.Bar#split2"
        );
        assert_eq!(
            MemberDepHashes::strip_proc_prefix("_module.Baz"),
            "_module.Baz"
        );
    }

    #[test]
    fn compute_for_empty_needed_returns_empty() {
        let prog = bayleaf_resolve::ResolvedProgram::default();
        let opts = bayleaf_core::DafnyOptions::default();
        let hashes = MemberDepHashes::compute_for(&prog, &opts, &std::collections::HashSet::new());
        assert!(hashes.lookup_proc("Impl$$_module.Foo").is_none());
    }
}
