use std::collections::{BTreeSet, HashMap, VecDeque};

use bayleaf_core::{DafnyOptions, FunctionSyntax, GeneralTraits, QuantifierSyntax, Sha256};
use bayleaf_resolve::{
    ConstHir, DefId, FunctionHir, LocalId, MapMemberKind, MethodHir, ResolvedProgram,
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
    /// Look up the transitive dependency hash for a `BoogieProc` name.
    ///
    /// Strips known `CheckWellformed$$` / `Impl$$` procedure prefixes.
    #[must_use]
    pub fn lookup_proc(&self, proc_name: &str) -> Option<&str> {
        let base = proc_name
            .strip_prefix("CheckWellformed$$")
            .or_else(|| proc_name.strip_prefix("Impl$$"))
            .unwrap_or(proc_name);
        self.by_boogie_name.get(base).map(String::as_str)
    }

    /// Compute transitive dependency hashes for every function and method in `prog`.
    #[must_use]
    #[allow(clippy::too_many_lines)]
    pub fn compute(prog: &ResolvedProgram, opts: &DafnyOptions) -> Self {
        let def_names = build_def_name_map(prog);
        let ambient_hash = compute_ambient_hash(prog, opts, &def_names);

        let funcs_by_id: HashMap<DefId, &FunctionHir> =
            prog.functions.iter().map(|f| (f.id, f)).collect();
        let methods_by_id: HashMap<DefId, &MethodHir> =
            prog.methods.iter().map(|m| (m.id, m)).collect();
        let consts_by_id: HashMap<DefId, &ConstHir> =
            prog.consts.iter().map(|c| (c.id, c)).collect();

        let class_ids: BTreeSet<DefId> = prog.classes.iter().map(|c| c.id).collect();
        let trait_ids: BTreeSet<DefId> = prog.traits.iter().map(|t| t.id).collect();

        let mut func_info: HashMap<DefId, MemberSummary> =
            HashMap::with_capacity(prog.functions.len());
        for f in &prog.functions {
            func_info.insert(
                f.id,
                summarize_function(f, &def_names, &class_ids, &trait_ids),
            );
        }

        let mut method_info: HashMap<DefId, MemberSummary> =
            HashMap::with_capacity(prog.methods.len());
        for m in &prog.methods {
            method_info.insert(
                m.id,
                summarize_method(m, &def_names, &class_ids, &trait_ids),
            );
        }

        let mut const_info: HashMap<DefId, ConstSummary> =
            HashMap::with_capacity(prog.consts.len());
        for c in &prog.consts {
            const_info.insert(c.id, summarize_const(c, &def_names));
        }

        let all_bodies_digest = compute_all_bodies_digest(prog, &func_info, &const_info);

        let mut by_boogie_name = HashMap::with_capacity(prog.functions.len() + prog.methods.len());

        for f in &prog.functions {
            let Some(summary) = func_info.get(&f.id) else {
                continue;
            };
            let digest = compute_transitive_digest(
                &ambient_hash,
                &all_bodies_digest,
                summary,
                f.scc_id,
                &funcs_by_id,
                &methods_by_id,
                &consts_by_id,
                &func_info,
                &method_info,
                &const_info,
                &def_names,
            );
            by_boogie_name.insert(f.boogie_name.clone(), digest);
        }

        for m in &prog.methods {
            let Some(summary) = method_info.get(&m.id) else {
                continue;
            };
            let digest = compute_transitive_digest(
                &ambient_hash,
                &all_bodies_digest,
                summary,
                m.scc_id,
                &funcs_by_id,
                &methods_by_id,
                &consts_by_id,
                &func_info,
                &method_info,
                &const_info,
                &def_names,
            );
            by_boogie_name.insert(m.boogie_name.clone(), digest);
        }

        Self { by_boogie_name }
    }
}

struct MemberSummary {
    interface_hash: [u8; 32],
    body_hash: [u8; 32],
    direct_deps: BTreeSet<DefId>,
    direct_reveals: BTreeSet<DefId>,
    conservative_all_bodies: bool,
}

struct ConstSummary {
    interface_hash: [u8; 32],
    body_hash: [u8; 32],
    direct_deps: BTreeSet<DefId>,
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

    fn opt_str(&mut self, s: Option<&str>) {
        match s {
            None => self.h.update_u8(0),
            Some(v) => {
                self.h.update_u8(1);
                self.h.update_str(v);
            }
        }
    }

    fn opt_u64(&mut self, v: Option<u64>) {
        match v {
            None => self.h.update_u8(0),
            Some(n) => {
                self.h.update_u8(1);
                self.h.update_u64(n);
            }
        }
    }

    fn opt_usize(&mut self, v: Option<usize>) {
        match v {
            None => self.h.update_u8(0),
            Some(n) => {
                self.h.update_u8(1);
                self.h.update_usize(n);
            }
        }
    }

    fn hash_type_param(&mut self, tp: &TypeParamHir) {
        let cid = self.tparam_id(tp.id);
        self.h.update_u32(cid);
        self.h.update_str(&tp.name);
        self.h.update_bool(tp.is_no_ref);
        self.h.update_bool(tp.is_auto_init);
    }

    #[allow(clippy::too_many_lines)]
    fn hash_ty(&mut self, ty: &Ty) {
        match ty {
            Ty::Bool => self.h.update_u8(1),
            Ty::Int => self.h.update_u8(2),
            Ty::Nat => self.h.update_u8(3),
            Ty::Real => self.h.update_u8(4),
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
                self.h.update_usize(ts.len());
                for t in ts {
                    self.hash_ty(t);
                }
            }
            Ty::Ghost(t) => {
                self.h.update_u8(13);
                self.hash_ty(t);
            }
            Ty::Arrow { kind, params, ret } => {
                self.h.update_u8(14);
                self.h.update_str(&format!("{kind:?}"));
                self.h.update_usize(params.len());
                for p in params {
                    self.hash_ty(p);
                }
                self.hash_ty(ret);
            }
            Ty::Datatype { id, name, args } => {
                self.h.update_u8(15);
                self.def_ref(*id);
                self.h.update_str(name);
                self.h.update_usize(args.len());
                for a in args {
                    self.hash_ty(a);
                }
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
                self.h.update_usize(args.len());
                for a in args {
                    self.hash_ty(a);
                }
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
                self.h.update_usize(args.len());
                for a in args {
                    self.hash_ty(a);
                }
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
                self.h.update_usize(args.len());
                for a in args {
                    self.hash_ty(a);
                }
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
                self.h.update_usize(args.len());
                for a in args {
                    self.hash_ty(a);
                }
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
        match &v.default {
            None => self.h.update_u8(0),
            Some(def) => {
                self.h.update_u8(1);
                self.hash_expr(def);
            }
        }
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
                self.h.update_usize(type_args.len());
                for ta in type_args {
                    self.hash_ty(ta);
                }
                self.h.update_usize(args.len());
                for a in args {
                    self.hash_pattern(a);
                }
                self.hash_ty(ty);
            }
            TypedPattern::Tuple { elems, ty, .. } => {
                self.h.update_u8(5);
                self.h.update_usize(elems.len());
                for e in elems {
                    self.hash_pattern(e);
                }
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
            TypedExprKind::CharLit(s, code) => {
                self.h.update_u8(4);
                self.h.update_str(s);
                match code {
                    None => self.h.update_u8(0),
                    Some(c) => {
                        self.h.update_u8(1);
                        self.h.update_u32(u32::from(*c));
                    }
                }
            }
            TypedExprKind::StringLit(s, units) => {
                self.h.update_u8(5);
                self.h.update_str(s);
                match units {
                    None => self.h.update_u8(0),
                    Some(us) => {
                        self.h.update_u8(1);
                        self.h.update_usize(us.len());
                        for u in us {
                            self.h.update_u32(u32::from(*u));
                        }
                    }
                }
            }
            TypedExprKind::Local(id, name) => {
                self.h.update_u8(6);
                let cid = self.local_id(*id);
                self.h.update_u32(cid);
                self.h.update_str(name);
            }
            TypedExprKind::ConstRef(id, name, recv) => {
                self.h.update_u8(7);
                self.def_ref(*id);
                self.h.update_str(name);
                self.hash_opt_expr(recv.as_deref());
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
                self.h.update_usize(binders.len());
                for b in binders {
                    self.hash_var_decl(b);
                }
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
                func,
                type_args,
                receiver,
                prefix_k,
                args,
            } => {
                self.h.update_u8(29);
                self.def_ref(*func);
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
                self.h.update_usize(vars.len());
                for v in vars {
                    self.hash_var_decl(v);
                }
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
            } => {
                self.h.update_u8(42);
                self.h.update_str(&format!("{kind:?}"));
                self.h.update_usize(binders.len());
                for b in binders {
                    self.hash_var_decl(b);
                }
                self.hash_opt_expr(range.as_deref());
                self.hash_expr(body);
                self.hash_triggers(triggers);
                self.h.update_bool(*has_induction);
                self.h.update_bool(*induction_disabled);
                self.h.update_bool(*no_split);
                self.h.update_bool(*allow_matching_loop);
                self.h.update_bool(*no_matching_loop_rewrite);
            }
            TypedExprKind::Lambda {
                params,
                requires,
                reads,
                reads_star,
                body,
            } => {
                self.h.update_u8(43);
                self.h.update_usize(params.len());
                for p in params {
                    self.hash_var_decl(p);
                }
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
                match owner {
                    None => self.h.update_u8(0),
                    Some(oid) => {
                        self.h.update_u8(1);
                        self.def_ref(*oid);
                    }
                }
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
                match class_id {
                    None => self.h.update_u8(0),
                    Some(cid) => {
                        self.h.update_u8(1);
                        self.def_ref(*cid);
                    }
                }
                match ctor_id {
                    None => self.h.update_u8(0),
                    Some(cid) => {
                        self.h.update_u8(1);
                        self.def_ref(*cid);
                    }
                }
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
                field,
                ty,
                ..
            } => {
                self.h.update_u8(2);
                self.hash_expr(receiver);
                match owner {
                    None => self.h.update_u8(0),
                    Some(oid) => {
                        self.h.update_u8(1);
                        self.def_ref(*oid);
                    }
                }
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
        match &stmt.kind {
            TypedStmtKind::Block(xs) => {
                self.h.update_u8(1);
                self.hash_stmts(xs);
            }
            TypedStmtKind::VarDecl { vars, init } => {
                self.h.update_u8(2);
                self.h.update_usize(vars.len());
                for v in vars {
                    self.hash_var_decl(v);
                }
                match init {
                    None => self.h.update_u8(0),
                    Some(TypedVarInit::Assign(rhss)) => {
                        self.h.update_u8(1);
                        self.h.update_usize(rhss.len());
                        for r in rhss {
                            self.hash_assign_rhs(r);
                        }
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
                self.h.update_usize(lhs.len());
                for l in lhs {
                    self.hash_assign_lhs(l);
                }
                self.h.update_usize(rhs.len());
                for r in rhs {
                    self.hash_assign_rhs(r);
                }
            }
            TypedStmtKind::AssignSuchThat { lhs, predicate } => {
                self.h.update_u8(4);
                self.h.update_usize(lhs.len());
                for l in lhs {
                    self.hash_assign_lhs(l);
                }
                self.hash_expr(predicate);
            }
            TypedStmtKind::MethodCall {
                method,
                type_args,
                receiver,
                prefix_k,
                args,
                outs,
                by_block,
            } => {
                self.h.update_u8(5);
                self.def_ref(*method);
                self.hash_tys(type_args);
                self.hash_opt_expr(receiver.as_ref());
                self.hash_opt_expr(prefix_k.as_deref());
                self.hash_exprs(args);
                self.h.update_usize(outs.len());
                for o in outs {
                    self.hash_assign_lhs(o);
                }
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
                match else_branch {
                    None => self.h.update_u8(0),
                    Some(eb) => {
                        self.h.update_u8(1);
                        self.hash_stmt(eb);
                    }
                }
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
            } => {
                self.h.update_u8(12);
                self.opt_str(label.as_deref());
                self.hash_expr(expr);
                self.hash_opt_stmts(by_block.as_deref());
                self.h.update_bool(*is_split_here);
                self.h.update_bool(*is_focus);
            }
            TypedStmtKind::Assume { expr, assume_wf } => {
                self.h.update_u8(13);
                self.hash_expr(expr);
                self.h.update_bool(*assume_wf);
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
            TypedStmtKind::Reveal { targets, labels } => {
                self.h.update_u8(16);
                if targets.is_empty() || !labels.is_empty() {
                    self.conservative_all_bodies = true;
                }
                self.h.update_usize(targets.len());
                for &t in targets {
                    self.reveals.insert(t);
                    self.def_ref(t);
                }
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
                } in lines
                {
                    self.hash_expr(expr);
                    match op {
                        None => self.h.update_u8(0),
                        Some(o) => {
                            self.h.update_u8(1);
                            self.h.update_str(&format!("{o:?}"));
                        }
                    }
                    self.hash_opt_expr(op_k.as_ref());
                    self.h.update_usize(hints.len());
                    for hint in hints {
                        self.hash_stmts(hint);
                    }
                }
            }
            TypedStmtKind::Forall {
                binders,
                range,
                ensures,
                body,
            } => {
                self.h.update_u8(18);
                self.h.update_usize(binders.len());
                for b in binders {
                    self.hash_var_decl(b);
                }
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
            TypedStmtKind::Opaque { ensures, body } => {
                self.h.update_u8(26);
                self.hash_specs(ensures);
                self.hash_stmts(body);
            }
        }
    }

    fn hash_exprs(&mut self, xs: &[TypedExpr]) {
        self.h.update_usize(xs.len());
        for x in xs {
            self.hash_expr(x);
        }
    }

    fn hash_opt_expr(&mut self, x: Option<&TypedExpr>) {
        match x {
            None => self.h.update_u8(0),
            Some(e) => {
                self.h.update_u8(1);
                self.hash_expr(e);
            }
        }
    }

    fn hash_tys(&mut self, xs: &[Ty]) {
        self.h.update_usize(xs.len());
        for t in xs {
            self.hash_ty(t);
        }
    }

    fn hash_stmts(&mut self, xs: &[TypedStmt]) {
        self.h.update_usize(xs.len());
        for s in xs {
            self.hash_stmt(s);
        }
    }

    fn hash_opt_stmts(&mut self, xs: Option<&[TypedStmt]>) {
        match xs {
            None => self.h.update_u8(0),
            Some(s) => {
                self.h.update_u8(1);
                self.hash_stmts(s);
            }
        }
    }

    fn hash_specs(&mut self, xs: &[SpecClauseHir]) {
        self.h.update_usize(xs.len());
        for s in xs {
            self.hash_spec(s);
        }
    }

    fn hash_decreases_list(&mut self, xs: &[TypedDecreases]) {
        self.h.update_usize(xs.len());
        for d in xs {
            self.hash_decreases(d);
        }
    }

    fn hash_triggers(&mut self, tgs: &[Vec<TypedExpr>]) {
        self.h.update_usize(tgs.len());
        for tg in tgs {
            self.hash_exprs(tg);
        }
    }
}

fn build_def_name_map(prog: &ResolvedProgram) -> HashMap<DefId, String> {
    let mut map = HashMap::new();
    for d in &prog.datatypes {
        map.insert(d.id, d.boogie_name.clone());
    }
    for c in &prog.classes {
        map.insert(c.id, c.boogie_name.clone());
    }
    for t in &prog.traits {
        map.insert(t.id, t.boogie_name.clone());
    }
    for n in &prog.newtypes {
        map.insert(n.id, n.boogie_name.clone());
    }
    for s in &prog.subsets {
        map.insert(s.id, s.boogie_name.clone());
    }
    for o in &prog.opaques {
        map.insert(o.id, o.boogie_name.clone());
    }
    for c in &prog.consts {
        map.insert(c.id, c.boogie_name.clone());
    }
    for f in &prog.functions {
        map.insert(f.id, f.boogie_name.clone());
    }
    for m in &prog.methods {
        map.insert(m.id, m.boogie_name.clone());
    }
    map
}

#[allow(clippy::too_many_lines)]
fn compute_ambient_hash(
    prog: &ResolvedProgram,
    opts: &DafnyOptions,
    def_names: &HashMap<DefId, String>,
) -> [u8; 32] {
    let mut ctx = HashCtx::new(def_names);
    ctx.h.update_str("bayleaf-ambient-v1");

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
    ctx.h.update_u8(match opts.general_traits {
        GeneralTraits::Legacy => 0,
        GeneralTraits::Datatype => 1,
        GeneralTraits::Full => 2,
    });
    ctx.h.update_bool(opts.disable_nonlinear_arithmetic);
    ctx.h.update_bool(opts.manual_lemma_induction);
    ctx.h.update_bool(opts.manual_triggers);
    match opts.induction_mode {
        None => ctx.h.update_u8(0),
        Some(m) => {
            ctx.h.update_u8(1);
            ctx.h.update_u8(m);
        }
    }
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
    let mut dts: Vec<_> = prog.datatypes.iter().collect();
    dts.sort_by(|a, b| a.boogie_name.cmp(&b.boogie_name));
    ctx.h.update_usize(dts.len());
    for d in dts {
        ctx.h.update_str(&d.boogie_name);
        ctx.h.update_bool(d.is_codatatype);
        ctx.h.update_usize(d.type_params.len());
        for tp in &d.type_params {
            ctx.hash_type_param(tp);
        }
        ctx.hash_tys(&d.extends);
        ctx.h.update_usize(d.ctors.len());
        for ctor in &d.ctors {
            ctx.h.update_bool(ctor.is_ghost);
            ctx.h.update_str(&ctor.name);
            ctx.h.update_usize(ctor.params.len());
            for field in &ctor.params {
                ctx.h.update_str(&field.name);
                ctx.hash_ty(&field.ty);
                ctx.h.update_bool(field.is_ghost);
                ctx.hash_opt_expr(field.default.as_deref());
            }
        }
    }

    // Subsets sorted by boogie_name.
    let mut subsets: Vec<_> = prog.subsets.iter().collect();
    subsets.sort_by(|a, b| a.boogie_name.cmp(&b.boogie_name));
    ctx.h.update_usize(subsets.len());
    for s in subsets {
        ctx.h.update_str(&s.boogie_name);
        ctx.h.update_usize(s.type_params.len());
        for tp in &s.type_params {
            ctx.hash_type_param(tp);
        }
        ctx.hash_var_decl(&s.binder);
        ctx.hash_ty(&s.base);
        ctx.hash_expr(&s.constraint);
        ctx.hash_witness(&s.witness);
    }

    // Newtypes sorted by boogie_name.
    let mut newtypes: Vec<_> = prog.newtypes.iter().collect();
    newtypes.sort_by(|a, b| a.boogie_name.cmp(&b.boogie_name));
    ctx.h.update_usize(newtypes.len());
    for n in newtypes {
        ctx.h.update_str(&n.boogie_name);
        ctx.h.update_usize(n.type_params.len());
        for tp in &n.type_params {
            ctx.hash_type_param(tp);
        }
        ctx.hash_tys(&n.extends);
        ctx.hash_ty(&n.base);
        match &n.binder {
            None => ctx.h.update_u8(0),
            Some(b) => {
                ctx.h.update_u8(1);
                ctx.hash_var_decl(b);
            }
        }
        ctx.hash_opt_expr(n.constraint.as_ref());
        ctx.hash_witness(&n.witness);
    }

    // Classes sorted by boogie_name.
    let mut classes: Vec<_> = prog.classes.iter().collect();
    classes.sort_by(|a, b| a.boogie_name.cmp(&b.boogie_name));
    ctx.h.update_usize(classes.len());
    for c in classes {
        ctx.h.update_str(&c.boogie_name);
        ctx.h.update_usize(c.type_params.len());
        for tp in &c.type_params {
            ctx.hash_type_param(tp);
        }
        ctx.hash_tys(&c.extends);
        ctx.h.update_usize(c.fields.len());
        for f in &c.fields {
            ctx.h.update_str(&f.name);
            ctx.hash_ty(&f.ty);
            ctx.h.update_bool(f.is_ghost);
        }
        ctx.h.update_usize(c.immutable_fields.len());
        for im in &c.immutable_fields {
            ctx.h.update_str(im);
        }
        ctx.h.update_bool(c.is_iterator);
        ctx.hash_opt_stmts(c.iterator_body.as_deref());
        ctx.h.update_usize(c.iterator_yields.len());
        for y in &c.iterator_yields {
            ctx.h.update_str(y);
        }
        ctx.hash_specs(&c.yield_ensures);
    }

    // Traits sorted by boogie_name.
    let mut traits: Vec<_> = prog.traits.iter().collect();
    traits.sort_by(|a, b| a.boogie_name.cmp(&b.boogie_name));
    ctx.h.update_usize(traits.len());
    for t in traits {
        ctx.h.update_str(&t.boogie_name);
        ctx.h.update_usize(t.type_params.len());
        for tp in &t.type_params {
            ctx.hash_type_param(tp);
        }
        ctx.hash_tys(&t.extends);
        ctx.h.update_usize(t.fields.len());
        for f in &t.fields {
            ctx.h.update_str(&f.name);
            ctx.hash_ty(&f.ty);
            ctx.h.update_bool(f.is_ghost);
        }
    }

    // Opaque types sorted by boogie_name.
    let mut opaques: Vec<_> = prog.opaques.iter().collect();
    opaques.sort_by(|a, b| a.boogie_name.cmp(&b.boogie_name));
    ctx.h.update_usize(opaques.len());
    for o in opaques {
        ctx.h.update_str(&o.boogie_name);
        ctx.h.update_usize(o.type_params.len());
        for tp in &o.type_params {
            ctx.hash_type_param(tp);
        }
        ctx.h.update_bool(o.is_no_ref);
        ctx.h.update_bool(o.is_auto_init);
        ctx.hash_tys(&o.extends);
    }

    // Refinement & synonym maps sorted by canonical name.
    let mut parents: Vec<_> = prog
        .refined_type_parents
        .iter()
        .map(|(k, v)| {
            (
                def_names.get(k).map_or("", String::as_str),
                def_names.get(v).map_or("", String::as_str),
            )
        })
        .collect();
    parents.sort_unstable();
    ctx.h.update_usize(parents.len());
    for (k, v) in parents {
        ctx.h.update_str(k);
        ctx.h.update_str(v);
    }

    let mut refined_opaques: Vec<_> = prog
        .refined_opaque_tys
        .iter()
        .map(|(k, ty)| {
            let mut tc = HashCtx::new(def_names);
            tc.hash_ty(ty);
            (def_names.get(k).map_or("", String::as_str), tc.h.finish())
        })
        .collect();
    refined_opaques.sort_unstable();
    ctx.h.update_usize(refined_opaques.len());
    for (k, digest) in refined_opaques {
        ctx.h.update_str(k);
        ctx.h.update(&digest);
    }

    let mut synonyms: Vec<_> = prog
        .synonym_tys
        .iter()
        .map(|(k, ty)| {
            let mut tc = HashCtx::new(def_names);
            tc.hash_ty(ty);
            (def_names.get(k).map_or("", String::as_str), tc.h.finish())
        })
        .collect();
    synonyms.sort_unstable();
    ctx.h.update_usize(synonyms.len());
    for (k, digest) in synonyms {
        ctx.h.update_str(k);
        ctx.h.update(&digest);
    }

    // Ambient axiom functions/methods and consts.
    let mut axiom_funcs: Vec<_> = prog.functions.iter().filter(|f| f.is_axiom).collect();
    axiom_funcs.sort_by(|a, b| a.boogie_name.cmp(&b.boogie_name));
    ctx.h.update_usize(axiom_funcs.len());
    for f in axiom_funcs {
        hash_function_interface(&mut ctx, f);
    }

    let mut axiom_methods: Vec<_> = prog.methods.iter().filter(|m| m.is_axiom).collect();
    axiom_methods.sort_by(|a, b| a.boogie_name.cmp(&b.boogie_name));
    ctx.h.update_usize(axiom_methods.len());
    for m in axiom_methods {
        hash_method_interface(&mut ctx, m);
    }

    let mut consts: Vec<_> = prog.consts.iter().collect();
    consts.sort_by(|a, b| a.boogie_name.cmp(&b.boogie_name));
    ctx.h.update_usize(consts.len());
    for c in consts {
        hash_const_interface(&mut ctx, c);
        if !c.is_opaque {
            ctx.hash_opt_expr(c.init.as_ref());
        }
    }

    ctx.h.finish()
}

fn hash_const_interface(ctx: &mut HashCtx<'_>, c: &ConstHir) {
    ctx.h.update_str(&c.boogie_name);
    match c.enclosing_type {
        None => ctx.h.update_u8(0),
        Some(eid) => {
            ctx.h.update_u8(1);
            ctx.def_ref(eid);
        }
    }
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
    match f.enclosing_datatype {
        None => ctx.h.update_u8(0),
        Some(eid) => {
            ctx.h.update_u8(1);
            ctx.def_ref(eid);
        }
    }
    ctx.h.update_bool(f.is_static);
    ctx.h.update_bool(f.is_ghost);
    ctx.h.update_bool(f.is_opaque);
    ctx.h.update_bool(f.is_abstemious);
    ctx.h.update_bool(f.is_axiom);
    ctx.h.update_bool(f.is_concurrent);
    ctx.h.update_bool(f.verify_disabled);
    ctx.h.update_bool(f.is_recursive);
    ctx.opt_usize(f.fuel);
    ctx.opt_u64(f.resource_limit);
    ctx.opt_u64(f.time_limit);
    ctx.opt_usize(f.auto_reveal_depth);
    ctx.h.update_usize(f.type_params.len());
    for tp in &f.type_params {
        ctx.hash_type_param(tp);
    }
    if let Some(kp) = f.k_param {
        let cid = ctx.local_id(kp);
        ctx.h.update_u8(1);
        ctx.h.update_u32(cid);
    } else {
        ctx.h.update_u8(0);
    }
    if let Some(this_p) = &f.this_param {
        ctx.h.update_u8(1);
        ctx.hash_var_decl(this_p);
    } else {
        ctx.h.update_u8(0);
    }
    ctx.h.update_usize(f.params.len());
    for p in &f.params {
        ctx.hash_var_decl(p);
    }
    if let Some(rv) = &f.return_var {
        ctx.h.update_u8(1);
        ctx.hash_var_decl(rv);
    } else {
        ctx.h.update_u8(0);
    }
    ctx.hash_ty(&f.return_ty);
    ctx.hash_specs(&f.requires);
    ctx.hash_specs(&f.ensures);
    ctx.hash_exprs(&f.reads);
    ctx.h.update_bool(f.reads_star);
    ctx.hash_decreases_list(&f.decreases);
    ctx.h.update_bool(f.has_explicit_decreases);
}

fn hash_method_interface(ctx: &mut HashCtx<'_>, m: &MethodHir) {
    ctx.h.update_str(&m.boogie_name);
    ctx.h.update_str(&m.full_name);
    ctx.h.update_str(&format!("{:?}", m.kind));
    match m.enclosing_datatype {
        None => ctx.h.update_u8(0),
        Some(eid) => {
            ctx.h.update_u8(1);
            ctx.def_ref(eid);
        }
    }
    ctx.h.update_bool(m.is_static);
    ctx.h.update_bool(m.is_ghost);
    ctx.h.update_bool(m.is_test);
    ctx.h.update_bool(m.is_opaque);
    ctx.h.update_bool(m.is_axiom);
    ctx.h.update_bool(m.is_concurrent);
    ctx.h.update_bool(m.verify_disabled);
    ctx.h.update_bool(m.is_recursive);
    ctx.h.update_bool(m.induction_disabled);
    ctx.h.update_usize(m.induction_vars.len());
    for &vid in &m.induction_vars {
        let cid = ctx.local_id(vid);
        ctx.h.update_u32(cid);
    }
    ctx.opt_u64(m.resource_limit);
    ctx.opt_u64(m.time_limit);
    ctx.opt_usize(m.auto_reveal_depth);
    ctx.h.update_usize(m.type_params.len());
    for tp in &m.type_params {
        ctx.hash_type_param(tp);
    }
    if let Some(kp) = m.k_param {
        let cid = ctx.local_id(kp);
        ctx.h.update_u8(1);
        ctx.h.update_u32(cid);
    } else {
        ctx.h.update_u8(0);
    }
    if let Some(this_p) = &m.this_param {
        ctx.h.update_u8(1);
        ctx.hash_var_decl(this_p);
    } else {
        ctx.h.update_u8(0);
    }
    ctx.h.update_usize(m.params.len());
    for p in &m.params {
        ctx.hash_var_decl(p);
    }
    ctx.h.update_usize(m.returns.len());
    for r in &m.returns {
        ctx.hash_var_decl(r);
    }
    ctx.hash_specs(&m.requires);
    ctx.hash_specs(&m.ensures);
    ctx.hash_exprs(&m.reads);
    ctx.h.update_bool(m.has_explicit_reads);
    ctx.h.update_bool(m.reads_star);
    ctx.hash_exprs(&m.modifies);
    ctx.hash_decreases_list(&m.decreases);
    ctx.h.update_bool(m.has_explicit_decreases);
}

fn summarize_function(
    f: &FunctionHir,
    def_names: &HashMap<DefId, String>,
    class_ids: &BTreeSet<DefId>,
    trait_ids: &BTreeSet<DefId>,
) -> MemberSummary {
    let mut iface = HashCtx::new(def_names);
    hash_function_interface(&mut iface, f);
    let mut deps = iface.deps;
    let mut reveals = iface.reveals;
    let mut conservative = iface.conservative_all_bodies
        || f.auto_reveal_depth.is_some_and(|d| d > 0)
        || f.enclosing_datatype
            .is_some_and(|eid| class_ids.contains(&eid) || trait_ids.contains(&eid));
    let interface_hash = iface.h.finish();

    let mut body = HashCtx::new(def_names);
    body.hash_opt_expr(f.body.as_ref());
    body.hash_opt_stmts(f.by_method.as_deref());
    deps.extend(body.deps);
    reveals.extend(body.reveals);
    conservative |= body.conservative_all_bodies;
    let body_hash = body.h.finish();

    MemberSummary {
        interface_hash,
        body_hash,
        direct_deps: deps,
        direct_reveals: reveals,
        conservative_all_bodies: conservative,
    }
}

fn summarize_method(
    m: &MethodHir,
    def_names: &HashMap<DefId, String>,
    class_ids: &BTreeSet<DefId>,
    trait_ids: &BTreeSet<DefId>,
) -> MemberSummary {
    let mut iface = HashCtx::new(def_names);
    hash_method_interface(&mut iface, m);
    let mut deps = iface.deps;
    let mut reveals = iface.reveals;
    let mut conservative = iface.conservative_all_bodies
        || m.auto_reveal_depth.is_some_and(|d| d > 0)
        || m.enclosing_datatype
            .is_some_and(|eid| class_ids.contains(&eid) || trait_ids.contains(&eid));
    let interface_hash = iface.h.finish();

    let mut body = HashCtx::new(def_names);
    body.hash_opt_stmts(m.body.as_deref());
    deps.extend(body.deps);
    reveals.extend(body.reveals);
    conservative |= body.conservative_all_bodies;
    let body_hash = body.h.finish();

    MemberSummary {
        interface_hash,
        body_hash,
        direct_deps: deps,
        direct_reveals: reveals,
        conservative_all_bodies: conservative,
    }
}

fn summarize_const(c: &ConstHir, def_names: &HashMap<DefId, String>) -> ConstSummary {
    let mut iface = HashCtx::new(def_names);
    hash_const_interface(&mut iface, c);
    let mut deps = iface.deps;
    let interface_hash = iface.h.finish();

    let mut body = HashCtx::new(def_names);
    body.hash_opt_expr(c.init.as_ref());
    deps.extend(body.deps);
    let body_hash = body.h.finish();

    ConstSummary {
        interface_hash,
        body_hash,
        direct_deps: deps,
    }
}

fn compute_all_bodies_digest(
    prog: &ResolvedProgram,
    func_info: &HashMap<DefId, MemberSummary>,
    const_info: &HashMap<DefId, ConstSummary>,
) -> [u8; 32] {
    let mut h = Sha256::new();
    let mut funcs: Vec<_> = prog.functions.iter().collect();
    funcs.sort_by(|a, b| a.boogie_name.cmp(&b.boogie_name));
    h.update_usize(funcs.len());
    for f in funcs {
        if let Some(info) = func_info.get(&f.id) {
            h.update_str(&f.boogie_name);
            h.update(&info.interface_hash);
            h.update(&info.body_hash);
        }
    }
    let mut consts: Vec<_> = prog.consts.iter().collect();
    consts.sort_by(|a, b| a.boogie_name.cmp(&b.boogie_name));
    h.update_usize(consts.len());
    for c in consts {
        if let Some(info) = const_info.get(&c.id) {
            h.update_str(&c.boogie_name);
            h.update(&info.interface_hash);
            h.update(&info.body_hash);
        }
    }
    h.finish()
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn compute_transitive_digest(
    ambient_hash: &[u8; 32],
    all_bodies_digest: &[u8; 32],
    self_summary: &MemberSummary,
    self_scc: Option<usize>,
    funcs_by_id: &HashMap<DefId, &FunctionHir>,
    methods_by_id: &HashMap<DefId, &MethodHir>,
    consts_by_id: &HashMap<DefId, &ConstHir>,
    func_info: &HashMap<DefId, MemberSummary>,
    method_info: &HashMap<DefId, MemberSummary>,
    const_info: &HashMap<DefId, ConstSummary>,
    def_names: &HashMap<DefId, String>,
) -> String {
    let mut h = Sha256::new();
    h.update_str("bayleaf-member-dep-v1");
    h.update(ambient_hash);
    h.update(&self_summary.interface_hash);
    h.update(&self_summary.body_hash);

    if self_summary.conservative_all_bodies {
        h.update_u8(1);
        h.update(all_bodies_digest);
        return h.finish_hex();
    }
    h.update_u8(0);

    let mut revealed: BTreeSet<DefId> = self_summary.direct_reveals.clone();
    let mut seen_iface: BTreeSet<DefId> = BTreeSet::new();
    let mut expanded_body: BTreeSet<DefId> = BTreeSet::new();
    let mut queue: VecDeque<DefId> = self_summary.direct_deps.iter().copied().collect();
    queue.extend(self_summary.direct_reveals.iter().copied());
    let mut dep_records: Vec<(&str, u8, [u8; 32])> = Vec::new();

    while let Some(dep_id) = queue.pop_front() {
        if let Some(m) = methods_by_id.get(&dep_id) {
            if seen_iface.insert(m.id)
                && let Some(info) = method_info.get(&m.id)
            {
                dep_records.push((
                    def_names.get(&m.id).map_or("", String::as_str),
                    1,
                    info.interface_hash,
                ));
            }
            continue;
        }
        if let Some(f) = funcs_by_id.get(&dep_id) {
            if seen_iface.insert(f.id)
                && let Some(info) = func_info.get(&f.id)
            {
                dep_records.push((
                    def_names.get(&f.id).map_or("", String::as_str),
                    2,
                    info.interface_hash,
                ));
            }
            let same_scc = self_scc.is_some() && self_scc == f.scc_id;
            let include_body = !f.is_opaque || revealed.contains(&f.id) || same_scc;
            if include_body
                && expanded_body.insert(f.id)
                && let Some(info) = func_info.get(&f.id)
            {
                if info.conservative_all_bodies {
                    h.update_u8(9);
                    h.update(all_bodies_digest);
                    return h.finish_hex();
                }
                dep_records.push((
                    def_names.get(&f.id).map_or("", String::as_str),
                    3,
                    info.body_hash,
                ));
                for &r in &info.direct_reveals {
                    if revealed.insert(r) {
                        queue.push_back(r);
                    }
                }
                for &next_dep in &info.direct_deps {
                    if !seen_iface.contains(&next_dep) || !expanded_body.contains(&next_dep) {
                        queue.push_back(next_dep);
                    }
                }
            }
            continue;
        }
        if let Some(c) = consts_by_id.get(&dep_id) {
            if seen_iface.insert(c.id)
                && let Some(info) = const_info.get(&c.id)
            {
                dep_records.push((
                    def_names.get(&c.id).map_or("", String::as_str),
                    4,
                    info.interface_hash,
                ));
            }
            let include_body = !c.is_opaque || revealed.contains(&c.id);
            if include_body
                && expanded_body.insert(c.id)
                && let Some(info) = const_info.get(&c.id)
            {
                dep_records.push((
                    def_names.get(&c.id).map_or("", String::as_str),
                    5,
                    info.body_hash,
                ));
                for &next_dep in &info.direct_deps {
                    if !seen_iface.contains(&next_dep) || !expanded_body.contains(&next_dep) {
                        queue.push_back(next_dep);
                    }
                }
            }
        }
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
