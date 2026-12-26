use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use bayleaf_resolve::{
    DatatypeHir, DefId, FieldHir, FunctionHir, LocalId, NewtypeHir, ResolvedProgram, SubsetTypeHir,
    Ty, TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr, TypedExprKind, TypedPattern,
    TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};

use crate::ir::ast::{
    AssertMeta, BBinOp, BUnOp, BoogieCmd, BoogieDecl, BoogieExpr, BoogieProc, BoogieSort,
};
use crate::lower::expr::{
    LoweredOperand, combine_binary, emit_wf_cmds, lower_expr, lower_observed, wf_expr,
};
use crate::lower::stmt::{emit_proc_wf, lower_iterator_body_proc, lower_method_impl};
use crate::lower::{
    LowerCtx, conjunction, heap_monotonic_axiom, read_alloc, ref_is_alloc_expr, type_param_mapping,
};

#[derive(Default)]
struct ReachableDefs {
    funcs: HashSet<DefId>,
    methods: HashSet<DefId>,
    consts: HashSet<DefId>,
    datatypes: HashSet<DefId>,
    instantiated_datatypes: Vec<(DefId, Vec<Ty>)>,
    tuple_arities: BTreeSet<usize>,
    bv_widths: BTreeSet<u32>,
    subsets: HashSet<DefId>,
    opaques: HashSet<DefId>,
    opaque_names: BTreeSet<String>,
    newtypes: HashSet<DefId>,
    classes: HashSet<DefId>,
    traits: HashSet<DefId>,
}

enum ReachWorkItem {
    Func(usize),
    Method(usize),
    Const(usize),
    Datatype(usize),
    Subset(usize),
    Opaque(usize),
    Newtype(usize),
    Class(usize),
    Trait(usize),
}

struct ReachBuilder<'a> {
    prog: &'a ResolvedProgram,
    verify_included: bool,
    func_idx: HashMap<DefId, usize>,
    method_idx: HashMap<DefId, usize>,
    const_idx: HashMap<DefId, usize>,
    dt_idx: HashMap<DefId, usize>,
    sub_idx: HashMap<DefId, usize>,
    op_idx: HashMap<DefId, usize>,
    nt_idx: HashMap<DefId, usize>,
    cls_idx: HashMap<DefId, usize>,
    tr_idx: HashMap<DefId, usize>,
    seen_inst_dts: HashSet<(DefId, String)>,
    defs: ReachableDefs,
    queue: VecDeque<ReachWorkItem>,
}

/// Maps each definition ID to its position in `items`.
fn index_by_id<T>(items: &[T], id: impl Fn(&T) -> DefId) -> HashMap<DefId, usize> {
    items.iter().enumerate().map(|(i, x)| (id(x), i)).collect()
}

impl<'a> ReachBuilder<'a> {
    fn new(prog: &'a ResolvedProgram, verify_included: bool) -> Self {
        Self {
            prog,
            verify_included,
            func_idx: index_by_id(&prog.functions, |x| x.id),
            method_idx: index_by_id(&prog.methods, |x| x.id),
            const_idx: index_by_id(&prog.consts, |x| x.id),
            dt_idx: index_by_id(&prog.datatypes, |x| x.id),
            sub_idx: index_by_id(&prog.subsets, |x| x.id),
            op_idx: index_by_id(&prog.opaques, |x| x.id),
            nt_idx: index_by_id(&prog.newtypes, |x| x.id),
            cls_idx: index_by_id(&prog.classes, |x| x.id),
            tr_idx: index_by_id(&prog.traits, |x| x.id),
            seen_inst_dts: HashSet::new(),
            defs: ReachableDefs::default(),
            queue: VecDeque::new(),
        }
    }

    /// The check of an override uses the function of the trait, which can be in another module.
    fn enqueue_overridden(&mut self, f: &FunctionHir) {
        let mut queue: Vec<DefId> = f.enclosing_datatype.into_iter().collect();
        let mut seen = HashSet::new();
        while let Some(owner) = queue.pop() {
            let extends = (self.cls_idx.get(&owner))
                .map(|&i| &self.prog.classes[i].extends)
                .or_else(|| (self.dt_idx.get(&owner)).map(|&i| &self.prog.datatypes[i].extends))
                .or_else(|| (self.tr_idx.get(&owner)).map(|&i| &self.prog.traits[i].extends));
            for parent in extends.into_iter().flatten() {
                let Ty::Trait { id, .. } = parent else {
                    continue;
                };
                if !seen.insert(*id) {
                    continue;
                }
                queue.push(*id);
                let Some(&index) = self.tr_idx.get(id) else {
                    continue;
                };
                for &member in &self.prog.traits[index].functions {
                    let is_overridden = (self.func_idx.get(&member))
                        .is_some_and(|&i| self.prog.functions[i].name == f.name);
                    if is_overridden {
                        self.enqueue_def(member);
                    }
                }
            }
        }
    }

    fn enqueue_def(&mut self, id: DefId) {
        if let Some(&i) = self.func_idx.get(&id) {
            if self.defs.funcs.insert(id) {
                self.queue.push_back(ReachWorkItem::Func(i));
            }
        } else if let Some(&i) = self.method_idx.get(&id) {
            if self.defs.methods.insert(id) {
                self.queue.push_back(ReachWorkItem::Method(i));
            }
        } else if let Some(&i) = self.const_idx.get(&id) {
            if self.defs.consts.insert(id) {
                self.queue.push_back(ReachWorkItem::Const(i));
            }
        } else if let Some(&i) = self.dt_idx.get(&id) {
            if self.defs.datatypes.insert(id) {
                self.queue.push_back(ReachWorkItem::Datatype(i));
            }
        } else if let Some(&i) = self.sub_idx.get(&id) {
            if self.defs.subsets.insert(id) {
                self.queue.push_back(ReachWorkItem::Subset(i));
            }
        } else if let Some(&i) = self.op_idx.get(&id) {
            if self.defs.opaques.insert(id) {
                self.queue.push_back(ReachWorkItem::Opaque(i));
            }
        } else if let Some(&i) = self.nt_idx.get(&id) {
            if self.defs.newtypes.insert(id) {
                self.queue.push_back(ReachWorkItem::Newtype(i));
            }
        } else if let Some(&i) = self.cls_idx.get(&id) {
            if self.defs.classes.insert(id) {
                self.queue.push_back(ReachWorkItem::Class(i));
            }
        } else if let Some(&i) = self.tr_idx.get(&id)
            && self.defs.traits.insert(id)
        {
            self.queue.push_back(ReachWorkItem::Trait(i));
        }
    }

    fn visit_ty(&mut self, ty: &Ty) {
        match ty {
            Ty::Seq(t)
            | Ty::Set(t)
            | Ty::ISet(t)
            | Ty::MultiSet(t)
            | Ty::Ghost(t)
            | Ty::Array { elem: t, .. } => self.visit_ty(t),
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.visit_ty(k);
                self.visit_ty(v);
            }
            Ty::Tuple(es) => {
                if es.is_empty() || es.len() >= 2 {
                    self.defs.tuple_arities.insert(es.len());
                }
                for e in es {
                    self.visit_ty(e);
                }
            }
            Ty::Arrow { params, ret, .. } => {
                for p in params {
                    self.visit_ty(p);
                }
                self.visit_ty(ret);
            }
            Ty::Datatype { id, args, .. } => {
                self.enqueue_def(*id);
                if !args.is_empty() && !args.iter().any(super::expr::ty_contains_type_param) {
                    let key = (*id, super::canonical_ty_list_key(args));
                    if self.seen_inst_dts.insert(key) {
                        self.defs.instantiated_datatypes.push((*id, args.clone()));
                    }
                }
                for a in args {
                    self.visit_ty(a);
                }
            }
            Ty::Opaque { id, name, args } => {
                if let Some(under) = self.prog.synonym_tys.get(id).cloned() {
                    if matches!(under, Ty::Opaque { id: nid, .. } if nid == *id) {
                        self.defs.opaque_names.insert(name.clone());
                    } else {
                        self.visit_ty(&under);
                    }
                } else {
                    self.defs.opaque_names.insert(name.clone());
                }
                self.enqueue_def(*id);
                for a in args {
                    self.visit_ty(a);
                }
            }
            Ty::Class { id, args, .. } | Ty::Trait { id, args, .. } => {
                self.enqueue_def(*id);
                for a in args {
                    self.visit_ty(a);
                }
            }
            Ty::Subset { id, base, args, .. } => {
                self.enqueue_def(*id);
                self.visit_ty(base);
                for a in args {
                    self.visit_ty(a);
                }
            }
            Ty::Newtype { id, base, .. } => {
                self.enqueue_def(*id);
                self.visit_ty(base);
            }
            Ty::BitVec(w) if *w > 0 => {
                self.defs.bv_widths.insert(*w);
            }
            _ => {}
        }
    }

    fn visit_pat(&mut self, pat: &TypedPattern) {
        match pat {
            TypedPattern::Wildcard(ty, _) => self.visit_ty(ty),
            TypedPattern::Var(v) => self.visit_ty(&v.ty),
            TypedPattern::Lit(e) => self.visit_expr(e),
            TypedPattern::Ctor {
                datatype,
                type_args,
                args,
                ty,
                ..
            } => {
                self.enqueue_def(*datatype);
                self.visit_ty(ty);
                for ta in type_args {
                    self.visit_ty(ta);
                }
                for a in args {
                    self.visit_pat(a);
                }
            }
            TypedPattern::Tuple { elems, ty, .. } => {
                self.visit_ty(ty);
                for e in elems {
                    self.visit_pat(e);
                }
            }
            TypedPattern::Or {
                left, right, ty, ..
            } => {
                self.visit_ty(ty);
                self.visit_pat(left);
                self.visit_pat(right);
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn visit_expr(&mut self, expr: &TypedExpr) {
        self.visit_ty(&expr.ty);
        match &expr.kind {
            TypedExprKind::ConstRef(cid, _, receiver, owner_args) => {
                self.enqueue_def(*cid);
                for ta in owner_args {
                    self.visit_ty(ta);
                }
                if let Some(r) = receiver {
                    self.visit_expr(r);
                }
            }
            TypedExprKind::SeqDisplay(es)
            | TypedExprKind::MultiSetDisplay(es)
            | TypedExprKind::Tuple(es)
            | TypedExprKind::SetDisplay { elems: es, .. } => {
                for e in es {
                    self.visit_expr(e);
                }
            }
            TypedExprKind::MapDisplay { entries, .. } => {
                for (k, v) in entries {
                    self.visit_expr(k);
                    self.visit_expr(v);
                }
            }
            TypedExprKind::SeqComprehension { len, init } => {
                self.visit_expr(len);
                self.visit_expr(init);
            }
            TypedExprKind::SetComprehension {
                binders,
                range,
                term,
                map_val,
                triggers,
                ..
            } => {
                for b in binders {
                    self.visit_ty(&b.ty);
                }
                if let Some(r) = range {
                    self.visit_expr(r);
                }
                if let Some(t) = term {
                    self.visit_expr(t);
                }
                if let Some(mv) = map_val {
                    self.visit_expr(mv);
                }
                for tr in triggers {
                    for e in tr {
                        self.visit_expr(e);
                    }
                }
            }
            TypedExprKind::Cardinality(e)
            | TypedExprKind::MultiSetFrom(e)
            | TypedExprKind::RealFloor(e)
            | TypedExprKind::Unary { expr: e, .. }
            | TypedExprKind::Old { expr: e, .. }
            | TypedExprKind::Fresh { expr: e, .. }
            | TypedExprKind::Allocated(e)
            | TypedExprKind::Assigned(e)
            | TypedExprKind::TupleIndex { receiver: e, .. } => self.visit_expr(e),
            TypedExprKind::MapMember {
                receiver: e,
                member,
            } => {
                if matches!(member, bayleaf_resolve::MapMemberKind::Items) {
                    self.defs.tuple_arities.insert(2);
                }
                self.visit_expr(e);
            }
            TypedExprKind::Cast { expr: e, to } => {
                self.visit_ty(to);
                self.visit_expr(e);
            }
            TypedExprKind::IsType { expr: e, target } => {
                self.visit_ty(target);
                self.visit_expr(e);
            }
            TypedExprKind::Binary { left, right, .. } => {
                self.visit_expr(left);
                self.visit_expr(right);
            }
            TypedExprKind::ChainedRel { first, ops } => {
                self.visit_expr(first);
                for (_, r) in ops {
                    self.visit_expr(r);
                }
            }
            TypedExprKind::DatatypeCtor {
                datatype,
                type_args,
                args,
                ..
            } => {
                self.enqueue_def(*datatype);
                for ta in type_args {
                    self.visit_ty(ta);
                }
                for a in args {
                    self.visit_expr(a);
                }
            }
            TypedExprKind::DatatypeDiscriminator {
                receiver, datatype, ..
            }
            | TypedExprKind::DatatypeDestructor {
                receiver, datatype, ..
            } => {
                self.enqueue_def(*datatype);
                self.visit_expr(receiver);
            }
            TypedExprKind::DatatypeUpdate {
                receiver,
                datatype,
                updates,
            } => {
                self.enqueue_def(*datatype);
                self.visit_expr(receiver);
                for (_, v) in updates {
                    self.visit_expr(v);
                }
            }
            TypedExprKind::FunctionCall {
                at_label: _,
                func,
                owner_args,
                type_args,
                receiver,
                args,
                prefix_k,
            } => {
                self.enqueue_def(*func);
                for ta in owner_args.iter().chain(type_args) {
                    self.visit_ty(ta);
                }
                if let Some(k) = prefix_k {
                    self.visit_expr(k);
                }
                if let Some(r) = receiver {
                    self.visit_expr(r);
                }
                for a in args {
                    self.visit_expr(a);
                }
            }
            TypedExprKind::Apply { callee, args }
            | TypedExprKind::ArrowRequires { callee, args }
            | TypedExprKind::ArrowReads { callee, args } => {
                self.visit_expr(callee);
                for a in args {
                    self.visit_expr(a);
                }
            }
            TypedExprKind::Index { receiver, indices } => {
                self.visit_expr(receiver);
                for i in indices {
                    self.visit_expr(i);
                }
            }
            TypedExprKind::IndexUpdate {
                receiver,
                index,
                value,
            } => {
                self.visit_expr(receiver);
                self.visit_expr(index);
                self.visit_expr(value);
            }
            TypedExprKind::Slice {
                receiver,
                start,
                end,
            } => {
                self.visit_expr(receiver);
                if let Some(s) = start {
                    self.visit_expr(s);
                }
                if let Some(e) = end {
                    self.visit_expr(e);
                }
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.visit_expr(cond);
                self.visit_expr(then_branch);
                self.visit_expr(else_branch);
            }
            TypedExprKind::Let {
                vars, rhs, body, ..
            } => {
                for v in vars {
                    self.visit_ty(&v.ty);
                }
                for r in rhs {
                    self.visit_expr(r);
                }
                self.visit_expr(body);
            }
            TypedExprKind::Match { scrutinee, cases } => {
                self.visit_expr(scrutinee);
                for c in cases {
                    self.visit_pat(&c.pattern);
                    self.visit_expr(&c.body);
                }
            }
            TypedExprKind::Quantifier {
                binders,
                range,
                body,
                triggers,
                ..
            } => {
                for b in binders {
                    self.visit_ty(&b.ty);
                }
                if let Some(r) = range {
                    self.visit_expr(r);
                }
                self.visit_expr(body);
                for tr in triggers {
                    for e in tr {
                        self.visit_expr(e);
                    }
                }
            }
            TypedExprKind::Lambda {
                params,
                requires,
                reads,
                body,
                ..
            } => {
                for p in params {
                    self.visit_ty(&p.ty);
                }
                for r in requires {
                    self.visit_expr(r);
                }
                for r in reads {
                    self.visit_expr(r);
                }
                self.visit_expr(body);
            }
            TypedExprKind::StmtExpr { stmt, expr } => {
                self.visit_stmt(stmt);
                self.visit_expr(expr);
            }
            TypedExprKind::FieldRead {
                receiver, owner, ..
            } => {
                if let Some(id) = owner {
                    self.enqueue_def(*id);
                }
                self.visit_expr(receiver);
            }
            TypedExprKind::ArrayLength { receiver, .. } => {
                self.visit_expr(receiver);
            }
            TypedExprKind::NewObject {
                class_id,
                ctor_id,
                type_args,
                args,
            } => {
                if let Some(cid) = class_id {
                    self.enqueue_def(*cid);
                }
                if let Some(ctor) = ctor_id {
                    self.enqueue_def(*ctor);
                }
                for ta in type_args {
                    self.visit_ty(ta);
                }
                for a in args {
                    self.visit_expr(a);
                }
            }
            TypedExprKind::NewArray {
                elem_ty,
                dims,
                init,
            } => {
                self.visit_ty(elem_ty);
                for d in dims {
                    self.visit_expr(d);
                }
                if let Some(i) = init {
                    self.visit_expr(i);
                }
            }
            TypedExprKind::Unchanged { exprs, .. } => {
                for e in exprs {
                    self.visit_expr(e);
                }
            }
            _ => {}
        }
    }

    fn visit_assign_lhs(&mut self, lhs: &TypedAssignLhs) {
        match lhs {
            TypedAssignLhs::Local(_, _, ty, _) => self.visit_ty(ty),
            TypedAssignLhs::Field {
                receiver,
                owner,
                const_id,
                ty,
                ..
            } => {
                for id in owner.iter().chain(const_id) {
                    self.enqueue_def(*id);
                }
                self.visit_expr(receiver);
                self.visit_ty(ty);
            }
            TypedAssignLhs::Index {
                receiver,
                indices,
                ty,
                ..
            } => {
                self.visit_expr(receiver);
                for i in indices {
                    self.visit_expr(i);
                }
                self.visit_ty(ty);
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::Block(stmts) => {
                for s in stmts {
                    self.visit_stmt(s);
                }
            }
            TypedStmtKind::Label { stmt: inner, .. } => self.visit_stmt(inner),
            TypedStmtKind::Opaque { ensures, body } => {
                for e in ensures {
                    self.visit_expr(&e.expr);
                }
                for s in body {
                    self.visit_stmt(s);
                }
            }
            TypedStmtKind::VarDecl { vars, init } => {
                for v in vars {
                    self.visit_ty(&v.ty);
                }
                if let Some(init) = init {
                    match init {
                        TypedVarInit::Assign(rhs) => {
                            for r in rhs {
                                if let TypedAssignRhs::Expr(e) = r {
                                    self.visit_expr(e);
                                }
                            }
                        }
                        TypedVarInit::SuchThat {
                            predicate: pred, ..
                        } => self.visit_expr(pred),
                    }
                }
            }
            TypedStmtKind::Assign { lhs, rhs } => {
                for l in lhs {
                    self.visit_assign_lhs(l);
                }
                for r in rhs {
                    if let TypedAssignRhs::Expr(e) = r {
                        self.visit_expr(e);
                    }
                }
            }
            TypedStmtKind::AssignSuchThat { lhs, predicate } => {
                for l in lhs {
                    self.visit_assign_lhs(l);
                }
                self.visit_expr(predicate);
            }
            TypedStmtKind::MethodCall {
                method,
                receiver,
                args,
                outs,
                by_block,
                ..
            } => {
                self.enqueue_def(*method);
                if let Some(r) = receiver {
                    self.visit_expr(r);
                }
                for a in args {
                    self.visit_expr(a);
                }
                for o in outs {
                    self.visit_assign_lhs(o);
                }
                for s in by_block.iter().flatten() {
                    self.visit_stmt(s);
                }
            }
            TypedStmtKind::ExprStmt(e)
            | TypedStmtKind::Assume { expr: e, .. }
            | TypedStmtKind::AssumeWf { expr: e } => {
                self.visit_expr(e);
            }
            TypedStmtKind::Assert { expr, by_block, .. } => {
                self.visit_expr(expr);
                if let Some(b) = by_block {
                    for s in b {
                        self.visit_stmt(s);
                    }
                }
            }
            TypedStmtKind::Expect { expr, msg } => {
                self.visit_expr(expr);
                if let Some(m) = msg {
                    self.visit_expr(m);
                }
            }
            TypedStmtKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if let Some(c) = cond {
                    self.visit_expr(c);
                }
                for s in then_branch {
                    self.visit_stmt(s);
                }
                if let Some(eb) = else_branch {
                    self.visit_stmt(eb);
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (g, body, _) in cases {
                    self.visit_expr(g);
                    for s in body {
                        self.visit_stmt(s);
                    }
                }
            }
            TypedStmtKind::While {
                cond,
                invariants,
                decreases,
                modifies,
                body,
            } => {
                if let Some(c) = cond {
                    self.visit_expr(c);
                }
                for cl in invariants {
                    self.visit_expr(&cl.expr);
                }
                for d in decreases {
                    if let TypedDecreases::Expr(e) = d {
                        self.visit_expr(e);
                    }
                }
                for m in modifies {
                    self.visit_expr(m);
                }
                if let Some(b) = body {
                    for s in b {
                        self.visit_stmt(s);
                    }
                }
            }
            TypedStmtKind::For {
                var,
                start,
                end,
                invariants,
                decreases,
                modifies,
                body,
                ..
            } => {
                self.visit_ty(&var.ty);
                self.visit_expr(start);
                if let Some(e) = end {
                    self.visit_expr(e);
                }
                for cl in invariants {
                    self.visit_expr(&cl.expr);
                }
                for d in decreases {
                    if let TypedDecreases::Expr(e) = d {
                        self.visit_expr(e);
                    }
                }
                for m in modifies {
                    self.visit_expr(m);
                }
                if let Some(b) = body {
                    for s in b {
                        self.visit_stmt(s);
                    }
                }
            }
            TypedStmtKind::Forall {
                binders,
                range,
                ensures,
                body,
            } => {
                for b in binders {
                    self.visit_ty(&b.ty);
                }
                if let Some(r) = range {
                    self.visit_expr(r);
                }
                for e in ensures {
                    self.visit_expr(e);
                }
                if let Some(b) = body {
                    for s in b {
                        self.visit_stmt(s);
                    }
                }
            }
            TypedStmtKind::Match { scrutinee, cases } => {
                self.visit_expr(scrutinee);
                for c in cases {
                    self.visit_pat(&c.pattern);
                    for s in &c.body {
                        self.visit_stmt(s);
                    }
                }
            }
            TypedStmtKind::Calc { lines, .. } => {
                for l in lines {
                    self.visit_expr(&l.expr);
                    for h in &l.hints {
                        for s in h {
                            self.visit_stmt(s);
                        }
                    }
                }
            }
            TypedStmtKind::Return { values }
            | TypedStmtKind::Print(values)
            | TypedStmtKind::Modify { frames: values, .. }
            | TypedStmtKind::Yield(values) => {
                for v in values {
                    self.visit_expr(v);
                }
            }
            TypedStmtKind::Reveal {
                targets, consts, ..
            } => {
                for id in targets {
                    self.enqueue_def(*id);
                }
                for e in consts {
                    self.visit_expr(e);
                }
            }
            TypedStmtKind::Hide { targets, .. } => {
                for id in targets {
                    self.enqueue_def(*id);
                }
            }
            TypedStmtKind::ConstructorDivider
            | TypedStmtKind::Break { .. }
            | TypedStmtKind::Continue { .. } => {}
        }
    }

    fn is_verified(&self, at: bayleaf_core::Span) -> bool {
        !at.is_copy()
            && (self.verify_included || !self.prog.included_files.contains(&at.file.source()))
    }

    #[allow(clippy::too_many_lines)]
    fn run(mut self) -> ReachableDefs {
        for f in &self.prog.functions {
            if !f.span.is_copy() && (self.verify_included || !f.is_included) {
                self.enqueue_def(f.id);
                self.enqueue_overridden(f);
            }
        }
        for m in &self.prog.methods {
            if !m.span.is_copy() && (self.verify_included || !m.is_included) {
                self.enqueue_def(m.id);
            }
        }
        for c in &self.prog.consts {
            if !c.span.is_copy() && (self.verify_included || !c.is_included) {
                self.enqueue_def(c.id);
            }
        }
        for d in &self.prog.datatypes {
            if self.is_verified(d.span) {
                self.enqueue_def(d.id);
            }
        }
        for s in &self.prog.subsets {
            if self.is_verified(s.span) {
                self.enqueue_def(s.id);
            }
        }
        for o in &self.prog.opaques {
            if self.is_verified(o.span) {
                self.enqueue_def(o.id);
            }
        }
        for n in &self.prog.newtypes {
            if self.is_verified(n.span) {
                self.enqueue_def(n.id);
            }
        }
        for c in &self.prog.classes {
            if self.is_verified(c.span) {
                self.enqueue_def(c.id);
            }
        }
        for t in &self.prog.traits {
            if self.is_verified(t.span) {
                self.enqueue_def(t.id);
            }
        }

        while let Some(item) = self.queue.pop_front() {
            match item {
                ReachWorkItem::Func(idx) => {
                    let f = &self.prog.functions[idx];
                    if let Some(tp) = &f.this_param {
                        self.visit_ty(&tp.ty);
                    }
                    for p in &f.params {
                        self.visit_ty(&p.ty);
                    }
                    if let Some(rv) = &f.return_var {
                        self.visit_ty(&rv.ty);
                    }
                    self.visit_ty(&f.return_ty);
                    for cl in f.requires.iter().chain(&f.ensures) {
                        self.visit_expr(&cl.expr);
                    }
                    for r in &f.reads {
                        self.visit_expr(r);
                    }
                    for d in &f.decreases {
                        if let TypedDecreases::Expr(e) = d {
                            self.visit_expr(e);
                        }
                    }
                    if let Some(b) = &f.body {
                        self.visit_expr(b);
                    }
                    if (self.verify_included || !f.is_included)
                        && let Some(bm) = &f.by_method
                    {
                        for s in bm {
                            self.visit_stmt(s);
                        }
                    }
                }
                ReachWorkItem::Method(idx) => {
                    let m = &self.prog.methods[idx];
                    if let Some(tp) = &m.this_param {
                        self.visit_ty(&tp.ty);
                    }
                    for p in &m.params {
                        self.visit_ty(&p.ty);
                    }
                    for r in &m.returns {
                        self.visit_ty(&r.ty);
                    }
                    for cl in m.requires.iter().chain(&m.ensures) {
                        self.visit_expr(&cl.expr);
                    }
                    for r in &m.reads {
                        self.visit_expr(r);
                    }
                    for md in &m.modifies {
                        self.visit_expr(md);
                    }
                    for d in &m.decreases {
                        if let TypedDecreases::Expr(e) = d {
                            self.visit_expr(e);
                        }
                    }
                    if (self.verify_included || !m.is_included)
                        && let Some(b) = &m.body
                    {
                        for s in b {
                            self.visit_stmt(s);
                        }
                    }
                }
                ReachWorkItem::Const(idx) => {
                    let c = &self.prog.consts[idx];
                    self.visit_ty(&c.ty);
                    if let Some(init) = &c.init {
                        self.visit_expr(init);
                    }
                }
                ReachWorkItem::Datatype(idx) => {
                    let d = &self.prog.datatypes[idx];
                    for ext in &d.extends {
                        self.visit_ty(ext);
                    }
                    for c in &d.ctors {
                        for p in &c.params {
                            self.visit_ty(&p.ty);
                        }
                    }
                }
                ReachWorkItem::Subset(idx) => {
                    let s = &self.prog.subsets[idx];
                    self.visit_ty(&s.base);
                    self.visit_expr(&s.constraint);
                    if let Some(w) = s.witness.expr() {
                        self.visit_expr(w);
                    }
                }
                ReachWorkItem::Opaque(idx) => {
                    let o = &self.prog.opaques[idx];
                    for ext in &o.extends {
                        self.visit_ty(ext);
                    }
                }
                ReachWorkItem::Newtype(idx) => {
                    let n = &self.prog.newtypes[idx];
                    for ext in &n.extends {
                        self.visit_ty(ext);
                    }
                    self.visit_ty(&n.base);
                    if let Some(c) = &n.constraint {
                        self.visit_expr(c);
                    }
                    if let Some(w) = n.witness.expr() {
                        self.visit_expr(w);
                    }
                }
                ReachWorkItem::Class(idx) => {
                    let c = &self.prog.classes[idx];
                    for ext in &c.extends {
                        self.visit_ty(ext);
                    }
                    for fld in &c.fields {
                        self.visit_ty(&fld.ty);
                    }
                }
                ReachWorkItem::Trait(idx) => {
                    let t = &self.prog.traits[idx];
                    for ext in &t.extends {
                        self.visit_ty(ext);
                    }
                    for fld in &t.fields {
                        self.visit_ty(&fld.ty);
                    }
                }
            }
        }
        self.defs
    }
}

fn collect_hidden_defs_stmt(stmt: &TypedStmt, out: &mut HashSet<DefId>, hide_all: &mut bool) {
    match &stmt.kind {
        TypedStmtKind::Hide {
            targets,
            hide_all: ha,
        } => {
            if *ha {
                *hide_all = true;
            }
            for tid in targets {
                out.insert(*tid);
            }
        }
        TypedStmtKind::Block(ss)
        | TypedStmtKind::While { body: Some(ss), .. }
        | TypedStmtKind::For { body: Some(ss), .. }
        | TypedStmtKind::Forall { body: Some(ss), .. }
        | TypedStmtKind::Opaque { body: ss, .. } => {
            for s in ss {
                collect_hidden_defs_stmt(s, out, hide_all);
            }
        }
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            for s in then_branch {
                collect_hidden_defs_stmt(s, out, hide_all);
            }
            if let Some(eb) = else_branch {
                collect_hidden_defs_stmt(eb, out, hide_all);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (_, b, _) in cases {
                for s in b {
                    collect_hidden_defs_stmt(s, out, hide_all);
                }
            }
        }
        TypedStmtKind::Match { cases, .. } => {
            for c in cases {
                for s in &c.body {
                    collect_hidden_defs_stmt(s, out, hide_all);
                }
            }
        }
        TypedStmtKind::Assert {
            by_block: Some(b), ..
        }
        | TypedStmtKind::MethodCall {
            by_block: Some(b), ..
        } => {
            for s in b {
                collect_hidden_defs_stmt(s, out, hide_all);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            collect_hidden_defs_stmt(inner, out, hide_all);
        }
        _ => {}
    }
}

fn collect_hidden_defs_expr(expr: &TypedExpr, out: &mut HashSet<DefId>, hide_all: &mut bool) {
    let _ = crate::lower::expr::expr_any(expr, &mut |e| {
        if let TypedExprKind::StmtExpr { stmt, .. } = &e.kind {
            collect_hidden_defs_stmt(stmt, out, hide_all);
        }
        false
    });
}

fn collect_hidden_defs(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let mut hidden = HashSet::new();
    let mut hide_all = false;
    let prog = &ctx.prog.program;
    for m in &prog.methods {
        if reachable.methods.contains(&m.id)
            && let Some(body) = &m.body
        {
            for s in body {
                collect_hidden_defs_stmt(s, &mut hidden, &mut hide_all);
            }
        }
    }
    for f in &prog.functions {
        if reachable.funcs.contains(&f.id)
            && let Some(body) = &f.body
        {
            collect_hidden_defs_expr(body, &mut hidden, &mut hide_all);
        }
    }
    ctx.hidden_defs = hidden;
    ctx.has_hide_all = hide_all;
}

pub fn lower_all_declarations(ctx: &mut LowerCtx<'_>) {
    let reachable = ReachBuilder::new(&ctx.prog.program, ctx.opts.verify_included_files).run();
    (ctx.heap_funcs, ctx.heap_methods) = compute_heap_usage(&ctx.prog.program);
    collect_hidden_defs(ctx, &reachable);
    ctx.tuple_arities
        .extend(reachable.tuple_arities.iter().copied());
    ctx.bv_widths.extend(reachable.bv_widths.iter().copied());
    emit_opaque_sorts(ctx, &reachable);
    emit_alloc_collection_helpers(ctx);
    emit_datatypes(ctx, &reachable);
    emit_subsets(ctx, &reachable);
    emit_newtypes(ctx, &reachable);
    emit_classes_and_traits(ctx, &reachable);
    emit_consts(ctx, &reachable);
    emit_functions(ctx, &reachable);
    emit_methods(ctx, &reachable);
    emit_tuples(ctx);
    emit_bv_box_decls(ctx);
    emit_extra_fields(ctx);
    emit_ty_arg_fns(ctx);
    emit_type_ctor_decls(ctx);
    emit_ctor_this(ctx);
}

/// Declares [`super::CTOR_THIS`] and assumes that it is null in each procedure except the
/// constructors that assign a const or a field.
fn emit_ctor_this(ctx: &mut LowerCtx<'_>) {
    let is_in_axiom = |d: &BoogieDecl| match d {
        BoogieDecl::Axiom { expr, .. } => {
            super::expr::boogie_expr_mentions_var(expr, super::CTOR_THIS)
        }
        _ => false,
    };
    let is_in_axioms = ctx.decls.iter().any(is_in_axiom);
    if !is_in_axioms && ctx.ctor_this_procs.is_empty() {
        return;
    }
    ctx.decls.push(BoogieDecl::Const {
        name: super::CTOR_THIS.to_owned(),
        sort: BoogieSort::Ref,
        unique: false,
        uses: Vec::new(),
    });
    if !is_in_axioms {
        return;
    }
    for p in &mut ctx.procs {
        if !ctx.ctor_this_procs.contains(&p.name) {
            let is_null =
                BoogieExpr::eq(BoogieExpr::var(super::CTOR_THIS), BoogieExpr::var("null"));
            p.body.insert(0, BoogieCmd::Assume(is_null));
        }
    }
}

/// Declares the `$TyArgOf` functions in use and gives their values: from the class instantiation
/// where it is known, and from the `extends` clause for the parameters of a trait.
fn emit_ty_arg_fns(ctx: &mut LowerCtx<'_>) {
    let mut emitted = BTreeSet::new();
    loop {
        // An axiom for a trait can use the function of a class.
        let mut fns = ctx.ty_arg_fns.borrow().clone();
        fns.retain(|name, _| !emitted.contains(name));
        if fns.is_empty() {
            return;
        }
        for (name, (owner, idx)) in fns {
            emit_ty_arg_fn(ctx, &name, owner, idx);
            emitted.insert(name);
        }
    }
}

fn emit_ty_arg_fn(ctx: &mut LowerCtx<'_>, name: &str, owner: DefId, idx: usize) {
    let Some(owner_ty) = ctx.owner_self_ty(owner) else {
        return;
    };
    let sort = ctx.sort_of_ty(&owner_ty);
    let uses = vec![name.to_owned()];
    ctx.decls.push(BoogieDecl::Function {
        name: name.to_owned(),
        params: vec![("$o".to_owned(), sort.clone())],
        ret: BoogieSort::Int,
        body: None,
        uses: uses.clone(),
    });
    if sort != BoogieSort::Ref {
        return;
    }
    let o = BoogieExpr::var("$o");
    let arg_of = BoogieExpr::app(name, vec![o.clone()]);
    let mut facts = Vec::new();
    for (rtag, (class, args)) in ctx.ref_tag_classes.borrow().iter() {
        if *class == owner
            && let Some(arg) = args.get(idx)
        {
            facts.push(("$RefTypeTag", *rtag, ctx.type_tag_expr(arg)));
        }
    }
    let prev_this = ctx.cur_this.replace(o.clone());
    for class in &ctx.prog.program.classes {
        if class.id == owner {
            continue;
        }
        if let Some(arg) = super::stmt::find_trait_type_args(ctx, class.id, owner)
            .and_then(|targs| targs.get(idx).cloned())
            && ctx.has_owner_tag(&arg)
        {
            let tag = ctx.owner_tag_expr(&arg);
            facts.push(("dtype", i64::from(class.id.0), tag));
        }
    }
    ctx.cur_this = prev_this;
    for (type_fn, id, tag) in facts {
        let known = BoogieExpr::eq(
            BoogieExpr::app(type_fn, vec![o.clone()]),
            BoogieExpr::int(id),
        );
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("$o".to_owned(), BoogieSort::Ref)],
                vec![vec![arg_of.clone()]],
                None,
                BoogieExpr::implies(known, BoogieExpr::eq(arg_of.clone(), tag)),
            ),
            uses: uses.clone(),
        });
    }
}

fn emit_type_ctor_decls(ctx: &mut LowerCtx<'_>) {
    for (name, arity) in ctx.type_ctor_decls.take() {
        let params = (0..arity)
            .map(|i| (format!("$a{i}"), BoogieSort::Int))
            .collect();
        ctx.decls.push(BoogieDecl::Function {
            name: name.clone(),
            params,
            ret: BoogieSort::Int,
            body: None,
            uses: vec![name],
        });
    }
}

/// Declares `box_fn`/`unbox_fn` for `sort` and the `unbox(box(x)) == x` axiom.
fn emit_box_unbox_pair(
    ctx: &mut LowerCtx<'_>,
    box_fn: &str,
    unbox_fn: &str,
    sort: BoogieSort,
    uses: &[String],
) {
    ctx.decls.push(BoogieDecl::Function {
        name: box_fn.to_owned(),
        params: vec![("x".to_owned(), sort.clone())],
        ret: BoogieSort::Box,
        body: None,
        uses: uses.to_vec(),
    });
    ctx.decls.push(BoogieDecl::Function {
        name: unbox_fn.to_owned(),
        params: vec![("b".to_owned(), BoogieSort::Box)],
        ret: sort.clone(),
        body: None,
        uses: uses.to_vec(),
    });
    let x = BoogieExpr::var("x");
    let bx = BoogieExpr::app(box_fn, vec![x.clone()]);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("x".to_owned(), sort)],
            vec![vec![bx.clone()]],
            None,
            BoogieExpr::eq(BoogieExpr::app(unbox_fn, vec![bx]), x),
        ),
        uses: uses.to_vec(),
    });
}

fn emit_bv_box_decls(ctx: &mut LowerCtx<'_>) {
    let widths: Vec<u32> = ctx.bv_widths.iter().copied().collect();
    for w in widths {
        let box_fn = format!("Box_Bv{w}");
        let unbox_fn = format!("Unbox_Bv{w}");
        let uses = [box_fn.clone(), unbox_fn.clone()];
        emit_box_unbox_pair(ctx, &box_fn, &unbox_fn, BoogieSort::BitVec(w), &uses);
    }
}

fn emit_extra_fields(ctx: &mut LowerCtx<'_>) {
    if ctx.extra_fields.is_empty() {
        return;
    }
    let existing: HashSet<String> = ctx
        .decls
        .iter()
        .filter_map(|d| match d {
            BoogieDecl::Const { name, .. } => Some(name.clone()),
            _ => None,
        })
        .collect();
    let missing: Vec<String> = ctx
        .extra_fields
        .iter()
        .filter(|name| !existing.contains(*name))
        .cloned()
        .collect();
    for fname in missing {
        let uses = vec![fname.clone()];
        ctx.decls.push(BoogieDecl::Const {
            name: fname,
            sort: BoogieSort::Field,
            unique: true,
            uses,
        });
    }
}

fn ty_uses_heap(ty: &Ty) -> bool {
    match ty {
        Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. } => true,
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Ghost(t) => ty_uses_heap(t),
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_uses_heap(k) || ty_uses_heap(v),
        Ty::Tuple(ts) => ts.iter().any(ty_uses_heap),
        Ty::Subset { base, .. } | Ty::Newtype { base, .. } => ty_uses_heap(base),
        _ => false,
    }
}

fn assign_lhs_uses_heap(
    lhs: &TypedAssignLhs,
    heap_funcs: &HashSet<DefId>,
    heap_methods: &HashSet<DefId>,
) -> bool {
    match lhs {
        TypedAssignLhs::Local(_, _, ty, _) => ty_uses_heap(ty),
        TypedAssignLhs::Field { .. } => true,
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            matches!(receiver.ty, Ty::Array { .. })
                || expr_uses_heap(receiver, heap_funcs, heap_methods)
                || indices
                    .iter()
                    .any(|i| expr_uses_heap(i, heap_funcs, heap_methods))
        }
    }
}

#[allow(clippy::too_many_lines)]
pub(super) fn expr_uses_heap(
    expr: &TypedExpr,
    heap_funcs: &HashSet<DefId>,
    heap_methods: &HashSet<DefId>,
) -> bool {
    match &expr.kind {
        TypedExprKind::FieldRead { receiver, .. } => {
            !matches!(receiver.ty.unwrap_newtype_and_subset_base(), Ty::Ordinal)
        }
        TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. }
        | TypedExprKind::Old { .. }
        | TypedExprKind::Fresh { .. }
        | TypedExprKind::Allocated(_)
        | TypedExprKind::Assigned(_)
        | TypedExprKind::Unchanged { .. } => true,
        TypedExprKind::ArrayLength { receiver, .. }
        | TypedExprKind::ConstRef(_, _, Some(receiver), _) => {
            expr_uses_heap(receiver, heap_funcs, heap_methods)
        }
        TypedExprKind::Index { receiver, indices } => {
            matches!(receiver.ty, Ty::Array { .. })
                || expr_uses_heap(receiver, heap_funcs, heap_methods)
                || indices
                    .iter()
                    .any(|i| expr_uses_heap(i, heap_funcs, heap_methods))
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            matches!(receiver.ty, Ty::Array { .. })
                || expr_uses_heap(receiver, heap_funcs, heap_methods)
                || expr_uses_heap(index, heap_funcs, heap_methods)
                || expr_uses_heap(value, heap_funcs, heap_methods)
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            matches!(receiver.ty, Ty::Array { .. })
                || expr_uses_heap(receiver, heap_funcs, heap_methods)
                || start
                    .as_ref()
                    .is_some_and(|s| expr_uses_heap(s, heap_funcs, heap_methods))
                || end
                    .as_ref()
                    .is_some_and(|e| expr_uses_heap(e, heap_funcs, heap_methods))
        }
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            prefix_k,
            ..
        } => {
            heap_funcs.contains(func)
                || prefix_k
                    .as_ref()
                    .is_some_and(|k| expr_uses_heap(k, heap_funcs, heap_methods))
                || receiver
                    .as_ref()
                    .is_some_and(|r| expr_uses_heap(r, heap_funcs, heap_methods))
                || args
                    .iter()
                    .any(|a| expr_uses_heap(a, heap_funcs, heap_methods))
        }
        TypedExprKind::SeqDisplay(es)
        | TypedExprKind::MultiSetDisplay(es)
        | TypedExprKind::Tuple(es)
        | TypedExprKind::SetDisplay { elems: es, .. } => es
            .iter()
            .any(|e| expr_uses_heap(e, heap_funcs, heap_methods)),
        TypedExprKind::MapDisplay { entries, .. } => entries.iter().any(|(k, v)| {
            expr_uses_heap(k, heap_funcs, heap_methods)
                || expr_uses_heap(v, heap_funcs, heap_methods)
        }),
        TypedExprKind::SeqComprehension { len, init } => {
            expr_uses_heap(len, heap_funcs, heap_methods)
                || expr_uses_heap(init, heap_funcs, heap_methods)
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            triggers,
            ..
        } => {
            range
                .as_ref()
                .is_some_and(|r| expr_uses_heap(r, heap_funcs, heap_methods))
                || term
                    .as_ref()
                    .is_some_and(|t| expr_uses_heap(t, heap_funcs, heap_methods))
                || map_val
                    .as_ref()
                    .is_some_and(|v| expr_uses_heap(v, heap_funcs, heap_methods))
                || triggers
                    .iter()
                    .flatten()
                    .any(|e| expr_uses_heap(e, heap_funcs, heap_methods))
        }
        TypedExprKind::Cardinality(e)
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. } => {
            expr_uses_heap(e, heap_funcs, heap_methods)
        }
        TypedExprKind::Binary { left, right, .. } => {
            expr_uses_heap(left, heap_funcs, heap_methods)
                || expr_uses_heap(right, heap_funcs, heap_methods)
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            expr_uses_heap(k, heap_funcs, heap_methods)
                || expr_uses_heap(left, heap_funcs, heap_methods)
                || expr_uses_heap(right, heap_funcs, heap_methods)
        }
        TypedExprKind::ChainedRel { first, ops } => {
            expr_uses_heap(first, heap_funcs, heap_methods)
                || ops
                    .iter()
                    .any(|(_, r)| expr_uses_heap(r, heap_funcs, heap_methods))
        }
        TypedExprKind::DatatypeCtor { args, .. } => args
            .iter()
            .any(|a| expr_uses_heap(a, heap_funcs, heap_methods)),
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            expr_uses_heap(receiver, heap_funcs, heap_methods)
                || updates
                    .iter()
                    .any(|(_, v)| expr_uses_heap(v, heap_funcs, heap_methods))
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            expr_uses_heap(callee, heap_funcs, heap_methods)
                || args
                    .iter()
                    .any(|a| expr_uses_heap(a, heap_funcs, heap_methods))
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_uses_heap(cond, heap_funcs, heap_methods)
                || expr_uses_heap(then_branch, heap_funcs, heap_methods)
                || expr_uses_heap(else_branch, heap_funcs, heap_methods)
        }
        TypedExprKind::Let { rhs, body, .. } => {
            rhs.iter()
                .any(|r| expr_uses_heap(r, heap_funcs, heap_methods))
                || expr_uses_heap(body, heap_funcs, heap_methods)
        }
        TypedExprKind::Match { scrutinee, cases } => {
            expr_uses_heap(scrutinee, heap_funcs, heap_methods)
                || cases
                    .iter()
                    .any(|c| expr_uses_heap(&c.body, heap_funcs, heap_methods))
        }
        TypedExprKind::Quantifier {
            range,
            body,
            triggers,
            ..
        } => {
            range
                .as_ref()
                .is_some_and(|r| expr_uses_heap(r, heap_funcs, heap_methods))
                || expr_uses_heap(body, heap_funcs, heap_methods)
                || triggers
                    .iter()
                    .flatten()
                    .any(|e| expr_uses_heap(e, heap_funcs, heap_methods))
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            requires
                .iter()
                .any(|r| expr_uses_heap(r, heap_funcs, heap_methods))
                || reads
                    .iter()
                    .any(|r| expr_uses_heap(r, heap_funcs, heap_methods))
                || expr_uses_heap(body, heap_funcs, heap_methods)
        }
        TypedExprKind::StmtExpr { stmt, expr } => {
            stmt_uses_heap(stmt, heap_funcs, heap_methods)
                || expr_uses_heap(expr, heap_funcs, heap_methods)
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(..)
        | TypedExprKind::This
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => false,
    }
}

#[allow(clippy::too_many_lines)]
fn stmt_uses_heap(
    stmt: &TypedStmt,
    heap_funcs: &HashSet<DefId>,
    heap_methods: &HashSet<DefId>,
) -> bool {
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => stmts
            .iter()
            .any(|s| stmt_uses_heap(s, heap_funcs, heap_methods)),
        TypedStmtKind::Label { stmt: inner, .. } => stmt_uses_heap(inner, heap_funcs, heap_methods),
        TypedStmtKind::Opaque { ensures, body } => {
            ensures
                .iter()
                .any(|e| expr_uses_heap(&e.expr, heap_funcs, heap_methods))
                || body
                    .iter()
                    .any(|s| stmt_uses_heap(s, heap_funcs, heap_methods))
        }
        TypedStmtKind::VarDecl { vars, init } => {
            vars.iter().any(|v| ty_uses_heap(&v.ty))
                || init.as_ref().is_some_and(|i| match i {
                    TypedVarInit::Assign(rhs) => rhs.iter().any(|r| match r {
                        TypedAssignRhs::Expr(e) => expr_uses_heap(e, heap_funcs, heap_methods),
                        TypedAssignRhs::Havoc(_) => false,
                    }),
                    TypedVarInit::SuchThat { predicate: p, .. } => {
                        expr_uses_heap(p, heap_funcs, heap_methods)
                    }
                })
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            lhs.iter()
                .any(|l| assign_lhs_uses_heap(l, heap_funcs, heap_methods))
                || rhs.iter().any(|r| match r {
                    TypedAssignRhs::Expr(e) => expr_uses_heap(e, heap_funcs, heap_methods),
                    TypedAssignRhs::Havoc(_) => false,
                })
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            lhs.iter()
                .any(|l| assign_lhs_uses_heap(l, heap_funcs, heap_methods))
                || expr_uses_heap(predicate, heap_funcs, heap_methods)
        }
        TypedStmtKind::MethodCall {
            method,
            receiver,
            args,
            outs,
            by_block,
            ..
        } => {
            heap_methods.contains(method)
                || receiver
                    .as_ref()
                    .is_some_and(|r| expr_uses_heap(r, heap_funcs, heap_methods))
                || args
                    .iter()
                    .any(|a| expr_uses_heap(a, heap_funcs, heap_methods))
                || outs
                    .iter()
                    .any(|o| assign_lhs_uses_heap(o, heap_funcs, heap_methods))
                || by_block.as_ref().is_some_and(|b| {
                    b.iter()
                        .any(|s| stmt_uses_heap(s, heap_funcs, heap_methods))
                })
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => expr_uses_heap(e, heap_funcs, heap_methods),
        TypedStmtKind::Assert { expr, by_block, .. } => {
            expr_uses_heap(expr, heap_funcs, heap_methods)
                || by_block.as_ref().is_some_and(|b| {
                    b.iter()
                        .any(|s| stmt_uses_heap(s, heap_funcs, heap_methods))
                })
        }
        TypedStmtKind::Expect { expr, msg } => {
            expr_uses_heap(expr, heap_funcs, heap_methods)
                || msg
                    .as_ref()
                    .is_some_and(|m| expr_uses_heap(m, heap_funcs, heap_methods))
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            cond.as_ref()
                .is_some_and(|c| expr_uses_heap(c, heap_funcs, heap_methods))
                || then_branch
                    .iter()
                    .any(|s| stmt_uses_heap(s, heap_funcs, heap_methods))
                || else_branch
                    .as_ref()
                    .is_some_and(|el| stmt_uses_heap(el, heap_funcs, heap_methods))
        }
        TypedStmtKind::IfCase { cases } => cases.iter().any(|(g, b, _)| {
            expr_uses_heap(g, heap_funcs, heap_methods)
                || b.iter()
                    .any(|s| stmt_uses_heap(s, heap_funcs, heap_methods))
        }),
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            modifies,
            body,
        } => {
            !modifies.is_empty()
                || cond
                    .as_ref()
                    .is_some_and(|c| expr_uses_heap(c, heap_funcs, heap_methods))
                || invariants
                    .iter()
                    .any(|cl| expr_uses_heap(&cl.expr, heap_funcs, heap_methods))
                || decreases.iter().any(|d| match d {
                    TypedDecreases::Expr(e) => expr_uses_heap(e, heap_funcs, heap_methods),
                    TypedDecreases::Star(_) => false,
                })
                || body.as_ref().is_some_and(|b| {
                    b.iter()
                        .any(|s| stmt_uses_heap(s, heap_funcs, heap_methods))
                })
        }
        TypedStmtKind::For {
            var,
            start,
            end,
            invariants,
            decreases,
            modifies,
            body,
            ..
        } => {
            !modifies.is_empty()
                || ty_uses_heap(&var.ty)
                || expr_uses_heap(start, heap_funcs, heap_methods)
                || end
                    .as_ref()
                    .is_some_and(|e| expr_uses_heap(e, heap_funcs, heap_methods))
                || invariants
                    .iter()
                    .any(|cl| expr_uses_heap(&cl.expr, heap_funcs, heap_methods))
                || decreases.iter().any(|d| match d {
                    TypedDecreases::Expr(e) => expr_uses_heap(e, heap_funcs, heap_methods),
                    TypedDecreases::Star(_) => false,
                })
                || body.as_ref().is_some_and(|b| {
                    b.iter()
                        .any(|s| stmt_uses_heap(s, heap_funcs, heap_methods))
                })
        }
        TypedStmtKind::Forall {
            range,
            ensures,
            body,
            ..
        } => {
            range
                .as_ref()
                .is_some_and(|r| expr_uses_heap(r, heap_funcs, heap_methods))
                || ensures
                    .iter()
                    .any(|e| expr_uses_heap(e, heap_funcs, heap_methods))
                || body.as_ref().is_some_and(|b| {
                    b.iter()
                        .any(|s| stmt_uses_heap(s, heap_funcs, heap_methods))
                })
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            expr_uses_heap(scrutinee, heap_funcs, heap_methods)
                || cases.iter().any(|c| {
                    c.body
                        .iter()
                        .any(|s| stmt_uses_heap(s, heap_funcs, heap_methods))
                })
        }
        TypedStmtKind::Calc { lines, .. } => lines.iter().any(|l| {
            expr_uses_heap(&l.expr, heap_funcs, heap_methods)
                || l.hints
                    .iter()
                    .flatten()
                    .any(|s| stmt_uses_heap(s, heap_funcs, heap_methods))
        }),
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Yield(values) => values
            .iter()
            .any(|v| expr_uses_heap(v, heap_funcs, heap_methods)),
        TypedStmtKind::Modify { .. } => true,
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => false,
    }
}

pub(crate) fn is_twostate_fn(f: &FunctionHir) -> bool {
    matches!(
        f.kind,
        bayleaf_syntax::FunctionKind::TwostateFunction
            | bayleaf_syntax::FunctionKind::TwostatePredicate
    )
}

fn compute_heap_usage(prog: &ResolvedProgram) -> (HashSet<DefId>, HashSet<DefId>) {
    let mut heap_funcs = HashSet::new();
    let mut heap_methods = HashSet::new();
    loop {
        let mut changed = false;
        for f in &prog.functions {
            if heap_funcs.contains(&f.id) {
                continue;
            }
            let uses = is_twostate_fn(f)
                || !f.reads.is_empty()
                || f.reads_star
                || f.requires
                    .iter()
                    .chain(&f.ensures)
                    .any(|cl| expr_uses_heap(&cl.expr, &heap_funcs, &heap_methods))
                || f.decreases.iter().any(|d| match d {
                    TypedDecreases::Expr(e) => expr_uses_heap(e, &heap_funcs, &heap_methods),
                    TypedDecreases::Star(_) => false,
                })
                || f.body
                    .as_ref()
                    .is_some_and(|b| expr_uses_heap(b, &heap_funcs, &heap_methods));
            if uses && heap_funcs.insert(f.id) {
                changed = true;
            }
        }
        for m in &prog.methods {
            if heap_methods.contains(&m.id) {
                continue;
            }
            let uses = matches!(m.kind, bayleaf_syntax::MethodKind::TwostateLemma)
                || !m.reads.is_empty()
                || !m.modifies.is_empty()
                || m.this_param.as_ref().is_some_and(|tp| ty_uses_heap(&tp.ty))
                || m.params
                    .iter()
                    .chain(&m.returns)
                    .any(|p| ty_uses_heap(&p.ty))
                || m.requires
                    .iter()
                    .chain(&m.ensures)
                    .any(|cl| expr_uses_heap(&cl.expr, &heap_funcs, &heap_methods))
                || m.decreases.iter().any(|d| match d {
                    TypedDecreases::Expr(e) => expr_uses_heap(e, &heap_funcs, &heap_methods),
                    TypedDecreases::Star(_) => false,
                })
                || m.body.as_ref().is_some_and(|b| {
                    b.iter()
                        .any(|s| stmt_uses_heap(s, &heap_funcs, &heap_methods))
                });
            if uses && heap_methods.insert(m.id) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (heap_funcs, heap_methods)
}

fn emit_field_decls(
    ctx: &mut LowerCtx<'_>,
    owner_def_id: Option<DefId>,
    owner_bname: &str,
    fields: &[FieldHir],
    owner_ids: Option<&[DefId]>,
    seen: &mut HashSet<String>,
) {
    for fld in fields {
        let fname = if owner_def_id.is_some() {
            ctx.resolve_field_boogie_name(owner_def_id, &bayleaf_resolve::Ty::Int, &fld.name)
        } else {
            format!("{owner_bname}.{}", fld.name)
        };
        if !seen.insert(fname.clone()) {
            continue;
        }
        let uses = vec![fname.clone()];
        ctx.decls.push(BoogieDecl::Const {
            name: fname.clone(),
            sort: BoogieSort::Field,
            unique: true,
            uses: uses.clone(),
        });
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::eq(
                BoogieExpr::app("FDim", vec![BoogieExpr::var(&fname)]),
                BoogieExpr::int(0),
            ),
            uses: uses.clone(),
        });
        if !fld.is_ghost && ctx.has_ghost_frames {
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::not(BoogieExpr::app(
                    "$IsGhostField",
                    vec![BoogieExpr::var(&fname)],
                )),
                uses: uses.clone(),
            });
        }

        if owner_ids.is_none_or(<[DefId]>::is_empty) {
            continue;
        }

        let o = BoogieExpr::var("o");
        // The type parameters in the type of the field are those of `o`.
        let prev_this = ctx.cur_this.replace(o.clone());
        let axiom = ctx.field_type_axiom(&fname, &fld.ty, Some(fld.is_ghost), &o);
        ctx.cur_this = prev_this;
        if let Some(expr) = axiom {
            ctx.decls.push(BoogieDecl::Axiom { expr, uses });
        }
    }
}

impl LowerCtx<'_> {
    /// In each good heap, the field `name` of `obj` has its type. With `is_ghost`, `obj` is a
    /// quantified variable, and the axiom leaves out the object of a constructor if the type can
    /// be empty. Without it, `obj` is that object.
    /// `cur_this` must be `obj`, because the type parameters in `ty` are those of `obj`.
    pub(super) fn field_type_axiom(
        &self,
        name: &str,
        ty: &Ty,
        is_ghost: Option<bool>,
        obj: &BoogieExpr,
    ) -> Option<BoogieExpr> {
        let h = BoogieExpr::var("h");
        let read = BoogieExpr::app("read", vec![h.clone(), obj.clone(), BoogieExpr::var(name)]);
        let value = self.unbox_expr(read.clone(), ty);
        let is_allocated = read_alloc(h.clone(), obj.clone());
        let facts = [
            self.type_constraint(&value, ty),
            self.dtype_assumption(&value, ty),
            self.alloc_constraint(&value, ty, &h)
                .map(|a| BoogieExpr::implies(is_allocated.clone(), a)),
        ];
        let facts = facts.into_iter().flatten().reduce(BoogieExpr::and)?;
        let mut guards = vec![
            BoogieExpr::app("$IsGoodHeap", vec![h]),
            BoogieExpr::neq(obj.clone(), BoogieExpr::var("null")),
            is_allocated,
        ];
        let mut vars = vec![("h".to_owned(), BoogieSort::Heap)];
        if let Some(is_ghost) = is_ghost {
            vars.push(("o".to_owned(), BoogieSort::Ref));
            if self.lacks_default(is_ghost, ty) {
                let ctor_this = BoogieExpr::var(super::CTOR_THIS);
                guards.push(BoogieExpr::neq(obj.clone(), ctor_this));
            }
        }
        Some(BoogieExpr::forall(
            vars,
            vec![vec![read]],
            None,
            BoogieExpr::implies(conjunction(guards), facts),
        ))
    }
}

fn emit_classes_and_traits(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let prog = ctx.prog;
    let classes = &prog.program.classes;
    let traits = &prog.program.traits;
    let mut trait_implementors: HashMap<DefId, Vec<DefId>> = HashMap::new();
    for cls in classes {
        if !reachable.classes.contains(&cls.id) {
            continue;
        }
        for tid in ctx.collect_trait_ancestors(&cls.extends) {
            trait_implementors.entry(tid).or_default().push(cls.id);
        }
    }
    let mut seen = HashSet::new();
    for tr in traits {
        if reachable.traits.contains(&tr.id) {
            let impls = trait_implementors
                .get(&tr.id)
                .map_or(&[][..], Vec::as_slice);
            emit_field_decls(
                ctx,
                Some(tr.id),
                &tr.boogie_name,
                &tr.fields,
                Some(impls),
                &mut seen,
            );
        }
    }
    for cls in classes {
        if reachable.classes.contains(&cls.id) {
            let cid = [cls.id];
            emit_field_decls(
                ctx,
                Some(cls.id),
                &cls.boogie_name,
                &cls.fields,
                Some(&cid),
                &mut seen,
            );
            for short_name in &cls.immutable_fields {
                let fname = ctx.resolve_field_boogie_name(
                    Some(cls.id),
                    &bayleaf_resolve::Ty::Int,
                    short_name,
                );
                if !seen.contains(&fname) {
                    continue;
                }
                let h0 = BoogieExpr::var("h0");
                let h1 = BoogieExpr::var("h1");
                let o = BoogieExpr::var("o");
                let heap_succ = BoogieExpr::app("$HeapSucc", vec![h0.clone(), h1.clone()]);
                let read1 = BoogieExpr::app("read", vec![h1, o.clone(), BoogieExpr::var(&fname)]);
                let read0 =
                    BoogieExpr::app("read", vec![h0.clone(), o.clone(), BoogieExpr::var(&fname)]);
                let o_alloc = read_alloc(h0, o.clone());
                let guard = BoogieExpr::and(
                    heap_succ.clone(),
                    BoogieExpr::and(BoogieExpr::neq(o, BoogieExpr::var("null")), o_alloc),
                );
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        vec![
                            ("h0".to_owned(), BoogieSort::Heap),
                            ("h1".to_owned(), BoogieSort::Heap),
                            ("o".to_owned(), BoogieSort::Ref),
                        ],
                        vec![vec![heap_succ, read1.clone()]],
                        None,
                        BoogieExpr::implies(guard, BoogieExpr::eq(read1, read0)),
                    ),
                    uses: vec![fname],
                });
            }
        }
    }
}

fn emit_opaque_sorts(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let mut names = reachable.opaque_names.clone();
    for op in &ctx.prog.program.opaques {
        if reachable.opaques.contains(&op.id) {
            names.insert(op.name.clone());
        }
    }
    for op_name in names {
        let sort_name = format!("Opaque.{op_name}");
        ctx.decls.push(BoogieDecl::Sort(sort_name.clone()));
        let sort = BoogieSort::Named(sort_name.clone());
        let box_fn = format!("Box_{sort_name}");
        let unbox_fn = format!("Unbox_{sort_name}");
        let uses = vec![sort_name, box_fn.clone(), unbox_fn.clone()];
        emit_box_unbox_pair(ctx, &box_fn, &unbox_fn, sort, &uses);
        let b = BoogieExpr::var("b");
        let ub = BoogieExpr::app(&unbox_fn, vec![b.clone()]);
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("b".to_owned(), BoogieSort::Box)],
                vec![vec![ub.clone()]],
                None,
                BoogieExpr::eq(BoogieExpr::app(&box_fn, vec![ub]), b),
            ),
            uses,
        });
    }
}

fn collect_ty_datatypes(ty: &Ty, out: &mut HashSet<DefId>) {
    match ty {
        Ty::Datatype { id, args, .. } => {
            out.insert(*id);
            for a in args {
                collect_ty_datatypes(a, out);
            }
        }
        Ty::Seq(inner)
        | Ty::Set(inner)
        | Ty::ISet(inner)
        | Ty::MultiSet(inner)
        | Ty::Ghost(inner)
        | Ty::Newtype { base: inner, .. } => collect_ty_datatypes(inner, out),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            collect_ty_datatypes(k, out);
            collect_ty_datatypes(v, out);
        }
        Ty::Tuple(elems) => {
            for e in elems {
                collect_ty_datatypes(e, out);
            }
        }
        Ty::Subset { base, args, .. } => {
            collect_ty_datatypes(base, out);
            for a in args {
                collect_ty_datatypes(a, out);
            }
        }
        Ty::Opaque { args, .. } | Ty::Class { args, .. } | Ty::Trait { args, .. } => {
            for a in args {
                collect_ty_datatypes(a, out);
            }
        }
        Ty::Arrow { params, ret, .. } => {
            for p in params {
                collect_ty_datatypes(p, out);
            }
            collect_ty_datatypes(ret, out);
        }
        Ty::Array { elem, .. } => collect_ty_datatypes(elem, out),
        Ty::Bool
        | Ty::Int
        | Ty::Nat
        | Ty::Real
        | Ty::Char
        | Ty::BitVec(_)
        | Ty::Ordinal
        | Ty::Field
        | Ty::Object { .. }
        | Ty::TypeParam { .. }
        | Ty::Proxy(_)
        | Ty::Error => {}
    }
}

fn compute_recursive_datatypes(prog: &bayleaf_rewrite::RewrittenProgram) -> HashSet<DefId> {
    let mut edges: HashMap<DefId, HashSet<DefId>> = HashMap::new();
    for dt in &prog.program.datatypes {
        let entry = edges.entry(dt.id).or_default();
        for ctor in &dt.ctors {
            for p in &ctor.params {
                collect_ty_datatypes(&p.ty, entry);
            }
        }
    }
    let mut recursive = HashSet::new();
    for &start in edges.keys() {
        let mut stack: Vec<DefId> = edges
            .get(&start)
            .map_or_else(Vec::new, |s| s.iter().copied().collect());
        let mut seen = HashSet::new();
        while let Some(cur) = stack.pop() {
            if cur == start {
                recursive.insert(start);
                break;
            }
            if seen.insert(cur)
                && let Some(nexts) = edges.get(&cur)
            {
                stack.extend(nexts.iter().copied());
            }
        }
    }
    recursive
}

/// A rank axiom; `gate_rank` makes it conditional on `$RankUsed`.
fn rank_axiom(expr: BoogieExpr, uses: Vec<String>, gate_rank: bool) -> BoogieDecl {
    if gate_rank {
        BoogieDecl::GatedAxiom {
            expr,
            gate: "$RankUsed".to_owned(),
            uses,
        }
    } else {
        BoogieDecl::Axiom { expr, uses }
    }
}

#[allow(clippy::too_many_arguments)]
fn push_container_rank_axiom(
    ctx: &mut LowerCtx<'_>,
    qv: Vec<(String, BoogieSort)>,
    ctor_term: &BoogieExpr,
    trig_term: BoogieExpr,
    guard: BoogieExpr,
    ranked_box: BoogieExpr,
    uses: Vec<String>,
    gate_rank: bool,
) {
    let rk = BoogieExpr::bin(
        BBinOp::Lt,
        BoogieExpr::app(
            "DtRank",
            vec![BoogieExpr::app("Unbox_Dt", vec![ranked_box])],
        ),
        BoogieExpr::app("DtRank", vec![ctor_term.clone()]),
    );
    let expr = BoogieExpr::forall(
        qv,
        vec![vec![ctor_term.clone(), trig_term]],
        None,
        BoogieExpr::implies(guard, rk),
    );
    ctx.decls.push(rank_axiom(expr, uses, gate_rank));
}

fn emit_container_rank_axioms(
    ctx: &mut LowerCtx<'_>,
    field_ty: &Ty,
    field_arg: &BoogieExpr,
    arg_vars: &[(String, BoogieSort)],
    ctor_term: &BoogieExpr,
    dt_uses: &[String],
    gate_rank: bool,
) {
    let mut qv = arg_vars.to_vec();
    qv.push(("$e".to_owned(), BoogieSort::Box));
    let ev = BoogieExpr::var("$e");
    match field_ty.unwrap_subset_base() {
        Ty::Set(inner) | Ty::ISet(inner)
            if matches!(inner.unwrap_subset_base(), Ty::Datatype { .. }) =>
        {
            let elem = BoogieExpr::Select(Box::new(field_arg.clone()), Box::new(ev.clone()));
            push_container_rank_axiom(
                ctx,
                qv,
                ctor_term,
                elem.clone(),
                elem,
                ev,
                dt_uses.to_vec(),
                gate_rank,
            );
        }
        Ty::Seq(inner) if matches!(inner.unwrap_subset_base(), Ty::Datatype { .. }) => {
            let mut qv_i = arg_vars.to_vec();
            qv_i.push(("$i".to_owned(), BoogieSort::Int));
            let iv = BoogieExpr::var("$i");
            let in_bounds = BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), iv.clone()),
                BoogieExpr::bin(
                    BBinOp::Lt,
                    iv.clone(),
                    BoogieExpr::app("Seq#Length", vec![field_arg.clone()]),
                ),
            );
            let idx = BoogieExpr::app("Seq#Index", vec![field_arg.clone(), iv]);
            push_container_rank_axiom(
                ctx,
                qv_i,
                ctor_term,
                idx.clone(),
                in_bounds,
                idx,
                dt_uses.to_vec(),
                gate_rank,
            );
        }
        Ty::MultiSet(inner) if matches!(inner.unwrap_subset_base(), Ty::Datatype { .. }) => {
            let sel = BoogieExpr::Select(Box::new(field_arg.clone()), Box::new(ev.clone()));
            let pos = BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), sel.clone());
            push_container_rank_axiom(
                ctx,
                qv,
                ctor_term,
                sel,
                pos,
                ev,
                dt_uses.to_vec(),
                gate_rank,
            );
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            let dom = BoogieExpr::Select(
                Box::new(BoogieExpr::app("Map#Domain", vec![field_arg.clone()])),
                Box::new(ev.clone()),
            );
            let uses = dt_uses.to_vec();
            if matches!(k.unwrap_subset_base(), Ty::Datatype { .. }) {
                push_container_rank_axiom(
                    ctx,
                    qv.clone(),
                    ctor_term,
                    dom.clone(),
                    dom.clone(),
                    ev.clone(),
                    uses.clone(),
                    gate_rank,
                );
            }
            if matches!(v.unwrap_subset_base(), Ty::Datatype { .. }) {
                let el = BoogieExpr::Select(
                    Box::new(BoogieExpr::app("Map#Elements", vec![field_arg.clone()])),
                    Box::new(ev),
                );
                push_container_rank_axiom(ctx, qv, ctor_term, el.clone(), dom, el, uses, gate_rank);
            }
        }
        _ => {}
    }
}

fn emit_alloc_collection_helpers(ctx: &mut LowerCtx<'_>) {
    emit_alloc_set_ref_helper(ctx);
    emit_alloc_seq_ref_helper(ctx);
}

fn emit_alloc_set_ref_helper(ctx: &mut LowerCtx<'_>) {
    let h = BoogieExpr::var("h");
    let s = BoogieExpr::var("s");
    let bx = BoogieExpr::var("$bx");
    let set_fn = "$Alloc#SetRef".to_owned();
    let set_uses = vec![set_fn.clone()];
    ctx.decls.push(BoogieDecl::Function {
        name: set_fn.clone(),
        params: vec![
            ("h".to_owned(), BoogieSort::Heap),
            ("s".to_owned(), BoogieSort::Set),
        ],
        ret: BoogieSort::Bool,
        body: None,
        uses: set_uses.clone(),
    });
    let set_alloc = BoogieExpr::app(&set_fn, vec![h.clone(), s.clone()]);
    let set_mem = BoogieExpr::Select(Box::new(s), Box::new(bx.clone()));
    let unboxed_bx = BoogieExpr::app("Unbox_Ref", vec![bx]);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("s".to_owned(), BoogieSort::Set),
                ("$bx".to_owned(), BoogieSort::Box),
            ],
            vec![vec![set_alloc.clone(), set_mem.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(set_alloc, set_mem),
                ref_is_alloc_expr(&h, unboxed_bx),
            ),
        ),
        uses: set_uses.clone(),
    });
    ctx.decls.push(heap_monotonic_axiom(
        &set_fn,
        "s",
        BoogieSort::Set,
        set_uses,
    ));
}

fn emit_alloc_seq_ref_helper(ctx: &mut LowerCtx<'_>) {
    let h = BoogieExpr::var("h");
    let q = BoogieExpr::var("q");
    let idx = BoogieExpr::var("$i");
    let seq_fn = "$Alloc#SeqRef".to_owned();
    let seq_uses = vec![seq_fn.clone()];
    ctx.decls.push(BoogieDecl::Function {
        name: seq_fn.clone(),
        params: vec![
            ("h".to_owned(), BoogieSort::Heap),
            ("q".to_owned(), BoogieSort::Seq),
        ],
        ret: BoogieSort::Bool,
        body: None,
        uses: seq_uses.clone(),
    });
    let seq_alloc = BoogieExpr::app(&seq_fn, vec![h.clone(), q.clone()]);
    let seq_elem = BoogieExpr::app("Seq#Index", vec![q.clone(), idx.clone()]);
    let unboxed_elem = BoogieExpr::app("Unbox_Ref", vec![seq_elem.clone()]);
    let in_bounds = BoogieExpr::and(
        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), idx.clone()),
        BoogieExpr::bin(BBinOp::Lt, idx, BoogieExpr::app("Seq#Length", vec![q])),
    );
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("q".to_owned(), BoogieSort::Seq),
                ("$i".to_owned(), BoogieSort::Int),
            ],
            vec![vec![seq_alloc.clone(), seq_elem]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(seq_alloc, in_bounds),
                ref_is_alloc_expr(&h, unboxed_elem),
            ),
        ),
        uses: seq_uses.clone(),
    });
    ctx.decls.push(heap_monotonic_axiom(
        &seq_fn,
        "q",
        BoogieSort::Seq,
        seq_uses,
    ));
}

fn emit_datatypes(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    ctx.alloc_datatypes = compute_alloc_datatypes(ctx, reachable);
    let instantiated_specs = seed_instantiated_datatypes(ctx, reachable);
    let prog = ctx.prog;
    let recursive_dts = compute_recursive_datatypes(prog);
    let has_recursive_dts = !recursive_dts.is_empty();
    for dt in &prog.program.datatypes {
        if !reachable.datatypes.contains(&dt.id) {
            continue;
        }
        let gate_rank =
            !(recursive_dts.contains(&dt.id) || (has_recursive_dts && !dt.type_params.is_empty()));
        let (is_name, dt_uses, ctor_names, disc_names, all_fields) = emit_datatype_decls(ctx, dt);
        for (c_idx, ctor) in dt.ctors.iter().enumerate() {
            emit_datatype_ctor_axioms(
                ctx,
                dt,
                c_idx,
                ctor,
                &ctor_names[c_idx],
                &disc_names,
                &is_name,
                &dt_uses,
                gate_rank,
            );
        }
        emit_datatype_exhaustiveness_axioms(ctx, dt, &is_name, &dt_uses, &ctor_names, &disc_names);
        super::coinduction::emit_codatatype_eq_decls(ctx, dt, &dt_uses);
        if ctx.alloc_datatypes.contains(&dt.id) {
            emit_datatype_alloc_axioms(ctx, dt, &ctor_names, &disc_names, &all_fields);
        }
    }
    ctx.instantiated_dt_specs.clone_from(&instantiated_specs);
    emit_instantiated_datatype_predicates(ctx, &instantiated_specs);
}

#[allow(clippy::type_complexity)]
fn emit_datatype_decls(
    ctx: &mut LowerCtx<'_>,
    dt: &DatatypeHir,
) -> (
    String,
    Vec<String>,
    Vec<String>,
    Vec<String>,
    Vec<(String, BoogieSort)>,
) {
    let is_name = format!("$Is_{}", dt.boogie_name);
    let dt_uses = vec![dt.boogie_name.clone(), is_name.clone()];
    ctx.decls.push(BoogieDecl::Function {
        name: is_name.clone(),
        params: vec![("d".to_owned(), BoogieSort::Datatype)],
        ret: BoogieSort::Bool,
        body: None,
        uses: dt_uses.clone(),
    });

    let mut ctor_names = Vec::with_capacity(dt.ctors.len());
    let mut disc_names = Vec::with_capacity(dt.ctors.len());
    let mut all_fields: Vec<(String, BoogieSort)> = Vec::new();
    let mut seen_fields = HashSet::new();

    for ctor in &dt.ctors {
        let c_fn = format!("{}.{}", dt.boogie_name, ctor.name);
        let ctor_disc = format!("is#{}.{}", dt.boogie_name, ctor.name);
        ctor_names.push(c_fn.clone());
        disc_names.push(ctor_disc.clone());

        let params: Vec<(String, BoogieSort)> = ctor
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let s = ctx.sort_of_ty(&p.ty);
                if seen_fields.insert(p.name.clone()) {
                    all_fields.push((p.name.clone(), s.clone()));
                }
                (format!("a{i}"), s)
            })
            .collect();

        let mut c_uses = dt_uses.clone();
        c_uses.push(c_fn.clone());
        c_uses.push(ctor_disc.clone());

        if ctor.params.is_empty() {
            ctx.decls.push(BoogieDecl::Const {
                name: c_fn,
                sort: BoogieSort::Datatype,
                unique: false,
                uses: c_uses.clone(),
            });
        } else {
            ctx.decls.push(BoogieDecl::Function {
                name: c_fn,
                params,
                ret: BoogieSort::Datatype,
                body: None,
                uses: c_uses.clone(),
            });
        }

        ctx.decls.push(BoogieDecl::Function {
            name: ctor_disc,
            params: vec![("d".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Bool,
            body: None,
            uses: c_uses,
        });
    }

    for (fname, fsort) in &all_fields {
        let dest_fn = super::dt_destructor_name(dt, fname);
        let mut f_uses = dt_uses.clone();
        f_uses.push(dest_fn.clone());
        ctx.decls.push(BoogieDecl::Function {
            name: dest_fn,
            params: vec![("d".to_owned(), BoogieSort::Datatype)],
            ret: fsort.clone(),
            body: None,
            uses: f_uses,
        });
    }

    (is_name, dt_uses, ctor_names, disc_names, all_fields)
}

#[allow(clippy::too_many_arguments)]
fn emit_datatype_ctor_axioms(
    ctx: &mut LowerCtx<'_>,
    dt: &DatatypeHir,
    c_idx: usize,
    ctor: &bayleaf_resolve::hir::DatatypeCtorHir,
    c_fn: &str,
    disc_names: &[String],
    is_name: &str,
    dt_uses: &[String],
    gate_rank: bool,
) {
    let disc_fn = &disc_names[c_idx];
    let arg_vars: Vec<(String, BoogieSort)> = ctor
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| (format!("$a{i}"), ctx.sort_of_ty(&p.ty)))
        .collect();
    let arg_exprs: Vec<BoogieExpr> = arg_vars.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
    let ctor_term = if ctor.params.is_empty() {
        BoogieExpr::var(c_fn)
    } else {
        BoogieExpr::app(c_fn, arg_exprs.clone())
    };

    let mut fact = BoogieExpr::app(disc_fn, vec![ctor_term.clone()]);
    for (o_idx, o_disc) in disc_names.iter().enumerate() {
        if o_idx != c_idx {
            fact = BoogieExpr::and(
                fact,
                BoogieExpr::not(BoogieExpr::app(o_disc, vec![ctor_term.clone()])),
            );
        }
    }
    let mut rank_facts: Vec<BoogieExpr> = Vec::new();
    for (f_idx, field) in ctor.params.iter().enumerate() {
        let dest_fn = super::dt_destructor_name(dt, &field.name);
        let proj = BoogieExpr::app(&dest_fn, vec![ctor_term.clone()]);
        fact = BoogieExpr::and(fact, BoogieExpr::eq(proj, arg_exprs[f_idx].clone()));
        let field_sort = ctx.sort_of_ty(&field.ty);
        let rank_lt = if field_sort == BoogieSort::Datatype {
            Some(BoogieExpr::app("DtRank", vec![arg_exprs[f_idx].clone()]))
        } else if field_sort == BoogieSort::Seq {
            Some(BoogieExpr::app("Seq#Rank", vec![arg_exprs[f_idx].clone()]))
        } else if field_sort == BoogieSort::Box {
            Some(BoogieExpr::app(
                "DtRank",
                vec![BoogieExpr::app("Unbox_Dt", vec![arg_exprs[f_idx].clone()])],
            ))
        } else {
            None
        };
        if let Some(lhs_rank) = rank_lt {
            rank_facts.push(BoogieExpr::bin(
                BBinOp::Lt,
                lhs_rank,
                BoogieExpr::app("DtRank", vec![ctor_term.clone()]),
            ));
        }
        emit_container_rank_axioms(
            ctx,
            &field.ty,
            &arg_exprs[f_idx],
            &arg_vars,
            &ctor_term,
            dt_uses,
            gate_rank,
        );
    }

    emit_dt_ctor_is_and_lit(
        ctx, ctor, c_fn, is_name, dt_uses, &arg_vars, &arg_exprs, &ctor_term, fact,
    );
    if let Some(first) = rank_facts.into_iter().reduce(BoogieExpr::and) {
        let expr = if arg_vars.is_empty() {
            first
        } else {
            BoogieExpr::forall(arg_vars, vec![vec![ctor_term]], None, first)
        };
        ctx.decls
            .push(rank_axiom(expr, dt_uses.to_vec(), gate_rank));
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_dt_ctor_is_and_lit(
    ctx: &mut LowerCtx<'_>,
    ctor: &bayleaf_resolve::hir::DatatypeCtorHir,
    c_fn: &str,
    is_name: &str,
    dt_uses: &[String],
    arg_vars: &[(String, BoogieSort)],
    arg_exprs: &[BoogieExpr],
    ctor_term: &BoogieExpr,
    fact: BoogieExpr,
) {
    let mut prem = BoogieExpr::BoolLit(true);
    for (f_idx, field) in ctor.params.iter().enumerate() {
        if let Some(c) = ctx.type_constraint(&arg_exprs[f_idx], &field.ty) {
            prem = BoogieExpr::and(prem, c);
        }
    }
    let is_term = BoogieExpr::app(is_name, vec![ctor_term.clone()]);

    if arg_vars.is_empty() {
        ctx.decls.push(BoogieDecl::Axiom {
            expr: fact,
            uses: dt_uses.to_vec(),
        });
        ctx.decls.push(BoogieDecl::Axiom {
            expr: is_term,
            uses: dt_uses.to_vec(),
        });
    } else {
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(arg_vars.to_vec(), vec![vec![ctor_term.clone()]], None, fact),
            uses: dt_uses.to_vec(),
        });
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                arg_vars.to_vec(),
                vec![vec![ctor_term.clone()]],
                None,
                BoogieExpr::implies(prem, is_term),
            ),
            uses: dt_uses.to_vec(),
        });
        let lit_args: Vec<BoogieExpr> = ctor
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| ctx.lit_wrap(arg_exprs[i].clone(), &p.ty))
            .collect();
        let lit_ctor = BoogieExpr::app("LitDt", vec![ctor_term.clone()]);
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                arg_vars.to_vec(),
                vec![vec![lit_ctor.clone()]],
                None,
                BoogieExpr::eq(lit_ctor, BoogieExpr::app(c_fn, lit_args)),
            ),
            uses: dt_uses.to_vec(),
        });
    }
}

fn emit_datatype_exhaustiveness_axioms(
    ctx: &mut LowerCtx<'_>,
    dt: &DatatypeHir,
    is_name: &str,
    dt_uses: &[String],
    ctor_names: &[String],
    disc_names: &[String],
) {
    let d = BoogieExpr::var("d");
    let mut disj = BoogieExpr::BoolLit(false);
    for dn in disc_names {
        disj = BoogieExpr::or(disj, BoogieExpr::app(dn, vec![d.clone()]));
    }
    let triggers = if dt.ctors.len() > 1 {
        disc_names
            .iter()
            .map(|dn| {
                vec![
                    BoogieExpr::app(dn, vec![d.clone()]),
                    BoogieExpr::app(is_name, vec![d.clone()]),
                ]
            })
            .collect()
    } else {
        vec![vec![BoogieExpr::app(is_name, vec![d.clone()])]]
    };
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("d".to_owned(), BoogieSort::Datatype)],
            triggers,
            None,
            BoogieExpr::implies(BoogieExpr::app(is_name, vec![d]), disj),
        ),
        uses: dt_uses.to_vec(),
    });

    for (c_idx, ctor) in dt.ctors.iter().enumerate() {
        let dvar = BoogieExpr::var("d");
        let disc_expr = BoogieExpr::app(&disc_names[c_idx], vec![dvar.clone()]);
        let mut eqs = BoogieExpr::BoolLit(true);
        for (o_idx, o_disc) in disc_names.iter().enumerate() {
            if o_idx != c_idx {
                eqs = BoogieExpr::and(
                    eqs,
                    BoogieExpr::not(BoogieExpr::app(o_disc, vec![dvar.clone()])),
                );
            }
        }
        let reconstructed = if ctor.params.is_empty() {
            BoogieExpr::var(&ctor_names[c_idx])
        } else {
            let fields: Vec<BoogieExpr> = ctor
                .params
                .iter()
                .map(|p| {
                    BoogieExpr::app(super::dt_destructor_name(dt, &p.name), vec![dvar.clone()])
                })
                .collect();
            BoogieExpr::app(&ctor_names[c_idx], fields)
        };
        eqs = BoogieExpr::and(eqs, BoogieExpr::eq(dvar.clone(), reconstructed));
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("d".to_owned(), BoogieSort::Datatype)],
                vec![vec![disc_expr.clone()]],
                None,
                BoogieExpr::implies(disc_expr, eqs),
            ),
            uses: dt_uses.to_vec(),
        });

        for field in &ctor.params {
            let f_expr = BoogieExpr::app(
                super::dt_destructor_name(dt, &field.name),
                vec![dvar.clone()],
            );
            let fc = [
                ctx.type_constraint(&f_expr, &field.ty),
                LowerCtx::quant_binder_type_guard(&f_expr, &field.ty),
            ]
            .into_iter()
            .flatten()
            .reduce(BoogieExpr::and);
            if let Some(fc) = fc {
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        vec![("d".to_owned(), BoogieSort::Datatype)],
                        vec![vec![f_expr]],
                        None,
                        BoogieExpr::implies(
                            BoogieExpr::and(
                                BoogieExpr::app(is_name, vec![dvar.clone()]),
                                BoogieExpr::app(&disc_names[c_idx], vec![dvar.clone()]),
                            ),
                            fc,
                        ),
                    ),
                    uses: dt_uses.to_vec(),
                });
            }
        }
    }
}

fn ty_needs_alloc_tracking(ctx: &LowerCtx<'_>, ty: &Ty, alloc_dts: &HashSet<DefId>) -> bool {
    if ctx.is_ref_ty(ty) {
        return true;
    }
    match ty.unwrap_subset_base() {
        Ty::Datatype { id, args, .. } => {
            alloc_dts.contains(id)
                || args
                    .iter()
                    .any(|a| ty_needs_alloc_tracking(ctx, a, alloc_dts))
        }
        Ty::Set(inner) | Ty::ISet(inner) | Ty::Seq(inner) => {
            ty_needs_alloc_tracking(ctx, inner, alloc_dts)
        }
        Ty::Tuple(elems) => elems
            .iter()
            .any(|e| ty_needs_alloc_tracking(ctx, e, alloc_dts)),
        _ => false,
    }
}

fn compute_alloc_datatypes(ctx: &LowerCtx<'_>, reachable: &ReachableDefs) -> HashSet<DefId> {
    let mut alloc_dts = HashSet::new();
    loop {
        let mut changed = false;
        for dt in &ctx.prog.program.datatypes {
            if !reachable.datatypes.contains(&dt.id) || alloc_dts.contains(&dt.id) {
                continue;
            }
            let needs = dt.ctors.iter().any(|c| {
                c.params
                    .iter()
                    .any(|p| ty_needs_alloc_tracking(ctx, &p.ty, &alloc_dts))
            });
            if needs {
                alloc_dts.insert(dt.id);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    alloc_dts
}

fn emit_datatype_destructor_alloc_axioms(
    ctx: &mut LowerCtx<'_>,
    dt: &DatatypeHir,
    ctor_params: &[bayleaf_resolve::DatatypeFieldHir],
    disc_name: &str,
    alloc_fn: &str,
    field_sorts: &HashMap<&str, &BoogieSort>,
) {
    let h = BoogieExpr::var("h");
    let dvar = BoogieExpr::var("d");
    let disc_term = BoogieExpr::app(disc_name, vec![dvar.clone()]);
    let alloc_d = BoogieExpr::app(alloc_fn, vec![h.clone(), dvar.clone()]);
    let ax_uses = vec![alloc_fn.to_owned()];
    for field in ctor_params {
        let expected_sort = ctx.sort_of_ty(&field.ty);
        if field_sorts.get(field.name.as_str()).copied() != Some(&expected_sort) {
            continue;
        }
        let f_expr = BoogieExpr::app(
            super::dt_destructor_name(dt, &field.name),
            vec![dvar.clone()],
        );
        if let Some(fac) = ctx.alloc_constraint(&f_expr, &field.ty, &h) {
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    vec![
                        ("h".to_owned(), BoogieSort::Heap),
                        ("d".to_owned(), BoogieSort::Datatype),
                    ],
                    vec![vec![alloc_d.clone(), f_expr]],
                    None,
                    BoogieExpr::implies(BoogieExpr::and(alloc_d.clone(), disc_term.clone()), fac),
                ),
                uses: ax_uses.clone(),
            });
        }
    }
}

fn emit_datatype_alloc_axioms(
    ctx: &mut LowerCtx<'_>,
    dt: &DatatypeHir,
    ctor_names: &[String],
    disc_names: &[String],
    all_fields: &[(String, BoogieSort)],
) {
    let alloc_fn = format!("$Alloc#{}", dt.boogie_name);
    let mut fn_uses = vec![dt.boogie_name.clone(), alloc_fn.clone()];
    fn_uses.dedup();
    ctx.decls.push(BoogieDecl::Function {
        name: alloc_fn.clone(),
        params: vec![
            ("h".to_owned(), BoogieSort::Heap),
            ("d".to_owned(), BoogieSort::Datatype),
        ],
        ret: BoogieSort::Bool,
        body: None,
        uses: fn_uses,
    });

    let ax_uses = vec![alloc_fn.clone()];
    let h = BoogieExpr::var("h");
    let field_sorts: HashMap<&str, &BoogieSort> =
        all_fields.iter().map(|(n, s)| (n.as_str(), s)).collect();

    for (c_idx, ctor) in dt.ctors.iter().enumerate() {
        let mut qvars = vec![("h".to_owned(), BoogieSort::Heap)];
        let mut arg_exprs = Vec::with_capacity(ctor.params.len());
        for (i, p) in ctor.params.iter().enumerate() {
            let vname = format!("$a{i}");
            qvars.push((vname.clone(), ctx.sort_of_ty(&p.ty)));
            arg_exprs.push(BoogieExpr::var(vname));
        }
        let ctor_term = if ctor.params.is_empty() {
            BoogieExpr::var(&ctor_names[c_idx])
        } else {
            BoogieExpr::app(&ctor_names[c_idx], arg_exprs.clone())
        };
        let app_alloc = BoogieExpr::app(&alloc_fn, vec![h.clone(), ctor_term]);
        let mut field_allocs = Vec::new();
        for (f_idx, field) in ctor.params.iter().enumerate() {
            if let Some(ac) = ctx.alloc_constraint(&arg_exprs[f_idx], &field.ty, &h) {
                field_allocs.push(ac);
            }
        }
        let body = field_allocs
            .into_iter()
            .reduce(BoogieExpr::and)
            .map_or_else(
                || app_alloc.clone(),
                |prem| BoogieExpr::bin(BBinOp::Equiv, app_alloc.clone(), prem),
            );
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(qvars, vec![vec![app_alloc]], None, body),
            uses: ax_uses.clone(),
        });

        emit_datatype_destructor_alloc_axioms(
            ctx,
            dt,
            &ctor.params,
            &disc_names[c_idx],
            &alloc_fn,
            &field_sorts,
        );
    }

    ctx.decls.push(heap_monotonic_axiom(
        &alloc_fn,
        "d",
        BoogieSort::Datatype,
        ax_uses,
    ));
}

fn ty_may_have_constraint(
    ty: &Ty,
    subsets: &HashMap<DefId, &SubsetTypeHir>,
    newtypes: &HashMap<DefId, &NewtypeHir>,
) -> bool {
    match ty {
        Ty::Nat
        | Ty::Datatype { .. }
        | Ty::Object { nullable: false }
        | Ty::Class {
            nullable: false, ..
        }
        | Ty::Trait {
            nullable: false, ..
        }
        | Ty::Array {
            nullable: false, ..
        } => true,
        Ty::Subset { id, base, .. } => {
            subsets.contains_key(id) || ty_may_have_constraint(base, subsets, newtypes)
        }
        Ty::Newtype { id, base, .. } => {
            newtypes.get(id).is_some_and(|n| n.constraint.is_some())
                || ty_may_have_constraint(base, subsets, newtypes)
        }
        Ty::Seq(inner)
        | Ty::Set(inner)
        | Ty::ISet(inner)
        | Ty::MultiSet(inner)
        | Ty::Ghost(inner) => ty_may_have_constraint(inner, subsets, newtypes),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_may_have_constraint(k, subsets, newtypes)
                || ty_may_have_constraint(v, subsets, newtypes)
        }
        Ty::Tuple(es) => es.len() >= 2,
        Ty::Arrow { ret, .. } => ty_may_have_constraint(ret, subsets, newtypes),
        _ => false,
    }
}

fn collect_concrete_dt_insts_in_ty(ty: &Ty, out: &mut Vec<(DefId, Vec<Ty>)>) {
    match ty {
        Ty::Datatype { id, args, .. } => {
            if !args.is_empty() && !args.iter().any(super::expr::ty_contains_type_param) {
                out.push((*id, args.clone()));
            }
            for a in args {
                collect_concrete_dt_insts_in_ty(a, out);
            }
        }
        Ty::Seq(inner)
        | Ty::Set(inner)
        | Ty::ISet(inner)
        | Ty::MultiSet(inner)
        | Ty::Ghost(inner)
        | Ty::Array { elem: inner, .. } => collect_concrete_dt_insts_in_ty(inner, out),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            collect_concrete_dt_insts_in_ty(k, out);
            collect_concrete_dt_insts_in_ty(v, out);
        }
        Ty::Tuple(es) => {
            for e in es {
                collect_concrete_dt_insts_in_ty(e, out);
            }
        }
        Ty::Arrow { params, ret, .. } => {
            for p in params {
                collect_concrete_dt_insts_in_ty(p, out);
            }
            collect_concrete_dt_insts_in_ty(ret, out);
        }
        Ty::Subset { base, args, .. } => {
            collect_concrete_dt_insts_in_ty(base, out);
            for a in args {
                collect_concrete_dt_insts_in_ty(a, out);
            }
        }
        Ty::Newtype { base, .. } => collect_concrete_dt_insts_in_ty(base, out),
        Ty::Opaque { args, .. } | Ty::Class { args, .. } | Ty::Trait { args, .. } => {
            for a in args {
                collect_concrete_dt_insts_in_ty(a, out);
            }
        }
        _ => {}
    }
}

fn seed_instantiated_datatypes(
    ctx: &mut LowerCtx<'_>,
    reachable: &ReachableDefs,
) -> Vec<(DefId, Vec<Ty>, String)> {
    const MAX_INSTANTIATED_DTS: usize = 128;
    let mut queue: VecDeque<(DefId, Vec<Ty>)> =
        reachable.instantiated_datatypes.iter().cloned().collect();
    let mut specs = Vec::new();
    while let Some((id, args)) = queue.pop_front() {
        if specs.len() >= MAX_INSTANTIATED_DTS {
            break;
        }
        let Some(dt) = ctx.datatypes_by_id.get(&id).copied() else {
            continue;
        };
        if dt.type_params.len() != args.len()
            || !args
                .iter()
                .any(|a| ty_may_have_constraint(a, &ctx.subsets_by_id, &ctx.newtypes_by_id))
        {
            continue;
        }
        let key = (id, super::canonical_ty_list_key(&args));
        if ctx.instantiated_dt_is.contains_key(&key) {
            continue;
        }
        let inst_is_name = format!("$Is_{}$I{}", dt.boogie_name, specs.len());
        ctx.instantiated_dt_is.insert(key, inst_is_name.clone());
        specs.push((id, args.clone(), inst_is_name));

        let mapping = type_param_mapping(&dt.type_params, &args);
        let mut nested = Vec::new();
        for ctor in &dt.ctors {
            for field in &ctor.params {
                let inst_ty = field.ty.substitute_params(&mapping);
                collect_concrete_dt_insts_in_ty(&inst_ty, &mut nested);
            }
        }
        for item in nested {
            queue.push_back(item);
        }
    }
    specs
}

fn emit_instantiated_datatype_predicates(
    ctx: &mut LowerCtx<'_>,
    specs: &[(DefId, Vec<Ty>, String)],
) {
    for (id, args, inst_is_name) in specs {
        let Some(dt) = ctx.datatypes_by_id.get(id).copied() else {
            continue;
        };
        let inst_uses = vec![inst_is_name.clone()];
        ctx.decls.push(BoogieDecl::Function {
            name: inst_is_name.clone(),
            params: vec![("d".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Bool,
            body: None,
            uses: inst_uses.clone(),
        });

        let d_var = BoogieExpr::var("d");
        let inst_d = BoogieExpr::app(inst_is_name, vec![d_var.clone()]);
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("d".to_owned(), BoogieSort::Datatype)],
                vec![vec![inst_d.clone()]],
                None,
                BoogieExpr::implies(
                    inst_d,
                    BoogieExpr::app(format!("$Is_{}", dt.boogie_name), vec![d_var]),
                ),
            ),
            uses: inst_uses.clone(),
        });

        let mapping = type_param_mapping(&dt.type_params, args);
        for ctor in &dt.ctors {
            emit_instantiated_ctor_axioms(ctx, dt, ctor, &mapping, inst_is_name, &inst_uses);
        }
    }
}

fn emit_instantiated_ctor_axioms(
    ctx: &mut LowerCtx<'_>,
    dt: &DatatypeHir,
    ctor: &bayleaf_resolve::DatatypeCtorHir,
    mapping: &[(u32, Ty)],
    inst_is_name: &str,
    inst_uses: &[String],
) {
    let d_var = BoogieExpr::var("d");
    let inst_d = BoogieExpr::app(inst_is_name, vec![d_var.clone()]);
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

    let mut prem = BoogieExpr::BoolLit(true);
    for (f_idx, field) in ctor.params.iter().enumerate() {
        let inst_ty = field.ty.substitute_params(mapping);
        let coerced = ctx.coerce_to_expected_sort(arg_exprs[f_idx].clone(), &field.ty, &inst_ty);
        if let Some(c) = ctx.type_constraint(&coerced, &inst_ty) {
            prem = BoogieExpr::and(prem, c);
        }
    }
    let inst_ctor = BoogieExpr::app(inst_is_name, vec![ctor_term.clone()]);
    if arg_vars.is_empty() {
        ctx.decls.push(BoogieDecl::Axiom {
            expr: inst_ctor,
            uses: inst_uses.to_vec(),
        });
    } else {
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                arg_vars,
                vec![vec![ctor_term]],
                None,
                BoogieExpr::implies(prem, inst_ctor),
            ),
            uses: inst_uses.to_vec(),
        });
    }

    for field in &ctor.params {
        let inst_ty = field.ty.substitute_params(mapping);
        let f_expr = BoogieExpr::app(
            super::dt_destructor_name(dt, &field.name),
            vec![d_var.clone()],
        );
        let coerced = ctx.coerce_to_expected_sort(f_expr.clone(), &field.ty, &inst_ty);
        if let Some(fc) = ctx.type_constraint(&coerced, &inst_ty) {
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    vec![("d".to_owned(), BoogieSort::Datatype)],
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

fn emit_tuples(ctx: &mut LowerCtx<'_>) {
    let arities: Vec<usize> = ctx.tuple_arities.iter().copied().collect();
    for arity in arities {
        let dt_name = format!("_System.Tuple{arity}");
        let ctor_name = format!("#_System._tuple#{arity}._#Make{arity}");
        let is_name = format!("$Is_Tuple{arity}");
        let mut uses = vec![dt_name.clone(), ctor_name.clone(), is_name.clone()];
        let eta_d = BoogieExpr::var("d");
        let eta_is = BoogieExpr::app(&is_name, vec![eta_d.clone()]);
        let eta_args: Vec<BoogieExpr> = (0..arity)
            .map(|i| BoogieExpr::app(format!("{dt_name}._{i}"), vec![eta_d.clone()]))
            .collect();
        let eta_ctor = BoogieExpr::app(&ctor_name, eta_args);
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("d".to_owned(), BoogieSort::Datatype)],
                vec![vec![eta_is.clone()]],
                None,
                BoogieExpr::implies(eta_is, BoogieExpr::eq(eta_d, eta_ctor)),
            ),
            uses: uses.clone(),
        });
        let proj_names: Vec<String> = (0..arity).map(|i| format!("{dt_name}._{i}")).collect();
        uses.extend(proj_names.iter().cloned());

        let params: Vec<(String, BoogieSort)> = (0..arity)
            .map(|i| (format!("a{i}"), BoogieSort::Box))
            .collect();
        ctx.decls.push(BoogieDecl::Function {
            name: ctor_name.clone(),
            params,
            ret: BoogieSort::Datatype,
            body: None,
            uses: uses.clone(),
        });
        ctx.decls.push(BoogieDecl::Function {
            name: is_name.clone(),
            params: vec![("d".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Bool,
            body: None,
            uses: uses.clone(),
        });
        for proj in &proj_names {
            ctx.decls.push(BoogieDecl::Function {
                name: proj.clone(),
                params: vec![("d".to_owned(), BoogieSort::Datatype)],
                ret: BoogieSort::Box,
                body: None,
                uses: uses.clone(),
            });
        }
        if arity == 0 {
            let unit_val = BoogieExpr::app(&ctor_name, Vec::new());
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::app(&is_name, vec![unit_val.clone()]),
                uses: uses.clone(),
            });
            let d = BoogieExpr::var("d");
            let is_d = BoogieExpr::app(&is_name, vec![d.clone()]);
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    vec![("d".to_owned(), BoogieSort::Datatype)],
                    vec![vec![is_d.clone()]],
                    None,
                    BoogieExpr::implies(is_d, BoogieExpr::eq(d, unit_val)),
                ),
                uses,
            });
            continue;
        }
        let vars: Vec<(String, BoogieSort)> = (0..arity)
            .map(|i| (format!("$t{i}"), BoogieSort::Box))
            .collect();
        let arg_exprs: Vec<BoogieExpr> = vars.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
        let ctor_app = BoogieExpr::app(&ctor_name, arg_exprs.clone());
        let mut conj = BoogieExpr::BoolLit(true);
        for (i, arg) in arg_exprs.iter().enumerate() {
            let proj = BoogieExpr::app(&proj_names[i], vec![ctor_app.clone()]);
            conj = BoogieExpr::and(conj, BoogieExpr::eq(proj, arg.clone()));
        }
        conj = BoogieExpr::and(conj, BoogieExpr::app(&is_name, vec![ctor_app.clone()]));
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(vars, vec![vec![ctor_app]], None, conj),
            uses,
        });
        if arity == 2 {
            emit_map_items_tuple_axioms(ctx, &ctor_name, &is_name);
        }
    }
}

fn emit_map_items_tuple_axioms(ctx: &mut LowerCtx<'_>, ctor_name: &str, is_name: &str) {
    let uses = vec![
        "Map#Items".to_owned(),
        ctor_name.to_owned(),
        is_name.to_owned(),
    ];
    let m = BoogieExpr::var("m");
    let k = BoogieExpr::var("k");
    let v = BoogieExpr::var("v");
    let pair = BoogieExpr::app(
        "Box_Dt",
        vec![BoogieExpr::app(ctor_name, vec![k.clone(), v.clone()])],
    );
    let lhs_item = BoogieExpr::Select(
        Box::new(BoogieExpr::app("Map#Items", vec![m.clone()])),
        Box::new(pair),
    );
    let rhs_kv = BoogieExpr::and(
        BoogieExpr::Select(
            Box::new(BoogieExpr::app("Map#Domain", vec![m.clone()])),
            Box::new(k.clone()),
        ),
        BoogieExpr::eq(
            BoogieExpr::Select(
                Box::new(BoogieExpr::app("Map#Elements", vec![m.clone()])),
                Box::new(k),
            ),
            v,
        ),
    );
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::Map),
                ("k".to_owned(), BoogieSort::Box),
                ("v".to_owned(), BoogieSort::Box),
            ],
            vec![vec![lhs_item.clone()]],
            None,
            BoogieExpr::bin(BBinOp::Equiv, lhs_item, rhs_kv),
        ),
        uses: uses.clone(),
    });

    let p = BoogieExpr::var("p");
    let unbox_p = BoogieExpr::app("Unbox_Dt", vec![p.clone()]);
    let proj0 = BoogieExpr::app("_System.Tuple2._0", vec![unbox_p.clone()]);
    let proj1 = BoogieExpr::app("_System.Tuple2._1", vec![unbox_p.clone()]);
    let lhs_p = BoogieExpr::Select(
        Box::new(BoogieExpr::app("Map#Items", vec![m.clone()])),
        Box::new(p),
    );
    let rhs_p = BoogieExpr::and(
        BoogieExpr::app(is_name, vec![unbox_p]),
        BoogieExpr::and(
            BoogieExpr::Select(
                Box::new(BoogieExpr::app("Map#Domain", vec![m.clone()])),
                Box::new(proj0.clone()),
            ),
            BoogieExpr::eq(
                BoogieExpr::Select(
                    Box::new(BoogieExpr::app("Map#Elements", vec![m])),
                    Box::new(proj0),
                ),
                proj1,
            ),
        ),
    );
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("m".to_owned(), BoogieSort::Map),
                ("p".to_owned(), BoogieSort::Box),
            ],
            vec![vec![lhs_p.clone()]],
            None,
            BoogieExpr::bin(BBinOp::Equiv, lhs_p, rhs_p),
        ),
        uses,
    });
}

fn emit_subsets(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let prog = ctx.prog;
    for sub in &prog.program.subsets {
        if !reachable.subsets.contains(&sub.id) {
            continue;
        }
        let pred_fn = format!("Subset#{}.pred", sub.boogie_name);
        let base_sort = ctx.sort_of_ty(&sub.base);
        let env = HashMap::from([(sub.binder.id, BoogieExpr::var(&sub.binder.name))]);
        let body = lower_expr(ctx, &sub.constraint, &env, None);
        ctx.decls.push(BoogieDecl::Function {
            name: pred_fn.clone(),
            params: vec![(sub.binder.name.clone(), base_sort)],
            ret: BoogieSort::Bool,
            body: Some(body),
            uses: vec![pred_fn.clone()],
        });
        emit_witness_wf_proc(
            ctx,
            &sub.name,
            &format!("Subset#{}", sub.boogie_name),
            Some(&pred_fn),
            &sub.base,
            &sub.witness,
            sub.file_id,
            sub.span,
        );
    }
}

fn emit_newtypes(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let prog = ctx.prog;
    for nt in &prog.program.newtypes {
        if !reachable.newtypes.contains(&nt.id) {
            continue;
        }
        let pred_fn = if let (Some(binder), Some(constraint)) = (&nt.binder, &nt.constraint) {
            let pred_name = format!("Newtype#{}.pred", nt.boogie_name);
            let base_sort = ctx.sort_of_ty(&nt.base);
            let mut env = HashMap::new();
            env.insert(binder.id, BoogieExpr::var(&binder.name));
            let body = lower_expr(ctx, constraint, &env, None);
            ctx.decls.push(BoogieDecl::Function {
                name: pred_name.clone(),
                params: vec![(binder.name.clone(), base_sort)],
                ret: BoogieSort::Bool,
                body: Some(body),
                uses: vec![pred_name.clone()],
            });
            Some(pred_name)
        } else {
            None
        };
        emit_witness_wf_proc(
            ctx,
            &nt.name,
            &format!("Newtype#{}", nt.boogie_name),
            pred_fn.as_deref(),
            &nt.base,
            &nt.witness,
            nt.file_id,
            nt.span,
        );
    }
}

enum DefaultWitness {
    SomeExpr(BoogieExpr),
    ExistsCheck,
    Skip,
}

fn default_witness_expr(ctx: &LowerCtx<'_>, ty: &Ty) -> DefaultWitness {
    match ty {
        Ty::Int | Ty::Nat | Ty::BitVec(0) => {
            DefaultWitness::SomeExpr(BoogieExpr::app("LitInt", vec![BoogieExpr::int(0)]))
        }
        Ty::BitVec(w) => DefaultWitness::SomeExpr(BoogieExpr::BvLit("0".to_owned(), *w)),
        Ty::Real => DefaultWitness::SomeExpr(BoogieExpr::RealLit("0.0".to_owned())),
        Ty::Bool => DefaultWitness::SomeExpr(BoogieExpr::BoolLit(false)),
        Ty::Char => DefaultWitness::SomeExpr(BoogieExpr::app(
            "LitChar",
            vec![BoogieExpr::app("char#FromInt", vec![BoogieExpr::int(0)])],
        )),
        Ty::Seq(_) => DefaultWitness::SomeExpr(BoogieExpr::app("Seq#Empty", Vec::new())),
        Ty::Set(_) | Ty::ISet(_) => {
            DefaultWitness::SomeExpr(BoogieExpr::app("Set#Empty", Vec::new()))
        }
        Ty::MultiSet(_) => DefaultWitness::SomeExpr(BoogieExpr::app("MultiSet#Empty", Vec::new())),
        Ty::Map(_, _) | Ty::IMap(_, _) => {
            DefaultWitness::SomeExpr(BoogieExpr::app("Map#Empty", Vec::new()))
        }
        Ty::Class { .. } | Ty::Array { .. } | Ty::Object { .. } => {
            DefaultWitness::SomeExpr(BoogieExpr::var("null"))
        }
        Ty::Trait { id, .. } => {
            if ctx.trait_is_ref_trait(*id) {
                DefaultWitness::SomeExpr(BoogieExpr::var("null"))
            } else {
                DefaultWitness::ExistsCheck
            }
        }
        Ty::Subset { id, base, .. } => {
            let next_ty = ctx
                .subsets_by_id
                .get(id)
                .map_or_else(|| base.as_ref(), |s| &s.base);
            default_witness_expr(ctx, next_ty)
        }
        Ty::Newtype { id, base, .. } => {
            let next_ty = ctx
                .newtypes_by_id
                .get(id)
                .map_or_else(|| base.as_ref(), |n| &n.base);
            default_witness_expr(ctx, next_ty)
        }
        Ty::Datatype { id, .. } => {
            if let Some(dt) = ctx.datatypes_by_id.get(id)
                && let Some(ctor) = dt.ctors.iter().find(|c| c.params.is_empty())
            {
                DefaultWitness::SomeExpr(BoogieExpr::var(format!(
                    "{}.{}",
                    dt.boogie_name, ctor.name
                )))
            } else {
                DefaultWitness::ExistsCheck
            }
        }
        Ty::Tuple(es) if es.is_empty() => {
            DefaultWitness::SomeExpr(BoogieExpr::app("#_System._tuple#0._#Make0", Vec::new()))
        }
        _ => DefaultWitness::Skip,
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_witness_wf_proc(
    ctx: &mut LowerCtx<'_>,
    display_name: &str,
    boogie_prefix: &str,
    pred_fn: Option<&str>,
    base: &Ty,
    witness: &bayleaf_resolve::TypedWitness,
    file_id: bayleaf_core::FileId,
    span: bayleaf_core::Span,
) {
    ctx.has_call = false;
    let is_included = ctx.prog.program.included_files.contains(&file_id.source());
    if is_included && !ctx.opts.verify_included_files {
        return;
    }
    let mut cmds = Vec::new();
    match witness {
        bayleaf_resolve::TypedWitness::Star => return,
        bayleaf_resolve::TypedWitness::Expr(w_expr)
        | bayleaf_resolve::TypedWitness::Ghost(w_expr) => {
            let env = HashMap::new();
            let mut wf_guards = Vec::new();
            wf_expr(ctx, w_expr, &env, None, &mut wf_guards);
            emit_wf_cmds(ctx, wf_guards, &mut cmds);
            let lw = lower_expr(ctx, w_expr, &env, None);
            let coerced = ctx.coerce_to_expected_sort(lw, &w_expr.ty, base);
            if let Some(tc) = ctx.type_constraint(&coerced, base) {
                let meta = ctx.alloc_assert(
                    w_expr.span,
                    None,
                    format!("trying witness: value of expression might not satisfy type '{base}'"),
                    AssertMeta::TYPE_CHECK,
                );
                cmds.push(BoogieCmd::Assert(meta, tc));
            }
            if let Some(pfn) = pred_fn {
                let meta = ctx.alloc_assert(
                    w_expr.span,
                    None,
                    format!("value might not satisfy constraint for '{display_name}'"),
                    "witness well-formedness",
                );
                cmds.push(BoogieCmd::Assert(meta, BoogieExpr::app(pfn, vec![coerced])));
            }
        }
        bayleaf_resolve::TypedWitness::Default => {
            if !push_default_witness_checks(ctx, display_name, pred_fn, base, span, &mut cmds) {
                return;
            }
        }
    }
    if cmds.is_empty() {
        return;
    }
    ctx.push_proc(BoogieProc {
        name: format!("CheckWellformed$${boogie_prefix}"),
        verbose_name: format!("{display_name} (well-formedness)"),
        member_name: display_name.to_owned(),
        kind: "well-formedness",
        file_id,
        is_included,
        resource_limit: None,
        time_limit: None,
        span,
        params: Vec::new(),
        locals: Vec::new(),
        body: cmds,
        has_call: ctx.has_call,
    });
}

fn push_default_witness_checks(
    ctx: &mut LowerCtx<'_>,
    display_name: &str,
    pred_fn: Option<&str>,
    base: &Ty,
    span: bayleaf_core::Span,
    cmds: &mut Vec<BoogieCmd>,
) -> bool {
    match default_witness_expr(ctx, base) {
        DefaultWitness::Skip => return false,
        DefaultWitness::SomeExpr(w) => {
            let base_tc = ctx.type_constraint(&w, base);
            if base_tc.is_none() && pred_fn.is_none() {
                return false;
            }
            if let Some(tc) = base_tc {
                let meta = ctx.alloc_assert(
                    span,
                    None,
                    format!("cannot find witness that shows type '{display_name}' is inhabited"),
                    "witness well-formedness",
                );
                cmds.push(BoogieCmd::Assert(meta, tc));
            }
            if let Some(pfn) = pred_fn {
                let meta = ctx.alloc_assert(
                    span,
                    None,
                    format!("cannot find witness that shows type '{display_name}' is inhabited"),
                    "witness well-formedness",
                );
                cmds.push(BoogieCmd::Assert(meta, BoogieExpr::app(pfn, vec![w])));
            }
        }
        DefaultWitness::ExistsCheck => {
            let d_name = "$w".to_owned();
            let d = BoogieExpr::var(&d_name);
            let base_tc = ctx.type_constraint(&d, base);
            let pred_check = pred_fn.map(|pfn| BoogieExpr::app(pfn, vec![d]));
            let body = match (base_tc, pred_check) {
                (None, None) => return false,
                (Some(a), None) | (None, Some(a)) => a,
                (Some(a), Some(b)) => BoogieExpr::and(a, b),
            };
            let sort = ctx.sort_of_ty(base);
            let meta = ctx.alloc_assert(
                span,
                None,
                format!("cannot find witness that shows type '{display_name}' is inhabited"),
                "witness well-formedness",
            );
            cmds.push(BoogieCmd::Assert(
                meta,
                BoogieExpr::Quant {
                    is_forall: false,
                    vars: vec![(d_name, sort)],
                    triggers: Vec::new(),
                    weight: None,
                    body: Box::new(body),
                },
            ));
        }
    }
    true
}

fn emit_const_type_constraint(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    lowered: &BoogieExpr,
    ty: &Ty,
    env: &HashMap<LocalId, BoogieExpr>,
    cmds: &mut Vec<BoogieCmd>,
) {
    if let (TypedExprKind::SeqDisplay(elems), Ty::Seq(inner)) = (&expr.kind, ty) {
        for elem in elems {
            let le = lower_expr(ctx, elem, env, None);
            emit_const_type_constraint(ctx, elem, &le, inner, env, cmds);
        }
        return;
    }
    if let Some(tc) = ctx.type_constraint(lowered, ty) {
        let meta = ctx.alloc_assert(
            expr.span,
            None,
            format!("constant initializer must satisfy type '{ty}'"),
            AssertMeta::TYPE_CHECK,
        );
        cmds.push(BoogieCmd::Assert(meta, tc));
    }
}

fn emit_const_wf_proc(
    ctx: &mut LowerCtx<'_>,
    c: &bayleaf_resolve::ConstHir,
    owner_ty: Option<&Ty>,
    params: &[(String, BoogieSort)],
    init: &TypedExpr,
    rhs: &BoogieExpr,
) {
    ctx.has_call = false;
    let env = HashMap::new();
    let const_uses_heap = expr_uses_heap(init, &ctx.heap_funcs, &ctx.heap_methods);
    ctx.heap_in_scope = const_uses_heap;
    let mut wf_params = Vec::new();
    let mut cmds = Vec::new();
    if const_uses_heap {
        wf_params.push(("$Heap".to_owned(), BoogieSort::Heap));
        cmds.push(BoogieCmd::Assume(BoogieExpr::app(
            "$IsGoodHeap",
            vec![BoogieExpr::var("$Heap")],
        )));
    }
    wf_params.extend_from_slice(params);
    if let Some(oty) = owner_ty {
        let this = BoogieExpr::var("this");
        for fact in [
            ctx.type_constraint(&this, oty),
            ctx.dtype_assumption(&this, oty),
        ] {
            cmds.extend(fact.map(BoogieCmd::Assume));
        }
    }
    let mut wf_guards = Vec::new();
    // A const has no `reads` clause, so its value cannot depend on the heap.
    let reads_frames = ctx.cur_reads_frames.replace(Vec::new());
    wf_expr(ctx, init, &env, None, &mut wf_guards);
    ctx.cur_reads_frames = reads_frames;
    emit_wf_cmds(ctx, wf_guards, &mut cmds);
    emit_const_type_constraint(ctx, init, rhs, &c.ty, &env, &mut cmds);
    if ctx.has_call || cmds.iter().any(super::stmt::cmd_has_assert) {
        ctx.push_proc(BoogieProc {
            name: format!("CheckWellformed$${}", c.boogie_name),
            verbose_name: format!("{} (well-formedness)", c.name),
            member_name: c.name.clone(),
            kind: "well-formedness",
            file_id: c.file_id,
            is_included: c.is_included,
            resource_limit: None,
            time_limit: None,
            span: c.span,
            params: wf_params,
            locals: Vec::new(),
            body: cmds,
            has_call: ctx.has_call,
        });
    }
}

/// The part of the type axiom of an instance const that says which values have the const.
fn const_receiver_guard(
    ctx: &LowerCtx<'_>,
    owner_ty: &Ty,
    c: &bayleaf_resolve::ConstHir,
) -> Option<BoogieExpr> {
    let value_ty = &c.ty;
    let this = BoogieExpr::var("this");
    let typed = ctx.type_constraint(&this, owner_ty);
    match owner_ty {
        Ty::Class { .. } => {
            // A constructor assigns the const. Its type can be empty before the assignment.
            let is_assigned = (c.init.is_none() && ctx.lacks_default(c.is_ghost, value_ty))
                .then(|| is_not_ctor_this(ctx, &this, owner_ty));
            let is_typed = conjoin_opt(typed, ctx.dtype_assumption(&this, owner_ty));
            conjoin_opt(is_typed, is_assigned)
        }
        // No predicate says that an object has a trait type. The guard is then too weak for a
        // value type that can be empty; `wf_const_ref` gives the fact at each use.
        Ty::Trait { .. } if !ctx.is_auto_init_ty(value_ty) => Some(BoogieExpr::BoolLit(false)),
        _ => typed,
    }
}

/// The Boogie parameters of a const. Makes them the current type arguments and `this`.
fn bind_const_params(
    ctx: &mut LowerCtx<'_>,
    c: &bayleaf_resolve::ConstHir,
    owner_ty: Option<&Ty>,
) -> Vec<(String, BoogieSort)> {
    let mut params = Vec::new();
    for (i, tp) in ctx
        .owner_tag_params(c.enclosing_type, c.is_static)
        .iter()
        .enumerate()
    {
        let tname = format!("$ty_{i}");
        ctx.active_type_param_tags
            .insert(tp.id, BoogieExpr::var(&tname));
        params.push((tname, BoogieSort::Int));
    }
    if let Some(oty) = owner_ty {
        let this_sort = ctx.sort_of_ty(oty);
        params.push(("this".to_owned(), this_sort.clone()));
        ctx.cur_this = Some(BoogieExpr::var("this"));
        ctx.cur_this_sort = Some(this_sort);
    }
    params
}

/// Declares the symbol of a const and gives its application to `params`.
fn declare_const_symbol(
    ctx: &mut LowerCtx<'_>,
    name: &str,
    params: &[(String, BoogieSort)],
    sort: BoogieSort,
) -> BoogieExpr {
    let uses = vec![name.to_owned()];
    if params.is_empty() {
        ctx.decls.push(BoogieDecl::Const {
            name: name.to_owned(),
            sort,
            unique: false,
            uses,
        });
        return BoogieExpr::var(name);
    }
    ctx.decls.push(BoogieDecl::Function {
        name: name.to_owned(),
        params: params.to_vec(),
        ret: sort,
        body: None,
        uses,
    });
    BoogieExpr::app(
        name,
        params.iter().map(|(n, _)| BoogieExpr::var(n)).collect(),
    )
}

/// The object `this` of type `owner_ty` is not the one that a constructor makes.
fn is_not_ctor_this(ctx: &LowerCtx<'_>, this: &BoogieExpr, owner_ty: &Ty) -> BoogieExpr {
    let mut ctor_this = BoogieExpr::var(super::CTOR_THIS);
    if ctx.sort_of_ty(owner_ty) == BoogieSort::Box {
        ctor_this = BoogieExpr::app("Box_Ref", vec![ctor_this]);
    }
    BoogieExpr::neq(this.clone(), ctor_this)
}

/// In each good heap, the value of a const of an allocated `this` is allocated.
fn const_allocation_axiom(
    ctx: &mut LowerCtx<'_>,
    owner_ty: &Ty,
    params: &[(String, BoogieSort)],
    value: &BoogieExpr,
    value_ty: &Ty,
) -> BoogieExpr {
    let this = BoogieExpr::var("this");
    let h = BoogieExpr::var("$h");
    let good_heap = BoogieExpr::app("$IsGoodHeap", vec![h.clone()]);
    let mut guards = vec![good_heap.clone()];
    if matches!(owner_ty, Ty::Class { .. } | Ty::Trait { .. }) {
        if ctx.sort_of_ty(owner_ty) != BoogieSort::Box {
            guards.push(BoogieExpr::neq(this.clone(), BoogieExpr::var("null")));
        }
        guards.push(is_not_ctor_this(ctx, &this, owner_ty));
    }
    guards.push(super::expr::lower_allocated_val(ctx, this, owner_ty, &h));
    let allocated = super::expr::lower_allocated_val(ctx, value.clone(), value_ty, &h);
    let mut vars = params.to_vec();
    vars.push(("$h".to_owned(), BoogieSort::Heap));
    BoogieExpr::forall(
        vars,
        vec![vec![value.clone(), good_heap]],
        None,
        BoogieExpr::implies(conjunction(guards), allocated),
    )
}

fn conjoin_opt(a: Option<BoogieExpr>, b: Option<BoogieExpr>) -> Option<BoogieExpr> {
    a.into_iter().chain(b).reduce(BoogieExpr::and)
}

fn emit_consts(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let prog = ctx.prog;
    for c in &prog.program.consts {
        if reachable.consts.contains(&c.id) {
            emit_const(ctx, c);
        }
    }
}

/// Emits `c` as a function of the type arguments of its declaring type and of `this`, or as a
/// Boogie constant if it has neither.
fn emit_const(ctx: &mut LowerCtx<'_>, c: &bayleaf_resolve::ConstHir) {
    let owner_ty = super::const_has_receiver(c)
        .then(|| c.enclosing_type.and_then(|eid| ctx.owner_self_ty(eid)))
        .flatten();
    let prev_this = ctx.cur_this.take();
    let prev_this_sort = ctx.cur_this_sort.take();
    let prev_heap_in_scope = std::mem::replace(&mut ctx.heap_in_scope, false);
    let prev_tags = std::mem::take(&mut ctx.active_type_param_tags);

    let params = bind_const_params(ctx, c, owner_ty.as_ref());
    let c_name = super::const_boogie_name(c);
    let sort = ctx.sort_of_ty(&c.ty);
    let uses = vec![c_name.clone()];
    let c_app = declare_const_symbol(ctx, &c_name, &params, sort);
    let quantified = |body: BoogieExpr| {
        if params.is_empty() {
            body
        } else {
            BoogieExpr::forall(params.clone(), vec![vec![c_app.clone()]], None, body)
        }
    };

    let guard = owner_ty
        .as_ref()
        .and_then(|oty| const_receiver_guard(ctx, oty, c));
    if guard != Some(BoogieExpr::BoolLit(false)) {
        for fact in [
            ctx.type_constraint(&c_app, &c.ty),
            LowerCtx::quant_binder_type_guard(&c_app, &c.ty),
            owner_ty
                .as_ref()
                .and_then(|_| ctx.dtype_assumption(&c_app, &c.ty)),
        ]
        .into_iter()
        .flatten()
        {
            let body = match &guard {
                Some(g) => BoogieExpr::implies(g.clone(), fact),
                None => fact,
            };
            ctx.decls.push(BoogieDecl::Axiom {
                expr: quantified(body),
                uses: uses.clone(),
            });
        }
    }
    if let Some(oty) = &owner_ty
        && !ctx.is_no_references_ty(&c.ty)
    {
        let expr = const_allocation_axiom(ctx, oty, &params, &c_app, &c.ty);
        ctx.decls.push(BoogieDecl::Axiom {
            expr,
            uses: uses.clone(),
        });
    }
    if let Some(init) = &c.init {
        let raw_rhs = lower_expr(ctx, init, &HashMap::new(), None);
        let rhs = ctx.coerce_to_expected_sort(raw_rhs, &init.ty, &c.ty);
        // `reveal` gives the definition of an opaque const with parameters for one application.
        let revealed_per_use = c.is_opaque && !params.is_empty();
        let guarded = ctx.const_is_reveal_guarded(c) && !revealed_per_use;
        let reveal_name = format!("reveal_{c_name}");
        if guarded {
            ctx.decls.push(BoogieDecl::Const {
                name: reveal_name.clone(),
                sort: BoogieSort::Bool,
                unique: false,
                uses: Vec::new(),
            });
        }
        if !revealed_per_use && !super::expr::boogie_expr_mentions_var(&rhs, "$Heap") {
            let eq = BoogieExpr::eq(c_app.clone(), rhs.clone());
            let axiom = if guarded {
                BoogieExpr::implies(BoogieExpr::var(reveal_name), eq)
            } else {
                eq
            };
            ctx.decls.push(BoogieDecl::Axiom {
                expr: quantified(axiom),
                uses,
            });
        }
        if !c.is_included || ctx.opts.verify_included_files {
            emit_const_wf_proc(ctx, c, owner_ty.as_ref(), &params, init, &rhs);
        }
    }
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
    ctx.heap_in_scope = prev_heap_in_scope;
    ctx.active_type_param_tags = prev_tags;
}

fn emit_trait_dispatch_bridge(ctx: &mut LowerCtx<'_>, f: &FunctionHir) {
    let Some(owner_id) = f.enclosing_datatype else {
        return;
    };
    if !ctx.classes_by_id.contains_key(&owner_id) {
        return;
    }
    let Some(this_f) = &f.this_param else {
        return;
    };
    let Some(tf) = crate::lower::stmt::find_overridden_trait_function(ctx, f) else {
        return;
    };
    let Some(tf_this) = &tf.this_param else {
        return;
    };
    let tf_uses_heap = ctx.heap_funcs.contains(&tf.id);
    let f_uses_heap = ctx.heap_funcs.contains(&f.id);
    if tf.params.len() != f.params.len()
        || tf.type_params.len() != f.type_params.len()
        || tf.is_recursive != f.is_recursive
        || is_twostate_fn(tf) != is_twostate_fn(f)
    {
        return;
    }

    let mut qvars = Vec::new();
    let mut tf_call_args = Vec::new();
    let mut f_call_args = Vec::new();
    if f.is_recursive {
        qvars.push(("$ly".to_owned(), BoogieSort::LayerType));
        tf_call_args.push(BoogieExpr::var("$ly"));
        f_call_args.push(BoogieExpr::var("$ly"));
    }
    if is_twostate_fn(f) {
        qvars.push(("$Heap_old".to_owned(), BoogieSort::Heap));
        tf_call_args.push(BoogieExpr::var("$Heap_old"));
        f_call_args.push(BoogieExpr::var("$Heap_old"));
    }
    if tf_uses_heap || f_uses_heap {
        qvars.push(("$Heap".to_owned(), BoogieSort::Heap));
        if tf_uses_heap {
            tf_call_args.push(BoogieExpr::var("$Heap"));
        }
        if f_uses_heap {
            f_call_args.push(BoogieExpr::var("$Heap"));
        }
    }
    for i in 0..f.type_params.len() {
        let ty_var = format!("$ty_{i}");
        qvars.push((ty_var.clone(), BoogieSort::Int));
        tf_call_args.push(BoogieExpr::var(&ty_var));
        f_call_args.push(BoogieExpr::var(ty_var));
    }
    let this_v = format!("v_{}", this_f.id.0);
    qvars.push((this_v.clone(), ctx.sort_of_ty(&this_f.ty)));
    tf_call_args.push(ctx.coerce_to_expected_sort(
        BoogieExpr::var(&this_v),
        &this_f.ty,
        &tf_this.ty,
    ));
    f_call_args.push(BoogieExpr::var(&this_v));
    for (tp, fp) in tf.params.iter().zip(f.params.iter()) {
        let pv = format!("v_{}", fp.id.0);
        qvars.push((pv.clone(), ctx.sort_of_ty(&fp.ty)));
        tf_call_args.push(ctx.coerce_to_expected_sort(BoogieExpr::var(&pv), &fp.ty, &tp.ty));
        f_call_args.push(BoogieExpr::var(pv));
    }

    let tf_app = BoogieExpr::app(&tf.boogie_name, tf_call_args);
    let f_app = BoogieExpr::app(&f.boogie_name, f_call_args);
    let f_coerced = ctx.coerce_to_expected_sort(f_app, &f.return_ty, &tf.return_ty);
    let dtype_guard = BoogieExpr::eq(
        BoogieExpr::app("dtype", vec![BoogieExpr::var(this_v)]),
        BoogieExpr::int(i64::from(owner_id.0)),
    );
    let uses = vec![tf.boogie_name.clone()];
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars,
            vec![vec![tf_app.clone()]],
            None,
            BoogieExpr::implies(dtype_guard, BoogieExpr::eq(tf_app, f_coerced)),
        ),
        uses,
    });
}

fn emit_older_consequence_axiom(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    uses_heap: bool,
    type_tag_vars: &[(String, BoogieExpr)],
) {
    if f.body.is_none()
        || !matches!(f.return_ty.unwrap_subset_base(), Ty::Bool)
        || !f.params.iter().any(|p| p.is_older)
        || is_twostate_fn(f)
        || matches!(
            f.kind,
            bayleaf_syntax::FunctionKind::GreatestPredicate
                | bayleaf_syntax::FunctionKind::LeastPredicate
        )
    {
        return;
    }

    let oh = BoogieExpr::var("$oh");
    let mut older_allocs = Vec::new();
    for p in &f.params {
        if p.is_older && !ctx.is_no_references_ty(&p.ty) {
            let pv = BoogieExpr::var(format!("v_{}", p.id.0));
            older_allocs.push(crate::lower::expr::lower_allocated_val(ctx, pv, &p.ty, &oh));
        }
    }
    let Some(older_conj) = older_allocs.into_iter().reduce(BoogieExpr::and) else {
        return;
    };

    let mut qvars = Vec::new();
    let mut f_call_args = Vec::new();
    if f.is_recursive {
        qvars.push(("$ly".to_owned(), BoogieSort::LayerType));
        f_call_args.push(BoogieExpr::var("$ly"));
    }
    if uses_heap {
        qvars.push(("$Heap".to_owned(), BoogieSort::Heap));
        f_call_args.push(BoogieExpr::var("$Heap"));
    }
    qvars.push(("$oh".to_owned(), BoogieSort::Heap));
    for (tname, tv) in type_tag_vars {
        qvars.push((tname.clone(), BoogieSort::Int));
        f_call_args.push(tv.clone());
    }

    let mut guards = vec![BoogieExpr::app("$IsGoodHeap", vec![oh.clone()])];
    if uses_heap {
        guards.push(BoogieExpr::app(
            "$HeapSucc",
            vec![oh.clone(), BoogieExpr::var("$Heap")],
        ));
    }

    if !f.is_static
        && let Some(tp) = &f.this_param
    {
        let pname = format!("v_{}", tp.id.0);
        let pv = BoogieExpr::var(&pname);
        qvars.push((pname, ctx.sort_of_ty(&tp.ty)));
        f_call_args.push(pv.clone());
        if !ctx.is_no_references_ty(&tp.ty) {
            guards.push(crate::lower::expr::lower_allocated_val(
                ctx, pv, &tp.ty, &oh,
            ));
        }
    }
    for p in &f.params {
        let pname = format!("v_{}", p.id.0);
        let pv = BoogieExpr::var(&pname);
        qvars.push((pname, ctx.sort_of_ty(&p.ty)));
        f_call_args.push(pv.clone());
        if !p.is_older && !ctx.is_no_references_ty(&p.ty) {
            guards.push(crate::lower::expr::lower_allocated_val(ctx, pv, &p.ty, &oh));
        }
    }

    let f_call = BoogieExpr::app(&f.boogie_name, f_call_args);
    guards.push(f_call.clone());
    let guard_conj = conjunction(guards);
    let triggers = if uses_heap {
        vec![vec![
            f_call,
            BoogieExpr::app("$HeapSucc", vec![oh, BoogieExpr::var("$Heap")]),
        ]]
    } else {
        vec![vec![f_call, BoogieExpr::app("$IsGoodHeap", vec![oh])]]
    };

    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars,
            triggers,
            None,
            BoogieExpr::implies(guard_conj, older_conj),
        ),
        uses: vec![f.boogie_name.clone()],
    });
}

fn emit_specialized_generic_dt_consequences(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    uses_heap: bool,
    is_twostate: bool,
    base_uses: &[String],
) {
    if f.type_params.is_empty() {
        return;
    }
    let Ty::Datatype {
        id: ret_dt_id,
        args: ret_targs,
        ..
    } = f.return_ty.unwrap_subset_base()
    else {
        return;
    };
    if ret_targs.is_empty() {
        return;
    }
    let matching: Vec<(Vec<Ty>, String)> = ctx
        .instantiated_dt_specs
        .iter()
        .filter(|(dt_id, args, _)| *dt_id == *ret_dt_id && args.len() == ret_targs.len())
        .map(|(_, args, name)| (args.clone(), name.clone()))
        .collect();
    for (concrete_args, inst_is_name) in matching {
        emit_specialized_generic_dt_instance(
            ctx,
            f,
            ret_targs,
            &concrete_args,
            inst_is_name,
            uses_heap,
            is_twostate,
            base_uses,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_specialized_generic_dt_instance(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    ret_targs: &[Ty],
    concrete_args: &[Ty],
    inst_is_name: String,
    uses_heap: bool,
    is_twostate: bool,
    base_uses: &[String],
) {
    let mut tmap: HashMap<u32, Ty> = HashMap::new();
    for (pat, conc) in ret_targs.iter().zip(concrete_args) {
        if !unify_type_params(pat, conc, &mut tmap) {
            return;
        }
    }
    if !f
        .type_params
        .iter()
        .all(|tp| tmap.get(&tp.id).is_some_and(|t| !ty_contains_type_param(t)))
    {
        return;
    }
    let mapping: Vec<(u32, Ty)> = f
        .type_params
        .iter()
        .map(|tp| (tp.id, tmap[&tp.id].clone()))
        .collect();
    let mut qvars = Vec::new();
    let mut concrete_tags: Vec<BoogieExpr> = Vec::new();
    for (i, tp) in ctx.fn_tag_params(f).iter().enumerate() {
        if let Some(t) = tmap.get(&tp.id) {
            concrete_tags.push(ctx.type_tag_expr(t));
        } else {
            // A type parameter of the declaring type that the return type does not mention.
            let tname = format!("$ty_{i}");
            concrete_tags.push(BoogieExpr::var(&tname));
            qvars.push((tname, BoogieSort::Int));
        }
    }

    let mut f_args = Vec::new();
    let mut cc_args = Vec::new();
    if f.is_recursive {
        qvars.push(("$ly".to_owned(), BoogieSort::LayerType));
        f_args.push(BoogieExpr::var("$ly"));
    }
    if is_twostate {
        qvars.push(("$Heap_old".to_owned(), BoogieSort::Heap));
        f_args.push(BoogieExpr::var("$Heap_old"));
        cc_args.push(BoogieExpr::var("$Heap_old"));
    }
    if uses_heap {
        qvars.push(("$Heap".to_owned(), BoogieSort::Heap));
        f_args.push(BoogieExpr::var("$Heap"));
        cc_args.push(BoogieExpr::var("$Heap"));
    }
    for tag in concrete_tags {
        f_args.push(tag.clone());
        cc_args.push(tag);
    }

    let prev_tags = std::mem::take(&mut ctx.active_type_param_tags);
    let mut prem = BoogieExpr::BoolLit(true);
    let mut push_param = |p: &bayleaf_resolve::hir::VarDeclHir| {
        let pname = format!("v_{}", p.id.0);
        let pv = BoogieExpr::var(&pname);
        qvars.push((pname, ctx.sort_of_ty(&p.ty)));
        f_args.push(pv.clone());
        cc_args.push(pv.clone());
        let inst_ty = p.ty.substitute_params(&mapping);
        let pv_inst = ctx.coerce_to_expected_sort(pv, &p.ty, &inst_ty);
        if let Some(tc) = ctx.type_constraint(&pv_inst, &inst_ty) {
            prem = BoogieExpr::and(prem.clone(), tc);
        }
    };
    if let Some(tp) = &f.this_param {
        push_param(tp);
    }
    for p in &f.params {
        push_param(p);
    }
    ctx.active_type_param_tags = prev_tags;

    let f_spec_call = BoogieExpr::app(&f.boogie_name, f_args);
    let cc_spec = BoogieExpr::app(format!("{}#canCall", f.boogie_name), cc_args);
    let full_prem = BoogieExpr::and(cc_spec, prem);
    let conclusion = BoogieExpr::app(&inst_is_name, vec![f_spec_call.clone()]);
    let mut uses = base_uses.to_vec();
    uses.push(inst_is_name);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars,
            vec![vec![f_spec_call]],
            None,
            BoogieExpr::implies(full_prem, conclusion),
        ),
        uses,
    });
}

fn unify_type_params(pat: &Ty, concrete: &Ty, map: &mut HashMap<u32, Ty>) -> bool {
    match (pat, concrete) {
        (Ty::TypeParam { id, .. }, _) => {
            let conc_key = super::canonical_ty_key(concrete);
            let prev = map.entry(*id).or_insert_with(|| concrete.clone());
            super::canonical_ty_key(prev) == conc_key
        }
        (
            Ty::Datatype {
                id: id1, args: a1, ..
            },
            Ty::Datatype {
                id: id2, args: a2, ..
            },
        )
        | (
            Ty::Opaque {
                id: id1, args: a1, ..
            },
            Ty::Opaque {
                id: id2, args: a2, ..
            },
        )
        | (
            Ty::Class {
                id: id1, args: a1, ..
            },
            Ty::Class {
                id: id2, args: a2, ..
            },
        )
        | (
            Ty::Trait {
                id: id1, args: a1, ..
            },
            Ty::Trait {
                id: id2, args: a2, ..
            },
        ) => {
            id1 == id2
                && a1.len() == a2.len()
                && a1.iter().zip(a2).all(|(x, y)| unify_type_params(x, y, map))
        }
        (Ty::Seq(x), Ty::Seq(y))
        | (Ty::Set(x), Ty::Set(y))
        | (Ty::ISet(x), Ty::ISet(y))
        | (Ty::MultiSet(x), Ty::MultiSet(y))
        | (Ty::Ghost(x), Ty::Ghost(y)) => unify_type_params(x, y, map),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
            unify_type_params(k1, k2, map) && unify_type_params(v1, v2, map)
        }
        (Ty::Tuple(a1), Ty::Tuple(a2)) => {
            a1.len() == a2.len() && a1.iter().zip(a2).all(|(x, y)| unify_type_params(x, y, map))
        }
        (
            Ty::Array {
                dims: d1, elem: e1, ..
            },
            Ty::Array {
                dims: d2, elem: e2, ..
            },
        ) => d1 == d2 && unify_type_params(e1, e2, map),
        (
            Ty::Arrow {
                params: p1,
                ret: r1,
                ..
            },
            Ty::Arrow {
                params: p2,
                ret: r2,
                ..
            },
        ) => {
            p1.len() == p2.len()
                && p1.iter().zip(p2).all(|(x, y)| unify_type_params(x, y, map))
                && unify_type_params(r1, r2, map)
        }
        _ => super::canonical_ty_key(pat) == super::canonical_ty_key(concrete),
    }
}

fn ty_contains_type_param(ty: &Ty) -> bool {
    match ty {
        Ty::TypeParam { .. } => true,
        Ty::Seq(inner)
        | Ty::Set(inner)
        | Ty::ISet(inner)
        | Ty::MultiSet(inner)
        | Ty::Ghost(inner)
        | Ty::Array { elem: inner, .. }
        | Ty::Newtype { base: inner, .. } => ty_contains_type_param(inner),
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_contains_type_param(k) || ty_contains_type_param(v),
        Ty::Tuple(xs)
        | Ty::Datatype { args: xs, .. }
        | Ty::Opaque { args: xs, .. }
        | Ty::Class { args: xs, .. }
        | Ty::Trait { args: xs, .. } => xs.iter().any(ty_contains_type_param),
        Ty::Subset { base, args, .. } => {
            ty_contains_type_param(base) || args.iter().any(ty_contains_type_param)
        }
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(ty_contains_type_param) || ty_contains_type_param(ret)
        }
        _ => false,
    }
}

#[allow(clippy::too_many_lines)]
fn emit_function_frame_axiom(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    uses_heap: bool,
    type_tag_vars: &[(String, BoogieExpr)],
) {
    if !uses_heap || is_twostate_fn(f) || (f.reads.is_empty() && !f.reads_star) {
        return;
    }

    let h0 = BoogieExpr::var("$h0");
    let h1 = BoogieExpr::var("$h1");
    let ly_var = BoogieExpr::var("$ly");
    let mut qvars = Vec::new();
    let mut f0_args = Vec::new();
    let mut f1_args = Vec::new();
    let mut cc0_args = Vec::new();
    let mut cc1_args = Vec::new();
    if f.is_recursive {
        qvars.push(("$ly".to_owned(), BoogieSort::LayerType));
        f0_args.push(ly_var.clone());
        f1_args.push(ly_var.clone());
    }
    qvars.push(("$h0".to_owned(), BoogieSort::Heap));
    qvars.push(("$h1".to_owned(), BoogieSort::Heap));
    f0_args.push(h0.clone());
    f1_args.push(h1.clone());
    cc0_args.push(h0.clone());
    cc1_args.push(h1.clone());

    for (tname, tv) in type_tag_vars {
        qvars.push((tname.clone(), BoogieSort::Int));
        f0_args.push(tv.clone());
        f1_args.push(tv.clone());
        cc0_args.push(tv.clone());
        cc1_args.push(tv.clone());
    }

    let mut env = HashMap::new();
    let mut guards = vec![
        BoogieExpr::app("$IsGoodHeap", vec![h0.clone()]),
        BoogieExpr::app("$IsGoodHeap", vec![h1.clone()]),
        BoogieExpr::app("$IsHeapAnchor", vec![h0.clone()]),
        BoogieExpr::app("$HeapSucc", vec![h0.clone(), h1.clone()]),
    ];

    if let Some(tp) = &f.this_param {
        let pname = format!("v_{}", tp.id.0);
        let pv = BoogieExpr::var(&pname);
        qvars.push((pname, ctx.sort_of_ty(&tp.ty)));
        env.insert(tp.id, pv.clone());
        f0_args.push(pv.clone());
        f1_args.push(pv.clone());
        cc0_args.push(pv.clone());
        cc1_args.push(pv.clone());
        if ctx.is_ref_ty(&tp.ty) {
            guards.push(BoogieExpr::neq(pv.clone(), BoogieExpr::var("null")));
        }
        if let Some(tc) = ctx.type_constraint(&pv, &tp.ty) {
            guards.push(tc);
        }
        if let Some(ac) = ctx.alloc_constraint(&pv, &tp.ty, &h0) {
            guards.push(ac);
        }
    }
    for p in &f.params {
        let pname = format!("v_{}", p.id.0);
        let pv = BoogieExpr::var(&pname);
        qvars.push((pname, ctx.sort_of_ty(&p.ty)));
        env.insert(p.id, pv.clone());
        f0_args.push(pv.clone());
        f1_args.push(pv.clone());
        cc0_args.push(pv.clone());
        cc1_args.push(pv.clone());
        if let Some(tc) = ctx.type_constraint(&pv, &p.ty) {
            guards.push(tc);
        }
        if let Some(ac) = ctx.alloc_constraint(&pv, &p.ty, &h0) {
            guards.push(ac);
        }
    }

    let o = BoogieExpr::var("$o");
    let mut o_guard = BoogieExpr::and(
        BoogieExpr::neq(o.clone(), BoogieExpr::var("null")),
        read_alloc(h0.clone(), o.clone()),
    );
    if !f.reads_star {
        let prev_this = ctx.cur_this.clone();
        if let Some(tp) = &f.this_param {
            ctx.cur_this = Some(BoogieExpr::var(format!("v_{}", tp.id.0)));
        }
        let ly_ref = f.is_recursive.then_some(&ly_var);
        let in_reads_h0 =
            super::stmt::obj_in_frame_expr(ctx, &o, &f.reads, &env, h0.clone(), ly_ref);
        ctx.cur_this = prev_this;
        o_guard = BoogieExpr::and(o_guard, in_reads_h0);
    }
    let h0_o = BoogieExpr::Select(Box::new(h0.clone()), Box::new(o.clone()));
    let h1_o = BoogieExpr::Select(Box::new(h1.clone()), Box::new(o));
    let frame_cond = BoogieExpr::forall(
        vec![("$o".to_owned(), BoogieSort::Ref)],
        vec![vec![h0_o.clone()], vec![h1_o.clone()]],
        None,
        BoogieExpr::implies(o_guard, BoogieExpr::eq(h0_o, h1_o)),
    );
    guards.push(frame_cond);

    let f_h0 = BoogieExpr::app(&f.boogie_name, f0_args);
    let f_h1 = BoogieExpr::app(&f.boogie_name, f1_args);
    let can_call_name = format!("{}#canCall", f.boogie_name);
    let cc_h0 = BoogieExpr::app(&can_call_name, cc0_args);
    let cc_h1 = BoogieExpr::app(&can_call_name, cc1_args);
    let guard_conj = conjunction(guards);

    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            qvars,
            vec![vec![
                BoogieExpr::app("$IsHeapAnchor", vec![h0.clone()]),
                BoogieExpr::app("$HeapSucc", vec![h0, h1]),
                f_h1.clone(),
            ]],
            None,
            BoogieExpr::implies(
                guard_conj,
                BoogieExpr::and(BoogieExpr::eq(f_h0, f_h1), BoogieExpr::eq(cc_h0, cc_h1)),
            ),
        ),
        uses: vec![f.boogie_name.clone()],
    });
}

/// Literal-wrapped `this` and parameters of `f`, wrapping only those accepted by `wraps`.
/// `None` when nothing was wrapped, or a wrappable `ref` argument could not be.
fn lit_param_env(
    ctx: &LowerCtx<'_>,
    f: &FunctionHir,
    wraps: impl Fn(LocalId) -> bool,
) -> Option<(Vec<BoogieExpr>, HashMap<LocalId, BoogieExpr>)> {
    let mut lit_args = Vec::new();
    let mut lit_env = HashMap::new();
    let mut any_wrapped = false;
    let mut any_unwrapped_ref = false;
    for p in f.this_param.iter().chain(&f.params) {
        let mut arg = BoogieExpr::var(format!("v_{}", p.id.0));
        if wraps(p.id) {
            if ctx.has_lit_wrap(&p.ty) {
                any_wrapped = true;
                arg = ctx.lit_wrap(arg, &p.ty);
            } else if matches!(ctx.sort_of_ty(&p.ty), BoogieSort::Ref) {
                any_unwrapped_ref = true;
            }
        }
        lit_env.insert(p.id, arg.clone());
        lit_args.push(arg);
    }
    (any_wrapped && !any_unwrapped_ref).then_some((lit_args, lit_env))
}

#[allow(clippy::too_many_lines)]
fn emit_functions(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let prog = ctx.prog;
    for f in &prog.program.functions {
        if !reachable.funcs.contains(&f.id) {
            continue;
        }
        let uses_heap = ctx.heap_funcs.contains(&f.id);
        let is_twostate = is_twostate_fn(f);
        let mut params: Vec<(String, BoogieSort)> = Vec::new();
        let mut value_params: Vec<(String, BoogieSort)> = Vec::new();
        let mut req_params: Vec<(String, BoogieSort)> = Vec::new();
        let mut env = HashMap::new();

        if f.is_recursive {
            params.push(("$ly".to_owned(), BoogieSort::LayerType));
        }
        if is_twostate {
            params.push(("$Heap_old".to_owned(), BoogieSort::Heap));
            req_params.push(("$Heap_old".to_owned(), BoogieSort::Heap));
        }
        if uses_heap {
            params.push(("$Heap".to_owned(), BoogieSort::Heap));
            req_params.push(("$Heap".to_owned(), BoogieSort::Heap));
        }
        let tag_params = ctx.fn_tag_params(f);
        let mut type_tag_vars: Vec<(String, BoogieExpr)> = Vec::with_capacity(tag_params.len());
        let prev_tp_tags = std::mem::take(&mut ctx.active_type_param_tags);
        for (i, tp) in tag_params.iter().enumerate() {
            let tname = format!("$ty_{i}");
            params.push((tname.clone(), BoogieSort::Int));
            req_params.push((tname.clone(), BoogieSort::Int));
            let tv = BoogieExpr::var(&tname);
            ctx.active_type_param_tags.insert(tp.id, tv.clone());
            type_tag_vars.push((tname, tv));
        }
        if let Some(tp) = &f.this_param {
            let pname = format!("v_{}", tp.id.0);
            let psort = ctx.sort_of_ty(&tp.ty);
            params.push((pname.clone(), psort.clone()));
            value_params.push((pname.clone(), psort.clone()));
            req_params.push((pname.clone(), psort));
            env.insert(tp.id, BoogieExpr::var(pname));
        }
        for p in &f.params {
            let pname = format!("v_{}", p.id.0);
            let psort = ctx.sort_of_ty(&p.ty);
            params.push((pname.clone(), psort.clone()));
            value_params.push((pname.clone(), psort.clone()));
            req_params.push((pname.clone(), psort));
            env.insert(p.id, BoogieExpr::var(pname));
        }

        let ret_sort = ctx.sort_of_ty(&f.return_ty);
        let uses = vec![f.boogie_name.clone()];
        ctx.decls.push(BoogieDecl::Function {
            name: f.boogie_name.clone(),
            params: params.clone(),
            ret: ret_sort,
            body: None,
            uses: uses.clone(),
        });

        let can_call = format!("{}#canCall", f.boogie_name);
        ctx.decls.push(BoogieDecl::Function {
            name: can_call.clone(),
            params: req_params.clone(),
            ret: BoogieSort::Bool,
            body: None,
            uses: uses.clone(),
        });

        let req_fn = format!("{}#requires", f.boogie_name);
        ctx.decls.push(BoogieDecl::Function {
            name: req_fn.clone(),
            params: req_params.clone(),
            ret: BoogieSort::Bool,
            body: None,
            uses: uses.clone(),
        });

        let reveal_name = format!("reveal_{}", f.boogie_name);
        if ctx.fn_is_reveal_guarded(f) {
            ctx.decls.push(BoogieDecl::Const {
                name: reveal_name.clone(),
                sort: BoogieSort::Bool,
                unique: false,
                uses: Vec::new(),
            });
        }

        let val_args: Vec<BoogieExpr> = value_params
            .iter()
            .map(|(n, _)| BoogieExpr::var(n))
            .collect();
        let req_args: Vec<BoogieExpr> =
            req_params.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
        let can_call_app = BoogieExpr::app(&can_call, req_args.clone());
        let req_app = BoogieExpr::app(&req_fn, req_args);

        ctx.cur_this = f
            .this_param
            .as_ref()
            .map(|tp| BoogieExpr::var(format!("v_{}", tp.id.0)));
        ctx.cur_this_sort = f.this_param.as_ref().map(|tp| ctx.sort_of_ty(&tp.ty));
        let prev_heap_in_scope = ctx.heap_in_scope;
        ctx.heap_in_scope = uses_heap;
        let mut req_conj = BoogieExpr::BoolLit(true);
        if let Some(tp) = &f.this_param
            && let Some(c) = ctx.type_constraint(&BoogieExpr::var(format!("v_{}", tp.id.0)), &tp.ty)
        {
            req_conj = BoogieExpr::and(req_conj, c);
        }
        for p in &f.params {
            if let Some(c) = ctx.type_constraint(&BoogieExpr::var(format!("v_{}", p.id.0)), &p.ty) {
                req_conj = BoogieExpr::and(req_conj, c);
            }
        }
        for req in &f.requires {
            req_conj = BoogieExpr::and(req_conj, lower_expr(ctx, &req.expr, &env, None));
        }

        // Quantified variables of the consequence and definition axioms.
        let def_qvars: Vec<(String, BoogieSort)> = f
            .is_recursive
            .then(|| ("$ly".to_owned(), BoogieSort::LayerType))
            .into_iter()
            .chain(req_params.iter().cloned())
            .collect();

        let ly_var = BoogieExpr::var("$ly");
        let ls_ly = BoogieExpr::app("$LS", vec![ly_var.clone()]);
        let f_call_with_ly = |ly: Option<BoogieExpr>, args: Vec<BoogieExpr>| {
            let mut full = Vec::new();
            if let Some(l) = ly {
                full.push(l);
            }
            if is_twostate {
                full.push(BoogieExpr::var("$Heap_old"));
            }
            if uses_heap {
                full.push(BoogieExpr::var("$Heap"));
            }
            for (_, tv) in &type_tag_vars {
                full.push(tv.clone());
            }
            full.extend(args);
            BoogieExpr::app(&f.boogie_name, full)
        };

        let can_call_req = req_conj.clone();
        // `#canCall` with the value parameters replaced by their literal forms.
        let can_call_prefix: Vec<BoogieExpr> = req_params[..req_params.len() - value_params.len()]
            .iter()
            .map(|(n, _)| BoogieExpr::var(n))
            .collect();
        let lit_can_call_app = |lit_args: Vec<BoogieExpr>| {
            BoogieExpr::app(
                &can_call,
                can_call_prefix.iter().cloned().chain(lit_args).collect(),
            )
        };
        // #requires axiom + #requires ==> #canCall
        if req_params.is_empty() {
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::eq(req_app.clone(), req_conj),
                uses: uses.clone(),
            });
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::implies(req_app, can_call_app.clone()),
                uses: uses.clone(),
            });
        } else {
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    req_params.clone(),
                    vec![vec![req_app.clone()]],
                    None,
                    BoogieExpr::eq(req_app.clone(), req_conj.clone()),
                ),
                uses: uses.clone(),
            });
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    req_params.clone(),
                    vec![vec![req_app.clone()]],
                    None,
                    BoogieExpr::implies(req_app, can_call_app.clone()),
                ),
                uses: uses.clone(),
            });
            // Also trigger `#canCall` directly on valid calls so functions with satisfied
            // preconditions reduce in callers/lemmas even without explicit `#requires` calls.
            let direct_call =
                f_call_with_ly(f.is_recursive.then(|| ly_var.clone()), val_args.clone());
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    def_qvars.clone(),
                    vec![vec![direct_call]],
                    None,
                    BoogieExpr::implies(req_conj, can_call_app.clone()),
                ),
                uses: uses.clone(),
            });
        }
        super::coinduction::emit_extreme_predicate_prefix(
            ctx,
            f,
            uses_heap,
            &type_tag_vars,
            &req_params,
            &val_args,
            &can_call_req,
            &can_call,
            &env,
        );

        // Layer / fuel synonym axioms for recursive functions
        if f.is_recursive {
            let f_step = f_call_with_ly(Some(ls_ly.clone()), val_args.clone());
            let f_layer = f_call_with_ly(Some(ly_var.clone()), val_args.clone());
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    def_qvars.clone(),
                    vec![vec![f_step.clone()]],
                    None,
                    BoogieExpr::eq(f_step, f_layer.clone()),
                ),
                uses: uses.clone(),
            });
            let f_bot = f_call_with_ly(
                Some(BoogieExpr::app("AsFuelBottom", vec![ly_var.clone()])),
                val_args.clone(),
            );
            let f_zero = f_call_with_ly(Some(BoogieExpr::var("$LZ")), val_args.clone());
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    def_qvars.clone(),
                    vec![vec![f_bot]],
                    None,
                    BoogieExpr::eq(f_layer, f_zero),
                ),
                uses: uses.clone(),
            });
        }

        // Consequence axiom (ensures + return type constraint)
        let f_conseq_call =
            f_call_with_ly(f.is_recursive.then(|| ly_var.clone()), val_args.clone());
        let mut ens_env = env.clone();
        if let Some(rv) = &f.return_var {
            ens_env.insert(rv.id, f_conseq_call.clone());
        }
        let mut conseq = ctx
            .type_constraint(&f_conseq_call, &f.return_ty)
            .unwrap_or(BoogieExpr::BoolLit(true));
        if let Some(ag) = LowerCtx::quant_binder_type_guard(&f_conseq_call, &f.return_ty) {
            conseq = if matches!(conseq, BoogieExpr::BoolLit(true)) {
                ag
            } else {
                BoogieExpr::and(conseq, ag)
            };
        }
        let rec_fuel = f.is_recursive.then(|| ly_var.clone());
        ctx.def_rec_scc = f.is_recursive.then_some((f.scc_id, f.id));
        for ens in &f.ensures {
            conseq = BoogieExpr::and(
                conseq,
                lower_expr(ctx, &ens.expr, &ens_env, rec_fuel.clone()),
            );
        }
        ctx.def_rec_scc = None;
        if !matches!(conseq, BoogieExpr::BoolLit(true)) {
            let axiom_body = BoogieExpr::implies(can_call_app.clone(), conseq);
            let expr = if def_qvars.is_empty() {
                axiom_body
            } else {
                BoogieExpr::forall(
                    def_qvars.clone(),
                    vec![vec![f_conseq_call]],
                    None,
                    axiom_body,
                )
            };
            ctx.decls.push(BoogieDecl::Axiom {
                expr,
                uses: uses.clone(),
            });
        }
        emit_specialized_generic_dt_consequences(ctx, f, uses_heap, is_twostate, &uses);

        // Definition axiom (for functions with a body)
        if let Some(body) = &f.body {
            let reveal_guard = if ctx.fn_is_reveal_guarded(f) {
                BoogieExpr::var(&reveal_name)
            } else {
                BoogieExpr::BoolLit(true)
            };
            let def_lhs = f_call_with_ly(f.is_recursive.then(|| ls_ly.clone()), val_args);
            ctx.def_rec_scc = f.is_recursive.then_some((f.scc_id, f.id));
            let body_fuel = f.is_recursive.then(|| ly_var.clone());
            let extra_can_calls =
                collect_body_can_call_conj(ctx, body, &env, body_fuel.as_ref(), f.id, f.scc_id);
            let raw_body_expr = lower_expr(ctx, body, &env, body_fuel);
            let body_expr = ctx.coerce_to_expected_sort(raw_body_expr, &body.ty, &f.return_ty);
            ctx.def_rec_scc = None;
            let eq = BoogieExpr::eq(def_lhs.clone(), body_expr);
            let rhs_conj = match extra_can_calls.into_iter().reduce(BoogieExpr::and) {
                Some(can_calls) => BoogieExpr::and(can_calls, eq),
                None => eq,
            };
            let def_body = BoogieExpr::implies(
                BoogieExpr::and(reveal_guard.clone(), can_call_app),
                rhs_conj,
            );

            let def_axiom = if def_qvars.is_empty() {
                def_body
            } else {
                BoogieExpr::forall(def_qvars.clone(), vec![vec![def_lhs]], None, def_body)
            };
            ctx.decls.push(BoogieDecl::Axiom {
                expr: def_axiom,
                uses: uses.clone(),
            });

            // Literal unrolling axiom for recursive functions (matches Dafny's `{ F($LS($ly), Lit(...)) }`)
            let has_let_such_that = crate::lower::expr::expr_any(body, &mut |e| {
                matches!(
                    e.kind,
                    TypedExprKind::Let {
                        is_such_that: true,
                        ..
                    }
                )
            });
            if f.is_recursive && !value_params.is_empty() && !has_let_such_that {
                let mut dec_ids = HashSet::new();
                if f.has_explicit_decreases {
                    for d in &f.decreases {
                        if let TypedDecreases::Expr(de) = d {
                            collect_expr_local_ids(de, &mut dec_ids);
                        }
                    }
                }
                let wrap_subset = f.has_explicit_decreases
                    && (f
                        .this_param
                        .as_ref()
                        .is_some_and(|tp| dec_ids.contains(&tp.id))
                        || f.params.iter().any(|p| dec_ids.contains(&p.id)));
                if let Some((lit_args, lit_env)) =
                    lit_param_env(ctx, f, |id| !wrap_subset || dec_ids.contains(&id))
                {
                    let lit_lhs = f_call_with_ly(Some(ls_ly.clone()), lit_args.clone());
                    let lit_can_call = lit_can_call_app(lit_args);
                    ctx.cur_this = f
                        .this_param
                        .as_ref()
                        .and_then(|tp| lit_env.get(&tp.id).cloned());
                    ctx.lit_unroll_scc = Some((f.scc_id, f.id));
                    let raw_lit_body = lower_expr(ctx, body, &lit_env, Some(ls_ly));
                    let lit_body =
                        ctx.coerce_to_expected_sort(raw_lit_body, &body.ty, &f.return_ty);
                    ctx.lit_unroll_scc = None;
                    let lit_eq = BoogieExpr::eq(lit_lhs.clone(), lit_body);
                    ctx.decls.push(BoogieDecl::Axiom {
                        expr: BoogieExpr::forall(
                            def_qvars,
                            vec![vec![lit_lhs]],
                            Some(3),
                            BoogieExpr::implies(
                                BoogieExpr::and(reveal_guard, lit_can_call),
                                lit_eq,
                            ),
                        ),
                        uses,
                    });
                }
            } else if !f.is_recursive
                && !value_params.is_empty()
                && expr_calls_any_recursive(body, ctx)
                && let Some((lit_args, lit_env)) = lit_param_env(ctx, f, |_| true)
            {
                let lit_lhs = f_call_with_ly(None, lit_args.clone());
                let lit_can_call = lit_can_call_app(lit_args);
                ctx.cur_this = f
                    .this_param
                    .as_ref()
                    .and_then(|tp| lit_env.get(&tp.id).cloned());
                ctx.lit_unroll_all_rec = true;
                let raw_lit_body = lower_expr(ctx, body, &lit_env, None);
                let lit_body = ctx.coerce_to_expected_sort(raw_lit_body, &body.ty, &f.return_ty);
                ctx.lit_unroll_all_rec = false;
                let lit_eq = BoogieExpr::eq(lit_lhs.clone(), lit_body);
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        req_params,
                        vec![vec![lit_lhs]],
                        Some(3),
                        BoogieExpr::implies(BoogieExpr::and(reveal_guard, lit_can_call), lit_eq),
                    ),
                    uses,
                });
            }
        }
        emit_older_consequence_axiom(ctx, f, uses_heap, &type_tag_vars);
        emit_function_frame_axiom(ctx, f, uses_heap, &type_tag_vars);
        ctx.cur_this = None;
        ctx.cur_this_sort = None;
        ctx.heap_in_scope = prev_heap_in_scope;
        ctx.active_type_param_tags = prev_tp_tags;
        emit_trait_dispatch_bridge(ctx, f);

        // Well-formedness check procedure
        if !f.span.is_copy()
            && !f.verify_disabled
            && (!f.is_included || ctx.opts.verify_included_files)
        {
            emit_proc_wf(ctx, f);
        }

        // Optional `by method` implementation procedure
        if f.by_method.is_some()
            && !f.verify_disabled
            && (!f.is_included || ctx.opts.verify_included_files)
        {
            crate::lower::stmt::lower_function_by_method(ctx, f);
        }
    }
}

fn collect_body_can_call_conj(
    ctx: &mut LowerCtx<'_>,
    expr: &bayleaf_resolve::TypedExpr,
    env: &HashMap<bayleaf_resolve::LocalId, BoogieExpr>,
    fuel: Option<&BoogieExpr>,
    self_id: DefId,
    self_scc: Option<usize>,
) -> Vec<BoogieExpr> {
    let mut out = Vec::new();
    let mut guards = Vec::new();
    let bound = HashSet::new();
    collect_can_calls_walk(
        ctx,
        expr,
        env,
        fuel,
        self_id,
        self_scc,
        &bound,
        &mut guards,
        &mut out,
    );
    out
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn collect_can_calls_walk(
    ctx: &mut LowerCtx<'_>,
    expr: &bayleaf_resolve::TypedExpr,
    env: &HashMap<bayleaf_resolve::LocalId, BoogieExpr>,
    fuel: Option<&BoogieExpr>,
    self_id: DefId,
    self_scc: Option<usize>,
    bound: &HashSet<bayleaf_resolve::LocalId>,
    guards: &mut Vec<BoogieExpr>,
    out: &mut Vec<BoogieExpr>,
) {
    use bayleaf_resolve::TypedExprKind;
    match &expr.kind {
        TypedExprKind::FunctionCall {
            at_label: _,
            func,
            owner_args,
            type_args,
            receiver,
            args,
            prefix_k,
        } => {
            if ctx.functions_by_id.get(func).copied().is_some_and(|f| {
                crate::lower::expr::is_function_value_ref(f, type_args, &expr.ty, args)
            }) {
                if let Some(r) = receiver {
                    collect_can_calls_walk(
                        ctx, r, env, fuel, self_id, self_scc, bound, guards, out,
                    );
                }
                return;
            }
            if let Some(k) = prefix_k {
                collect_can_calls_walk(ctx, k, env, fuel, self_id, self_scc, bound, guards, out);
            }
            if let Some(r) = receiver {
                collect_can_calls_walk(ctx, r, env, fuel, self_id, self_scc, bound, guards, out);
            }
            for a in args {
                collect_can_calls_walk(ctx, a, env, fuel, self_id, self_scc, bound, guards, out);
            }
            let same_scc = *func == self_id
                || self_scc.is_some_and(|s| {
                    ctx.functions_by_id
                        .get(func)
                        .is_some_and(|f| f.scc_id == Some(s))
                });
            if !same_scc
                && !expr_uses_any_local(expr, bound)
                && let Some(callee) = ctx.functions_by_id.get(func).copied()
            {
                let mut req_args = Vec::new();
                if matches!(
                    callee.kind,
                    bayleaf_syntax::FunctionKind::TwostatePredicate
                        | bayleaf_syntax::FunctionKind::TwostateFunction
                ) {
                    req_args.push(ctx.old_heap.clone());
                }
                if ctx.heap_funcs.contains(&callee.id) {
                    req_args.push(ctx.cur_heap.clone());
                }
                req_args.extend(ctx.fn_tag_args(callee, owner_args, type_args));
                if !callee.is_static
                    && let Some(tp) = &callee.this_param
                    && let Some(r) = receiver
                {
                    let lr = lower_expr(ctx, r, env, fuel.cloned());
                    req_args.push(ctx.coerce_to_expected_sort(lr, &r.ty, &tp.ty));
                }
                for (i, a) in args.iter().enumerate() {
                    let la = lower_expr(ctx, a, env, fuel.cloned());
                    let coerced = if let Some(p) = callee.params.get(i) {
                        ctx.coerce_to_expected_sort(la, &a.ty, &p.ty)
                    } else {
                        la
                    };
                    req_args.push(coerced);
                }
                let can_call_expr =
                    BoogieExpr::app(format!("{}#canCall", callee.boogie_name), req_args);
                let guarded = match guards.iter().cloned().reduce(BoogieExpr::and) {
                    Some(cond) => BoogieExpr::implies(cond, can_call_expr),
                    None => can_call_expr,
                };
                out.push(guarded);
            }
        }
        TypedExprKind::Let {
            is_such_that: false,
            vars,
            rhs,
            body,
            ..
        } => {
            if vars.len() == rhs.len() {
                let mut inner_env = env.clone();
                let mut inner_bound = bound.clone();
                let mut binds = Vec::new();
                for (v, r) in vars.iter().zip(rhs.iter()) {
                    collect_can_calls_walk(
                        ctx, r, env, fuel, self_id, self_scc, bound, guards, out,
                    );
                    if expr_uses_any_local(r, bound) {
                        inner_bound.insert(v.id);
                    } else {
                        let lname = format!("let_{}", v.id.0);
                        let lr = lower_expr(ctx, r, env, fuel.cloned());
                        let coerced = ctx.coerce_to_expected_sort(lr, &r.ty, &v.ty);
                        inner_env.insert(v.id, BoogieExpr::var(&lname));
                        binds.push((lname, coerced));
                    }
                }
                let mut inner_out = Vec::new();
                collect_can_calls_walk(
                    ctx,
                    body,
                    &inner_env,
                    fuel,
                    self_id,
                    self_scc,
                    &inner_bound,
                    guards,
                    &mut inner_out,
                );
                if !inner_out.is_empty() {
                    let conj = conjunction(inner_out);
                    if binds.is_empty() {
                        out.push(conj);
                    } else {
                        out.push(BoogieExpr::Let(binds, Box::new(conj)));
                    }
                }
            }
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            ..
        } => {
            let mut inner_bound = bound.clone();
            for b in binders {
                inner_bound.insert(b.id);
            }
            if let Some(r) = range {
                collect_can_calls_walk(
                    ctx,
                    r,
                    env,
                    fuel,
                    self_id,
                    self_scc,
                    &inner_bound,
                    guards,
                    out,
                );
            }
            collect_can_calls_walk(
                ctx,
                body,
                env,
                fuel,
                self_id,
                self_scc,
                &inner_bound,
                guards,
                out,
            );
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_can_calls_walk(ctx, cond, env, fuel, self_id, self_scc, bound, guards, out);
            if !expr_uses_any_local(cond, bound) {
                let lc = lower_expr(ctx, cond, env, fuel.cloned());
                guards.push(lc.clone());
                collect_can_calls_walk(
                    ctx,
                    then_branch,
                    env,
                    fuel,
                    self_id,
                    self_scc,
                    bound,
                    guards,
                    out,
                );
                guards.pop();
                guards.push(BoogieExpr::not(lc));
                collect_can_calls_walk(
                    ctx,
                    else_branch,
                    env,
                    fuel,
                    self_id,
                    self_scc,
                    bound,
                    guards,
                    out,
                );
                guards.pop();
            }
        }
        TypedExprKind::Binary { op, left, right } => {
            if is_guarding_connective(*op) {
                collect_can_calls_connective(
                    ctx, *op, left, right, env, fuel, self_id, self_scc, bound, guards, out,
                );
            } else {
                collect_can_calls_walk(ctx, left, env, fuel, self_id, self_scc, bound, guards, out);
                collect_can_calls_walk(
                    ctx, right, env, fuel, self_id, self_scc, bound, guards, out,
                );
            }
        }
        TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Cardinality(inner)
        | TypedExprKind::Cast { expr: inner, .. }
        | TypedExprKind::FieldRead {
            receiver: inner, ..
        } => {
            collect_can_calls_walk(ctx, inner, env, fuel, self_id, self_scc, bound, guards, out);
        }
        _ => {}
    }
}

/// Connectives whose left operand guards the `#canCall` conjuncts of the right operand.
const fn is_guarding_connective(op: bayleaf_syntax::BinOp) -> bool {
    matches!(
        op,
        bayleaf_syntax::BinOp::And | bayleaf_syntax::BinOp::Or | bayleaf_syntax::BinOp::Implies
    )
}

/// Collects from `left`, then from `right` under a guard from `left`. If `left` uses a local in
/// `bound`, there is no guard and `right` is skipped. Returns the lowered `left`, or `None` if it
/// uses a local in `bound`.
#[allow(clippy::too_many_arguments)]
fn collect_can_calls_connective(
    ctx: &mut LowerCtx<'_>,
    op: bayleaf_syntax::BinOp,
    left: &TypedExpr,
    right: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr>,
    fuel: Option<&BoogieExpr>,
    self_id: DefId,
    self_scc: Option<usize>,
    bound: &HashSet<LocalId>,
    guards: &mut Vec<BoogieExpr>,
    out: &mut Vec<BoogieExpr>,
) -> Option<LoweredOperand> {
    let LoweredOperand {
        expr: lowered,
        is_repeatable,
    } = collect_can_calls_and_lower_operand(
        ctx, left, env, fuel, self_id, self_scc, bound, guards, out,
    )?;
    guards.push(if op == bayleaf_syntax::BinOp::Or {
        BoogieExpr::not(lowered)
    } else {
        lowered
    });
    collect_can_calls_walk(ctx, right, env, fuel, self_id, self_scc, bound, guards, out);
    let expr = match guards.pop()? {
        BoogieExpr::Unary(BUnOp::Not, inner) if op == bayleaf_syntax::BinOp::Or => *inner,
        guard => guard,
    };
    Some(LoweredOperand {
        expr,
        is_repeatable,
    })
}

/// Collects from `expr`, then lowers it. Returns `None` if `expr` uses a local in `bound`.
///
/// For a chain of connectives this extends the lowered left operand of the inner node, and the
/// `bound` check of that operand, instead of repeating both for the whole prefix. An operand that
/// takes fresh names or emits declarations is lowered again, because the repeat is visible in the
/// output.
#[allow(clippy::too_many_arguments)]
fn collect_can_calls_and_lower_operand(
    ctx: &mut LowerCtx<'_>,
    expr: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr>,
    fuel: Option<&BoogieExpr>,
    self_id: DefId,
    self_scc: Option<usize>,
    bound: &HashSet<LocalId>,
    guards: &mut Vec<BoogieExpr>,
    out: &mut Vec<BoogieExpr>,
) -> Option<LoweredOperand> {
    if let TypedExprKind::Binary { op, left, right } = &expr.kind
        && is_guarding_connective(*op)
    {
        let lowered_left = collect_can_calls_connective(
            ctx, *op, left, right, env, fuel, self_id, self_scc, bound, guards, out,
        )?;
        if expr_uses_any_local(right, bound) {
            return None;
        }
        if lowered_left.is_repeatable {
            return Some(lower_observed(ctx, |ctx| {
                let lowered_right = lower_expr(ctx, right, env, fuel.cloned());
                combine_binary(
                    ctx,
                    *op,
                    lowered_left.expr,
                    lowered_right,
                    &left.ty,
                    &right.ty,
                )
            }));
        }
    } else {
        collect_can_calls_walk(ctx, expr, env, fuel, self_id, self_scc, bound, guards, out);
        if expr_uses_any_local(expr, bound) {
            return None;
        }
    }
    Some(lower_observed(ctx, |ctx| {
        lower_expr(ctx, expr, env, fuel.cloned())
    }))
}

fn without_var_decls(set: &HashSet<LocalId>, vars: &[VarDeclHir]) -> HashSet<LocalId> {
    let mut inner = set.clone();
    for v in vars {
        inner.remove(&v.id);
    }
    inner
}

fn collect_pattern_bound_ids(pat: &TypedPattern, out: &mut Vec<LocalId>) {
    match pat {
        TypedPattern::Wildcard(..) | TypedPattern::Lit(_) => {}
        TypedPattern::Var(v) => out.push(v.id),
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                collect_pattern_bound_ids(a, out);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            collect_pattern_bound_ids(left, out);
            collect_pattern_bound_ids(right, out);
        }
    }
}

fn assign_lhs_uses_any_local(lhs: &TypedAssignLhs, set: &HashSet<LocalId>) -> bool {
    match lhs {
        TypedAssignLhs::Local(id, ..) => set.contains(id),
        TypedAssignLhs::Field { receiver, .. } => expr_uses_any_local(receiver, set),
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            expr_uses_any_local(receiver, set)
                || indices.iter().any(|i| expr_uses_any_local(i, set))
        }
    }
}

fn any_expr_uses_local(exprs: &[TypedExpr], set: &HashSet<LocalId>) -> bool {
    exprs.iter().any(|e| expr_uses_any_local(e, set))
}

fn any_stmt_uses_local(stmts: &[TypedStmt], set: &HashSet<LocalId>) -> bool {
    stmts.iter().any(|s| stmt_uses_any_local(s, set))
}

fn opt_expr_uses_local(expr: Option<&TypedExpr>, set: &HashSet<LocalId>) -> bool {
    expr.is_some_and(|e| expr_uses_any_local(e, set))
}

fn stmt_uses_any_local(stmt: &TypedStmt, set: &HashSet<LocalId>) -> bool {
    if set.is_empty() {
        return false;
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => any_stmt_uses_local(stmts, set),
        TypedStmtKind::VarDecl { vars, init } => init.as_ref().is_some_and(|i| match i {
            TypedVarInit::Assign(rhs) => rhs.iter().any(|r| match r {
                TypedAssignRhs::Expr(e) => expr_uses_any_local(e, set),
                TypedAssignRhs::Havoc(_) => false,
            }),
            TypedVarInit::SuchThat {
                predicate: pred, ..
            } => expr_uses_any_local(pred, &without_var_decls(set, vars)),
        }),
        TypedStmtKind::Assign { lhs, rhs } => {
            lhs.iter().any(|l| assign_lhs_uses_any_local(l, set))
                || rhs.iter().any(|r| match r {
                    TypedAssignRhs::Expr(e) => expr_uses_any_local(e, set),
                    TypedAssignRhs::Havoc(_) => false,
                })
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            lhs.iter().any(|l| assign_lhs_uses_any_local(l, set))
                || expr_uses_any_local(predicate, set)
        }
        TypedStmtKind::MethodCall {
            receiver,
            args,
            outs,
            by_block,
            ..
        } => {
            opt_expr_uses_local(receiver.as_ref(), set)
                || any_expr_uses_local(args, set)
                || outs.iter().any(|o| assign_lhs_uses_any_local(o, set))
                || by_block
                    .as_deref()
                    .is_some_and(|b| any_stmt_uses_local(b, set))
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => expr_uses_any_local(e, set),
        TypedStmtKind::Assert { expr, by_block, .. } => {
            expr_uses_any_local(expr, set)
                || by_block
                    .as_deref()
                    .is_some_and(|b| any_stmt_uses_local(b, set))
        }
        TypedStmtKind::Expect { expr, msg } => {
            expr_uses_any_local(expr, set) || opt_expr_uses_local(msg.as_ref(), set)
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Modify { frames: values, .. }
        | TypedStmtKind::Yield(values) => any_expr_uses_local(values, set),
        TypedStmtKind::Label { stmt: inner, .. } => stmt_uses_any_local(inner, set),
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => false,
        TypedStmtKind::If { .. }
        | TypedStmtKind::IfCase { .. }
        | TypedStmtKind::While { .. }
        | TypedStmtKind::For { .. }
        | TypedStmtKind::Match { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Forall { .. }
        | TypedStmtKind::Opaque { .. } => stmt_compound_uses_any_local(stmt, set),
    }
}

fn loop_stmt_uses_any_local(stmt: &TypedStmt, set: &HashSet<LocalId>) -> bool {
    match &stmt.kind {
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            modifies,
            body,
        } => {
            opt_expr_uses_local(cond.as_ref(), set)
                || invariants
                    .iter()
                    .any(|cl| expr_uses_any_local(&cl.expr, set))
                || decreases.iter().any(|d| match d {
                    TypedDecreases::Expr(e) => expr_uses_any_local(e, set),
                    TypedDecreases::Star(_) => false,
                })
                || any_expr_uses_local(modifies, set)
                || body.as_deref().is_some_and(|b| any_stmt_uses_local(b, set))
        }
        TypedStmtKind::For {
            var,
            start,
            end,
            invariants,
            decreases,
            modifies,
            body,
            ..
        } => {
            let mut inner = set.clone();
            inner.remove(&var.id);
            expr_uses_any_local(start, set)
                || opt_expr_uses_local(end.as_ref(), set)
                || invariants
                    .iter()
                    .any(|cl| expr_uses_any_local(&cl.expr, &inner))
                || decreases.iter().any(|d| match d {
                    TypedDecreases::Expr(e) => expr_uses_any_local(e, &inner),
                    TypedDecreases::Star(_) => false,
                })
                || any_expr_uses_local(modifies, &inner)
                || body
                    .as_deref()
                    .is_some_and(|b| any_stmt_uses_local(b, &inner))
        }
        _ => false,
    }
}

fn stmt_compound_uses_any_local(stmt: &TypedStmt, set: &HashSet<LocalId>) -> bool {
    match &stmt.kind {
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            opt_expr_uses_local(cond.as_ref(), set)
                || any_stmt_uses_local(then_branch, set)
                || else_branch
                    .as_deref()
                    .is_some_and(|el| stmt_uses_any_local(el, set))
        }
        TypedStmtKind::IfCase { cases } => cases
            .iter()
            .any(|(g, body, _)| expr_uses_any_local(g, set) || any_stmt_uses_local(body, set)),
        TypedStmtKind::While { .. } | TypedStmtKind::For { .. } => {
            loop_stmt_uses_any_local(stmt, set)
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            expr_uses_any_local(scrutinee, set)
                || cases.iter().any(|c| {
                    let mut bound = Vec::new();
                    collect_pattern_bound_ids(&c.pattern, &mut bound);
                    let mut inner = set.clone();
                    for id in bound {
                        inner.remove(&id);
                    }
                    any_stmt_uses_local(&c.body, &inner)
                })
        }
        TypedStmtKind::Calc { lines, .. } => lines.iter().any(|l| {
            expr_uses_any_local(&l.expr, set) || l.hints.iter().any(|h| any_stmt_uses_local(h, set))
        }),
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            let inner = without_var_decls(set, binders);
            opt_expr_uses_local(range.as_ref(), &inner)
                || any_expr_uses_local(ensures, &inner)
                || body
                    .as_deref()
                    .is_some_and(|b| any_stmt_uses_local(b, &inner))
        }
        TypedStmtKind::Opaque { ensures, body } => {
            ensures.iter().any(|e| expr_uses_any_local(&e.expr, set))
                || any_stmt_uses_local(body, set)
        }
        _ => false,
    }
}

fn expr_uses_any_local(expr: &TypedExpr, set: &HashSet<LocalId>) -> bool {
    if set.is_empty() {
        return false;
    }
    match &expr.kind {
        TypedExprKind::Local(id, _) => set.contains(id),
        TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Cardinality(inner)
        | TypedExprKind::Cast { expr: inner, .. }
        | TypedExprKind::IsType { expr: inner, .. }
        | TypedExprKind::DatatypeDiscriminator {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDestructor {
            receiver: inner, ..
        }
        | TypedExprKind::FieldRead {
            receiver: inner, ..
        }
        | TypedExprKind::ConstRef(_, _, Some(inner), _)
        | TypedExprKind::TupleIndex {
            receiver: inner, ..
        }
        | TypedExprKind::ArrayLength {
            receiver: inner, ..
        }
        | TypedExprKind::MapMember {
            receiver: inner, ..
        }
        | TypedExprKind::RealFloor(inner)
        | TypedExprKind::Old { expr: inner, .. }
        | TypedExprKind::Fresh { expr: inner, .. }
        | TypedExprKind::Allocated(inner)
        | TypedExprKind::Assigned(inner)
        | TypedExprKind::MultiSetFrom(inner) => expr_uses_any_local(inner, set),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => expr_uses_any_local(left, set) || expr_uses_any_local(right, set),
        TypedExprKind::ChainedRel { first, ops } => {
            expr_uses_any_local(first, set) || ops.iter().any(|(_, r)| expr_uses_any_local(r, set))
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            expr_uses_any_local(k, set)
                || expr_uses_any_local(left, set)
                || expr_uses_any_local(right, set)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_uses_any_local(cond, set)
                || expr_uses_any_local(then_branch, set)
                || expr_uses_any_local(else_branch, set)
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            expr_uses_any_local(receiver, set)
                || expr_uses_any_local(index, set)
                || expr_uses_any_local(value, set)
        }
        TypedExprKind::Tuple(_)
        | TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::DatatypeCtor { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::Unchanged { .. }
        | TypedExprKind::MapDisplay { .. }
        | TypedExprKind::DatatypeUpdate { .. }
        | TypedExprKind::FunctionCall { .. }
        | TypedExprKind::Apply { .. }
        | TypedExprKind::ArrowRequires { .. }
        | TypedExprKind::ArrowReads { .. } => expr_agg_uses_any_local(expr, set),
        TypedExprKind::Let { .. }
        | TypedExprKind::SetComprehension { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Index { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::NewArray { .. }
        | TypedExprKind::StmtExpr { .. } => expr_compound_uses_any_local(expr, set),
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::ConstRef(..)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Error
        | TypedExprKind::Unreachable => false,
    }
}

fn expr_agg_uses_any_local(expr: &TypedExpr, set: &HashSet<LocalId>) -> bool {
    match &expr.kind {
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. }
        | TypedExprKind::NewObject { args: xs, .. }
        | TypedExprKind::Unchanged { exprs: xs, .. } => any_expr_uses_local(xs, set),
        TypedExprKind::MapDisplay { entries, .. } => entries
            .iter()
            .any(|(k, v)| expr_uses_any_local(k, set) || expr_uses_any_local(v, set)),
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            expr_uses_any_local(receiver, set)
                || updates.iter().any(|(_, v)| expr_uses_any_local(v, set))
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            opt_expr_uses_local(prefix_k.as_deref(), set)
                || opt_expr_uses_local(receiver.as_deref(), set)
                || any_expr_uses_local(args, set)
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            expr_uses_any_local(callee, set) || any_expr_uses_local(args, set)
        }
        _ => false,
    }
}

fn expr_compound_uses_any_local(expr: &TypedExpr, set: &HashSet<LocalId>) -> bool {
    match &expr.kind {
        TypedExprKind::Let {
            vars,
            is_such_that,
            rhs,
            body,
            ..
        } => {
            let inner = without_var_decls(set, vars);
            let rhs_set = if *is_such_that { &inner } else { set };
            any_expr_uses_local(rhs, rhs_set) || expr_uses_any_local(body, &inner)
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            triggers,
            ..
        } => {
            let inner = without_var_decls(set, binders);
            opt_expr_uses_local(range.as_deref(), &inner)
                || opt_expr_uses_local(term.as_deref(), &inner)
                || opt_expr_uses_local(map_val.as_deref(), &inner)
                || triggers.iter().any(|tg| any_expr_uses_local(tg, &inner))
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            let inner = without_var_decls(set, binders);
            opt_expr_uses_local(range.as_deref(), &inner)
                || expr_uses_any_local(body, &inner)
                || triggers.iter().any(|tg| any_expr_uses_local(tg, &inner))
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            let inner = without_var_decls(set, params);
            any_expr_uses_local(requires, &inner)
                || any_expr_uses_local(reads, &inner)
                || expr_uses_any_local(body, &inner)
        }
        TypedExprKind::Match { scrutinee, cases } => {
            expr_uses_any_local(scrutinee, set)
                || cases.iter().any(|c| {
                    let mut bound = Vec::new();
                    collect_pattern_bound_ids(&c.pattern, &mut bound);
                    let mut inner = set.clone();
                    for id in bound {
                        inner.remove(&id);
                    }
                    expr_uses_any_local(&c.body, &inner)
                })
        }
        TypedExprKind::Index { receiver, indices } => {
            expr_uses_any_local(receiver, set) || any_expr_uses_local(indices, set)
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            expr_uses_any_local(receiver, set)
                || opt_expr_uses_local(start.as_deref(), set)
                || opt_expr_uses_local(end.as_deref(), set)
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => opt_expr_uses_local(receiver.as_deref(), set) || any_expr_uses_local(indices, set),
        TypedExprKind::NewArray { dims, init, .. } => {
            any_expr_uses_local(dims, set) || opt_expr_uses_local(init.as_deref(), set)
        }
        TypedExprKind::StmtExpr { stmt, expr } => {
            stmt_uses_any_local(stmt, set) || expr_uses_any_local(expr, set)
        }
        _ => false,
    }
}

fn collect_expr_local_ids(expr: &TypedExpr, out: &mut HashSet<bayleaf_resolve::LocalId>) {
    let _ = crate::lower::expr::expr_any(expr, &mut |e| {
        if let TypedExprKind::Local(id, _) = &e.kind {
            out.insert(*id);
        }
        false
    });
}

fn expr_calls_any_recursive(expr: &TypedExpr, ctx: &LowerCtx<'_>) -> bool {
    crate::lower::expr::expr_any(expr, &mut |e| match &e.kind {
        TypedExprKind::FunctionCall { func, .. } => ctx
            .functions_by_id
            .get(func)
            .is_some_and(|c| c.is_recursive),
        _ => false,
    })
}

fn emit_methods(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let prog = ctx.prog;
    for dt in &prog.program.datatypes {
        if reachable.datatypes.contains(&dt.id) && !dt.span.is_copy() {
            for ctor in &dt.ctors {
                super::stmt::emit_ctor_defaults_wf(ctx, dt, ctor);
            }
        }
    }
    for m in &prog.program.methods {
        if reachable.methods.contains(&m.id)
            && (!m.is_included || ctx.opts.verify_included_files)
            && !m.verify_disabled
        {
            lower_method_impl(ctx, m);
        }
    }
    for cls in &prog.program.classes {
        if reachable.classes.contains(&cls.id) && cls.is_iterator && cls.iterator_body.is_some() {
            lower_iterator_body_proc(ctx, cls);
        }
    }
}
