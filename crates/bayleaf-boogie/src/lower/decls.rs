use std::collections::{HashMap, HashSet, VecDeque};

use bayleaf_resolve::{
    DatatypeHir, DefId, FunctionHir, MethodHir, ResolvedProgram, SubsetTypeHir, Ty, TypedAssignLhs,
    TypedAssignRhs, TypedDecreases, TypedExpr, TypedExprKind, TypedPattern, TypedStmt,
    TypedStmtKind, TypedVarInit,
};

use crate::ast::{BBinOp, BoogieCmd, BoogieDecl, BoogieExpr, BoogieProc, BoogieSort};
use crate::lower::LowerCtx;
use crate::lower::expr::{collect_used_tuple_arities, emit_wf_cmds, lower_expr, wf_expr};
use crate::lower::stmt::{emit_proc_wf, lower_method_impl};

#[derive(Default)]
struct ReachableDefs {
    funcs: HashSet<DefId>,
    methods: HashSet<DefId>,
    consts: HashSet<DefId>,
    datatypes: HashSet<DefId>,
    subsets: HashSet<DefId>,
    opaques: HashSet<DefId>,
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
    defs: ReachableDefs,
    queue: VecDeque<ReachWorkItem>,
}

impl<'a> ReachBuilder<'a> {
    fn new(prog: &'a ResolvedProgram, verify_included: bool) -> Self {
        Self {
            prog,
            verify_included,
            func_idx: prog
                .functions
                .iter()
                .enumerate()
                .map(|(i, x)| (x.id, i))
                .collect(),
            method_idx: prog
                .methods
                .iter()
                .enumerate()
                .map(|(i, x)| (x.id, i))
                .collect(),
            const_idx: prog
                .consts
                .iter()
                .enumerate()
                .map(|(i, x)| (x.id, i))
                .collect(),
            dt_idx: prog
                .datatypes
                .iter()
                .enumerate()
                .map(|(i, x)| (x.id, i))
                .collect(),
            sub_idx: prog
                .subsets
                .iter()
                .enumerate()
                .map(|(i, x)| (x.id, i))
                .collect(),
            op_idx: prog
                .opaques
                .iter()
                .enumerate()
                .map(|(i, x)| (x.id, i))
                .collect(),
            nt_idx: prog
                .newtypes
                .iter()
                .enumerate()
                .map(|(i, x)| (x.id, i))
                .collect(),
            cls_idx: prog
                .classes
                .iter()
                .enumerate()
                .map(|(i, x)| (x.id, i))
                .collect(),
            tr_idx: prog
                .traits
                .iter()
                .enumerate()
                .map(|(i, x)| (x.id, i))
                .collect(),
            defs: ReachableDefs::default(),
            queue: VecDeque::new(),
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
            Ty::Datatype { id, args, .. }
            | Ty::Opaque { id, args, .. }
            | Ty::Class { id, args, .. }
            | Ty::Trait { id, args, .. } => {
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
            TypedExprKind::ConstRef(cid, _) => self.enqueue_def(*cid),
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
            | TypedExprKind::TupleIndex { receiver: e, .. }
            | TypedExprKind::MapMember { receiver: e, .. } => self.visit_expr(e),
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
                func,
                type_args,
                receiver,
                args,
            } => {
                self.enqueue_def(*func);
                for ta in type_args {
                    self.visit_ty(ta);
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
                body,
            } => {
                for p in params {
                    self.visit_ty(&p.ty);
                }
                for r in requires {
                    self.visit_expr(r);
                }
                self.visit_expr(body);
            }
            TypedExprKind::StmtExpr { stmt, expr } => {
                self.visit_stmt(stmt);
                self.visit_expr(expr);
            }
            _ => {}
        }
    }

    fn visit_assign_lhs(&mut self, lhs: &TypedAssignLhs) {
        match lhs {
            TypedAssignLhs::Local(_, _, ty, _) => self.visit_ty(ty),
            TypedAssignLhs::Field { receiver, ty, .. } => {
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
                        TypedVarInit::SuchThat(pred) => self.visit_expr(pred),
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
            }
            TypedStmtKind::ExprStmt(e) | TypedStmtKind::Assume { expr: e } => self.visit_expr(e),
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
            TypedStmtKind::Return { values } | TypedStmtKind::Print(values) => {
                for v in values {
                    self.visit_expr(v);
                }
            }
            TypedStmtKind::Reveal { targets } => {
                for id in targets {
                    self.enqueue_def(*id);
                }
            }
            TypedStmtKind::Break { .. } | TypedStmtKind::Continue { .. } => {}
        }
    }

    #[allow(clippy::too_many_lines)]
    fn run(mut self) -> ReachableDefs {
        let inc_files = &self.prog.included_files;
        for f in &self.prog.functions {
            if self.verify_included || !f.is_included {
                self.enqueue_def(f.id);
            }
        }
        for m in &self.prog.methods {
            if self.verify_included || !m.is_included {
                self.enqueue_def(m.id);
            }
        }
        for c in &self.prog.consts {
            if self.verify_included || !c.is_included {
                self.enqueue_def(c.id);
            }
        }
        for d in &self.prog.datatypes {
            if self.verify_included || !inc_files.contains(&d.span.file) {
                self.enqueue_def(d.id);
            }
        }
        for s in &self.prog.subsets {
            if self.verify_included || !inc_files.contains(&s.span.file) {
                self.enqueue_def(s.id);
            }
        }
        for o in &self.prog.opaques {
            if self.verify_included || !inc_files.contains(&o.span.file) {
                self.enqueue_def(o.id);
            }
        }
        for n in &self.prog.newtypes {
            if self.verify_included || !inc_files.contains(&n.span.file) {
                self.enqueue_def(n.id);
            }
        }
        for c in &self.prog.classes {
            if self.verify_included || !inc_files.contains(&c.span.file) {
                self.enqueue_def(c.id);
            }
        }
        for t in &self.prog.traits {
            if self.verify_included || !inc_files.contains(&t.span.file) {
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

pub fn lower_all_declarations(ctx: &mut LowerCtx<'_>) {
    let reachable = ReachBuilder::new(&ctx.prog.program, ctx.opts.verify_included_files).run();
    collect_tuple_arities_in_program(ctx, &reachable);
    emit_opaque_sorts(ctx, &reachable);
    emit_datatypes(ctx, &reachable);
    emit_tuples(ctx);
    emit_subsets(ctx, &reachable);
    emit_consts(ctx, &reachable);
    emit_functions(ctx, &reachable);
    emit_methods(ctx, &reachable);
}

fn collect_tuple_arities_in_program(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let mut arities = HashSet::new();
    for f in &ctx.prog.program.functions {
        if !reachable.funcs.contains(&f.id) {
            continue;
        }
        for p in &f.params {
            collect_ty_tuples(&p.ty, &mut arities);
        }
        collect_ty_tuples(&f.return_ty, &mut arities);
        if let Some(b) = &f.body {
            collect_used_tuple_arities(b, &mut arities);
        }
        for r in &f.requires {
            collect_used_tuple_arities(&r.expr, &mut arities);
        }
        for e in &f.ensures {
            collect_used_tuple_arities(&e.expr, &mut arities);
        }
    }
    for m in &ctx.prog.program.methods {
        if !reachable.methods.contains(&m.id) {
            continue;
        }
        for p in &m.params {
            collect_ty_tuples(&p.ty, &mut arities);
        }
        for r in &m.returns {
            collect_ty_tuples(&r.ty, &mut arities);
        }
        for r in &m.requires {
            collect_used_tuple_arities(&r.expr, &mut arities);
        }
        for e in &m.ensures {
            collect_used_tuple_arities(&e.expr, &mut arities);
        }
    }
    ctx.tuple_arities = arities;
}

fn collect_ty_tuples(ty: &Ty, out: &mut HashSet<usize>) {
    match ty {
        Ty::Tuple(elems) => {
            if elems.len() >= 2 {
                out.insert(elems.len());
            }
            for e in elems {
                collect_ty_tuples(e, out);
            }
        }
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) => collect_ty_tuples(t, out),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            collect_ty_tuples(k, out);
            collect_ty_tuples(v, out);
        }
        Ty::Datatype { args, .. } | Ty::Subset { args, .. } | Ty::Opaque { args, .. } => {
            for a in args {
                collect_ty_tuples(a, out);
            }
        }
        Ty::Arrow { params, ret, .. } => {
            for p in params {
                collect_ty_tuples(p, out);
            }
            collect_ty_tuples(ret, out);
        }
        _ => {}
    }
}

fn emit_opaque_sorts(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    for op in &ctx.prog.program.opaques {
        if !reachable.opaques.contains(&op.id) {
            continue;
        }
        let sort_name = format!("Opaque.{}", op.name);
        ctx.decls.push(BoogieDecl::Sort(sort_name.clone()));
        let sort = BoogieSort::Named(sort_name.clone());
        let box_fn = format!("Box_{sort_name}");
        let unbox_fn = format!("Unbox_{sort_name}");
        let uses = vec![sort_name, box_fn.clone(), unbox_fn.clone()];
        ctx.decls.push(BoogieDecl::Function {
            name: box_fn.clone(),
            params: vec![("x".to_owned(), sort.clone())],
            ret: BoogieSort::Box,
            body: None,
            uses: uses.clone(),
        });
        ctx.decls.push(BoogieDecl::Function {
            name: unbox_fn.clone(),
            params: vec![("b".to_owned(), BoogieSort::Box)],
            ret: sort.clone(),
            body: None,
            uses: uses.clone(),
        });
        let x = BoogieExpr::var("x");
        let bx = BoogieExpr::app(&box_fn, vec![x.clone()]);
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("x".to_owned(), sort)],
                vec![vec![bx.clone()]],
                None,
                BoogieExpr::eq(BoogieExpr::app(&unbox_fn, vec![bx]), x),
            ),
            uses,
        });
    }
}

#[allow(clippy::too_many_lines)]
fn emit_datatypes(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let datatypes: Vec<DatatypeHir> = ctx.prog.program.datatypes.clone();
    for dt in datatypes {
        if !reachable.datatypes.contains(&dt.id) {
            continue;
        }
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
                uses: c_uses.clone(),
            });
        }

        // Destructors shared across constructors by field name
        for (fname, fsort) in &all_fields {
            let dest_fn = format!("{}.{}", dt.boogie_name, fname);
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

        // Constructor axioms: discriminator, $Is_DT, injectivity, DtRank
        for (c_idx, ctor) in dt.ctors.iter().enumerate() {
            let c_fn = &ctor_names[c_idx];
            let disc_fn = &disc_names[c_idx];
            let arg_vars: Vec<(String, BoogieSort)> = ctor
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| (format!("$a{i}"), ctx.sort_of_ty(&p.ty)))
                .collect();
            let arg_exprs: Vec<BoogieExpr> =
                arg_vars.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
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
            for (f_idx, field) in ctor.params.iter().enumerate() {
                let dest_fn = format!("{}.{}", dt.boogie_name, field.name);
                let proj = BoogieExpr::app(&dest_fn, vec![ctor_term.clone()]);
                fact = BoogieExpr::and(fact, BoogieExpr::eq(proj, arg_exprs[f_idx].clone()));
                if ctx.sort_of_ty(&field.ty) == BoogieSort::Datatype {
                    fact = BoogieExpr::and(
                        fact,
                        BoogieExpr::bin(
                            BBinOp::Lt,
                            BoogieExpr::app("DtRank", vec![arg_exprs[f_idx].clone()]),
                            BoogieExpr::app("DtRank", vec![ctor_term.clone()]),
                        ),
                    );
                } else if ctx.sort_of_ty(&field.ty) == BoogieSort::Seq {
                    fact = BoogieExpr::and(
                        fact,
                        BoogieExpr::bin(
                            BBinOp::Lt,
                            BoogieExpr::app("Seq#Rank", vec![arg_exprs[f_idx].clone()]),
                            BoogieExpr::app("DtRank", vec![ctor_term.clone()]),
                        ),
                    );
                }
            }

            // $Is_DT propagation
            let mut prem = BoogieExpr::BoolLit(true);
            for (f_idx, field) in ctor.params.iter().enumerate() {
                if let Some(c) = ctx.type_constraint(&arg_exprs[f_idx], &field.ty) {
                    prem = BoogieExpr::and(prem, c);
                }
            }
            let is_term = BoogieExpr::app(&is_name, vec![ctor_term.clone()]);

            if arg_vars.is_empty() {
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: fact,
                    uses: dt_uses.clone(),
                });
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: is_term,
                    uses: dt_uses.clone(),
                });
            } else {
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        arg_vars.clone(),
                        vec![vec![ctor_term.clone()]],
                        None,
                        fact,
                    ),
                    uses: dt_uses.clone(),
                });
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        arg_vars.clone(),
                        vec![vec![ctor_term.clone()]],
                        None,
                        BoogieExpr::implies(prem, is_term),
                    ),
                    uses: dt_uses.clone(),
                });
                // LitDt propagation through constructor
                let lit_args: Vec<BoogieExpr> = ctor
                    .params
                    .iter()
                    .enumerate()
                    .map(|(i, p)| ctx.lit_wrap(arg_exprs[i].clone(), &p.ty))
                    .collect();
                let lit_ctor = BoogieExpr::app("LitDt", vec![ctor_term]);
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        arg_vars,
                        vec![vec![lit_ctor.clone()]],
                        None,
                        BoogieExpr::eq(lit_ctor, BoogieExpr::app(c_fn, lit_args)),
                    ),
                    uses: dt_uses.clone(),
                });
            }
        }

        // Exhaustiveness + field constraints under $Is_DT(d)
        let d = BoogieExpr::var("d");
        let mut disj = BoogieExpr::BoolLit(false);
        for dn in &disc_names {
            disj = BoogieExpr::or(disj, BoogieExpr::app(dn, vec![d.clone()]));
        }
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![("d".to_owned(), BoogieSort::Datatype)],
                vec![vec![BoogieExpr::app(&is_name, vec![d.clone()])]],
                None,
                BoogieExpr::implies(BoogieExpr::app(&is_name, vec![d]), disj),
            ),
            uses: dt_uses.clone(),
        });

        // Disjointness & reconstruction: if is#C(d), d == C(d.f0, ...)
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
                        BoogieExpr::app(
                            format!("{}.{}", dt.boogie_name, p.name),
                            vec![dvar.clone()],
                        )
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
                uses: dt_uses.clone(),
            });

            // Field type constraints when $Is_DT(d) && is#C(d)
            for field in &ctor.params {
                let f_expr = BoogieExpr::app(
                    format!("{}.{}", dt.boogie_name, field.name),
                    vec![dvar.clone()],
                );
                if let Some(fc) = ctx.type_constraint(&f_expr, &field.ty) {
                    ctx.decls.push(BoogieDecl::Axiom {
                        expr: BoogieExpr::forall(
                            vec![("d".to_owned(), BoogieSort::Datatype)],
                            vec![vec![f_expr]],
                            None,
                            BoogieExpr::implies(
                                BoogieExpr::and(
                                    BoogieExpr::app(&is_name, vec![dvar.clone()]),
                                    BoogieExpr::app(&disc_names[c_idx], vec![dvar.clone()]),
                                ),
                                fc,
                            ),
                        ),
                        uses: dt_uses.clone(),
                    });
                }
            }
        }
    }
}

fn emit_tuples(ctx: &mut LowerCtx<'_>) {
    let arities: Vec<usize> = ctx.tuple_arities.iter().copied().collect();
    for arity in arities {
        let dt_name = format!("_System.Tuple{arity}");
        let ctor_name = format!("#_System._tuple#{arity}._#Make{arity}");
        let is_name = format!("$Is_Tuple{arity}");
        let uses = vec![dt_name.clone(), ctor_name.clone(), is_name.clone()];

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
            name: is_name,
            params: vec![("d".to_owned(), BoogieSort::Datatype)],
            ret: BoogieSort::Bool,
            body: None,
            uses: uses.clone(),
        });
        for i in 0..arity {
            let proj = format!("{dt_name}._{i}");
            ctx.decls.push(BoogieDecl::Function {
                name: proj,
                params: vec![("d".to_owned(), BoogieSort::Datatype)],
                ret: BoogieSort::Box,
                body: None,
                uses: uses.clone(),
            });
        }
        let vars: Vec<(String, BoogieSort)> = (0..arity)
            .map(|i| (format!("$t{i}"), BoogieSort::Box))
            .collect();
        let arg_exprs: Vec<BoogieExpr> = vars.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
        let ctor_app = BoogieExpr::app(&ctor_name, arg_exprs.clone());
        let mut conj = BoogieExpr::BoolLit(true);
        for (i, arg) in arg_exprs.iter().enumerate() {
            let proj = BoogieExpr::app(format!("{dt_name}._{i}"), vec![ctor_app.clone()]);
            conj = BoogieExpr::and(conj, BoogieExpr::eq(proj, arg.clone()));
        }
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(vars, vec![vec![ctor_app]], None, conj),
            uses,
        });
    }
}

fn emit_subsets(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let subsets: Vec<SubsetTypeHir> = ctx.prog.program.subsets.clone();
    for sub in subsets {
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
            uses: vec![pred_fn],
        });
    }
}

fn emit_consts(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let consts = ctx.prog.program.consts.clone();
    for c in consts {
        if !reachable.consts.contains(&c.id) {
            continue;
        }
        let sort = ctx.sort_of_ty(&c.ty);
        let uses = vec![c.boogie_name.clone()];
        ctx.decls.push(BoogieDecl::Const {
            name: c.boogie_name.clone(),
            sort,
            unique: false,
            uses: uses.clone(),
        });
        let c_var = BoogieExpr::var(&c.boogie_name);
        if let Some(tc) = ctx.type_constraint(&c_var, &c.ty) {
            ctx.decls.push(BoogieDecl::Axiom {
                expr: tc,
                uses: uses.clone(),
            });
        }
        if let Some(init) = &c.init {
            let env = HashMap::new();
            let rhs = lower_expr(ctx, init, &env, None);
            if !c.is_opaque {
                let eq = BoogieExpr::eq(c_var, rhs.clone());
                ctx.decls.push(BoogieDecl::Axiom { expr: eq, uses });
            }
            if !c.is_axiom && (!c.is_included || ctx.opts.verify_included_files) {
                let mut cmds = Vec::new();
                let mut wf_guards = Vec::new();
                wf_expr(ctx, init, &env, None, &mut wf_guards);
                emit_wf_cmds(ctx, wf_guards, &mut cmds);
                if let Some(tc) = ctx.type_constraint(&rhs, &c.ty) {
                    let meta = ctx.alloc_assert(
                        init.span,
                        None,
                        format!("constant initializer must satisfy type '{}'", c.ty),
                        "well-formedness",
                    );
                    cmds.push(BoogieCmd::Assert(meta, tc));
                }
                if !cmds.is_empty() {
                    ctx.procs.push(BoogieProc {
                        name: format!("CheckWellformed$${}", c.boogie_name),
                        verbose_name: format!("{} (well-formedness)", c.name),
                        member_name: c.name,
                        kind: "well-formedness",
                        file_id: c.file_id,
                        is_included: c.is_included,
                        span: c.span,
                        params: Vec::new(),
                        locals: Vec::new(),
                        body: cmds,
                    });
                }
            }
        }
    }
}

#[allow(clippy::too_many_lines)]
fn emit_functions(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let funcs: Vec<FunctionHir> = ctx.prog.program.functions.clone();
    for f in funcs {
        if !reachable.funcs.contains(&f.id) {
            continue;
        }
        let mut params: Vec<(String, BoogieSort)> = Vec::new();
        let mut param_vars: Vec<(String, BoogieSort)> = Vec::new();
        let mut env = HashMap::new();

        if f.is_recursive {
            params.push(("$ly".to_owned(), BoogieSort::LayerType));
        }
        if let Some(tp) = &f.this_param {
            let pname = format!("v_{}", tp.id.0);
            let psort = ctx.sort_of_ty(&tp.ty);
            params.push((pname.clone(), psort.clone()));
            param_vars.push((pname.clone(), psort));
            env.insert(tp.id, BoogieExpr::var(pname));
        }
        for p in &f.params {
            let pname = format!("v_{}", p.id.0);
            let psort = ctx.sort_of_ty(&p.ty);
            params.push((pname.clone(), psort.clone()));
            param_vars.push((pname.clone(), psort));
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
            params: param_vars.clone(),
            ret: BoogieSort::Bool,
            body: None,
            uses: uses.clone(),
        });

        let req_fn = format!("{}#requires", f.boogie_name);
        ctx.decls.push(BoogieDecl::Function {
            name: req_fn.clone(),
            params: param_vars.clone(),
            ret: BoogieSort::Bool,
            body: None,
            uses: uses.clone(),
        });

        let reveal_name = format!("reveal_{}", f.boogie_name);
        if f.is_opaque {
            ctx.decls.push(BoogieDecl::Const {
                name: reveal_name.clone(),
                sort: BoogieSort::Bool,
                unique: false,
                uses: uses.clone(),
            });
        }

        let arg_exprs: Vec<BoogieExpr> =
            param_vars.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
        let can_call_app = BoogieExpr::app(&can_call, arg_exprs.clone());
        let req_app = BoogieExpr::app(&req_fn, arg_exprs.clone());

        let mut req_conj = BoogieExpr::BoolLit(true);
        for p in &f.params {
            if let Some(c) = ctx.type_constraint(&BoogieExpr::var(format!("v_{}", p.id.0)), &p.ty) {
                req_conj = BoogieExpr::and(req_conj, c);
            }
        }
        for req in &f.requires {
            req_conj = BoogieExpr::and(req_conj, lower_expr(ctx, &req.expr, &env, None));
        }

        let ly_var = BoogieExpr::var("$ly");
        let ls_ly = BoogieExpr::app("$LS", vec![ly_var.clone()]);
        let f_call_with_ly = |ly: Option<BoogieExpr>, args: Vec<BoogieExpr>| {
            let mut full = Vec::new();
            if let Some(l) = ly {
                full.push(l);
            }
            full.extend(args);
            BoogieExpr::app(&f.boogie_name, full)
        };

        // #requires axiom + #requires ==> #canCall
        if param_vars.is_empty() {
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
                    param_vars.clone(),
                    vec![vec![req_app.clone()]],
                    None,
                    BoogieExpr::eq(req_app.clone(), req_conj.clone()),
                ),
                uses: uses.clone(),
            });
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    param_vars.clone(),
                    vec![vec![req_app.clone()]],
                    None,
                    BoogieExpr::implies(req_app, can_call_app.clone()),
                ),
                uses: uses.clone(),
            });
            // Also trigger `#canCall` directly on valid calls so functions with satisfied
            // preconditions reduce in callers/lemmas even without explicit `#requires` calls.
            let direct_call =
                f_call_with_ly(f.is_recursive.then(|| ly_var.clone()), arg_exprs.clone());
            let direct_qvars = if f.is_recursive {
                let mut vs = vec![("$ly".to_owned(), BoogieSort::LayerType)];
                vs.extend(param_vars.clone());
                vs
            } else {
                param_vars.clone()
            };
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    direct_qvars,
                    vec![vec![direct_call]],
                    None,
                    BoogieExpr::implies(req_conj, can_call_app.clone()),
                ),
                uses: uses.clone(),
            });
        }

        // Layer / fuel synonym axioms for recursive functions
        if f.is_recursive {
            let mut ls_vars = vec![("$ly".to_owned(), BoogieSort::LayerType)];
            ls_vars.extend(param_vars.clone());
            let f_step = f_call_with_ly(Some(ls_ly.clone()), arg_exprs.clone());
            let f_layer = f_call_with_ly(Some(ly_var.clone()), arg_exprs.clone());
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    ls_vars.clone(),
                    vec![vec![f_step.clone()]],
                    None,
                    BoogieExpr::eq(f_step, f_layer.clone()),
                ),
                uses: uses.clone(),
            });
            let f_bot = f_call_with_ly(
                Some(BoogieExpr::app("AsFuelBottom", vec![ly_var.clone()])),
                arg_exprs.clone(),
            );
            let f_zero = f_call_with_ly(Some(BoogieExpr::var("$LZ")), arg_exprs.clone());
            ctx.decls.push(BoogieDecl::Axiom {
                expr: BoogieExpr::forall(
                    ls_vars,
                    vec![vec![f_bot]],
                    None,
                    BoogieExpr::eq(f_layer, f_zero),
                ),
                uses: uses.clone(),
            });
        }

        // Consequence axiom (ensures + return type constraint)
        let f_conseq_call =
            f_call_with_ly(f.is_recursive.then(|| ly_var.clone()), arg_exprs.clone());
        let mut ens_env = env.clone();
        if let Some(rv) = &f.return_var {
            ens_env.insert(rv.id, f_conseq_call.clone());
        }
        let mut conseq = ctx
            .type_constraint(&f_conseq_call, &f.return_ty)
            .unwrap_or(BoogieExpr::BoolLit(true));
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
            let qvars = if f.is_recursive {
                let mut vs = vec![("$ly".to_owned(), BoogieSort::LayerType)];
                vs.extend(param_vars.clone());
                vs
            } else {
                param_vars.clone()
            };
            let expr = if qvars.is_empty() {
                axiom_body
            } else {
                BoogieExpr::forall(qvars, vec![vec![f_conseq_call]], None, axiom_body)
            };
            ctx.decls.push(BoogieDecl::Axiom {
                expr,
                uses: uses.clone(),
            });
        }

        // Definition axiom (for functions with a body)
        if let Some(body) = &f.body {
            let reveal_guard = if f.is_opaque {
                BoogieExpr::var(&reveal_name)
            } else {
                BoogieExpr::BoolLit(true)
            };
            let def_lhs = f_call_with_ly(f.is_recursive.then(|| ls_ly.clone()), arg_exprs);
            ctx.def_rec_scc = f.is_recursive.then_some((f.scc_id, f.id));
            let body_expr = lower_expr(ctx, body, &env, f.is_recursive.then(|| ly_var.clone()));
            ctx.def_rec_scc = None;
            let eq = BoogieExpr::eq(def_lhs.clone(), body_expr);
            let def_body =
                BoogieExpr::implies(BoogieExpr::and(reveal_guard.clone(), can_call_app), eq);

            let qvars = if f.is_recursive {
                let mut vs = vec![("$ly".to_owned(), BoogieSort::LayerType)];
                vs.extend(param_vars.clone());
                vs
            } else {
                param_vars.clone()
            };
            let def_axiom = if qvars.is_empty() {
                def_body
            } else {
                BoogieExpr::forall(qvars, vec![vec![def_lhs]], None, def_body)
            };
            ctx.decls.push(BoogieDecl::Axiom {
                expr: def_axiom,
                uses: uses.clone(),
            });

            // Literal unrolling axiom for recursive functions (matches Dafny's `{ F($LS($ly), Lit(...)) }`)
            if f.is_recursive && !param_vars.is_empty() {
                let mut lit_args = Vec::new();
                let mut lit_env = HashMap::new();
                let mut idx = 0_usize;
                if let Some(tp) = &f.this_param {
                    let lit = ctx.lit_wrap(BoogieExpr::var(format!("v_{}", tp.id.0)), &tp.ty);
                    lit_env.insert(tp.id, lit.clone());
                    lit_args.push(lit);
                    idx += 1;
                }
                let _ = idx;
                for p in &f.params {
                    let lit = ctx.lit_wrap(BoogieExpr::var(format!("v_{}", p.id.0)), &p.ty);
                    lit_env.insert(p.id, lit.clone());
                    lit_args.push(lit);
                }
                let lit_lhs = f_call_with_ly(Some(ls_ly.clone()), lit_args.clone());
                let lit_can_call = BoogieExpr::app(&can_call, lit_args);
                ctx.lit_unroll_scc = Some((f.scc_id, f.id));
                let lit_body = lower_expr(ctx, body, &lit_env, Some(ls_ly));
                ctx.lit_unroll_scc = None;
                let lit_eq = BoogieExpr::eq(lit_lhs.clone(), lit_body);
                let mut qvars = vec![("$ly".to_owned(), BoogieSort::LayerType)];
                qvars.extend(param_vars);
                ctx.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        qvars,
                        vec![vec![lit_lhs]],
                        Some(3),
                        BoogieExpr::implies(BoogieExpr::and(reveal_guard, lit_can_call), lit_eq),
                    ),
                    uses,
                });
            }
        }

        // Well-formedness check procedure
        if !f.verify_disabled && !f.is_axiom && (!f.is_included || ctx.opts.verify_included_files) {
            emit_proc_wf(ctx, &f);
        }

        // Optional `by method` implementation procedure
        if f.by_method.is_some()
            && !f.verify_disabled
            && !f.is_axiom
            && (!f.is_included || ctx.opts.verify_included_files)
        {
            crate::lower::stmt::lower_function_by_method(ctx, &f);
        }
    }
}

fn emit_methods(ctx: &mut LowerCtx<'_>, reachable: &ReachableDefs) {
    let methods: Vec<MethodHir> = ctx.prog.program.methods.clone();
    for m in methods {
        if reachable.methods.contains(&m.id)
            && (!m.is_included || ctx.opts.verify_included_files)
            && !m.verify_disabled
            && !m.is_axiom
        {
            lower_method_impl(ctx, &m);
        }
    }
}
