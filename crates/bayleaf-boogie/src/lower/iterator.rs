//! Iterators: the well-formedness of the specification, the body, and `yield`.
//!
//! The parameters, the yields and the implicit members of an iterator are fields of `this`. The
//! caller runs between two `yield` statements, so `yield` forgets the heap except for `this`, the
//! objects of `_reads` and the objects of `_new`.

use super::{
    BBinOp, BTreeMap, BoogieCmd, BoogieExpr, BoogieProc, BoogieSort, CallerMeasure, ClassHir,
    HashMap, HashSet, LocalId, LowerCtx, MethodHir, ProcBuilder, Span, SpecClauseHir, Ty,
    TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind, WhileSpec,
    assign_heap, assume_heap_pred, assume_var_and_alloc_constraints, check_default_values,
    cmd_has_assert, collect_direct_fn_callees_expr, collect_direct_fn_callees_stmt,
    declare_implicit_k_locals, default_fuel, default_values, emit_auto_reveal_assumptions,
    emit_heap_frame_preservation, ensure_reveal_lbl_locals, is_allocated, lower_assert_expr,
    lower_expr, lower_stmt, obj_in_frame_expr, split_goal,
};
use crate::lower::goals::GoalError;
use bayleaf_resolve::visitor::statements_contain_hide;
use bayleaf_syntax::{BinOp, MethodKind};

const OLD_ITER_HEAP: &str = "$_OldIterHeap";
const YIELD_COUNT: &str = "$_yieldCount";

/// What the statements of an iterator body need to know about the iterator.
#[derive(Clone)]
pub(super) struct IteratorState {
    boogie_name: String,
    body_span: Span,
    /// `this`, `this._reads`, `this._new`: the objects that `yield` keeps.
    kept: Vec<TypedExpr>,
    new_field: TypedExpr,
    /// Every yield field with its history.
    yields: Vec<(TypedExpr, TypedExpr)>,
    yield_requires: Vec<SpecClauseHir>,
    yield_ensures: Vec<SpecClauseHir>,
}

/// The members that the resolver made for an iterator.
struct IteratorMembers<'p> {
    ctor: &'p MethodHir,
    move_next: &'p MethodHir,
    /// The reads clause of `Valid`: `this`, `this._reads`, `this._new`.
    valid_reads: &'p [TypedExpr],
}

fn iterator_members<'p>(ctx: &LowerCtx<'p>, cls: &ClassHir) -> Option<IteratorMembers<'p>> {
    let [ctor_id, move_next_id] = cls.methods.as_slice() else {
        return None;
    };
    Some(IteratorMembers {
        ctor: ctx.methods_by_id.get(ctor_id).copied()?,
        move_next: ctx.methods_by_id.get(move_next_id).copied()?,
        valid_reads: &ctx.functions_by_id.get(cls.functions.first()?)?.reads,
    })
}

fn field_of(like: &TypedExpr, name: &str, ty: &Ty) -> TypedExpr {
    let mut field_read = like.clone();
    if let TypedExprKind::FieldRead { field, .. } = &mut field_read.kind {
        name.clone_into(field);
    }
    field_read.ty = ty.clone();
    field_read
}

/// `ensures` clauses of `MoveNext` that the user wrote, without their guard `more` or `!more`.
fn user_ensures(move_next: &MethodHir, for_yield: bool) -> Vec<SpecClauseHir> {
    let synthetic = move_next.requires.first().map(|valid| valid.span);
    let mut clauses = Vec::new();
    for clause in &move_next.ensures {
        if Some(clause.span) != synthetic
            && let TypedExprKind::Binary {
                op: BinOp::Implies,
                left,
                right,
            } = &clause.expr.kind
            && matches!(left.kind, TypedExprKind::Local(..)) == for_yield
        {
            clauses.push(SpecClauseHir {
                expr: (**right).clone(),
                ..clause.clone()
            });
        }
    }
    clauses
}

impl IteratorState {
    fn new(cls: &ClassHir, members: &IteratorMembers<'_>) -> Option<Self> {
        let new_field = members.valid_reads.last()?.clone();
        // The mutable fields are the yields, each one before its history, and then `_new`.
        let mutable: Vec<_> = cls
            .fields
            .iter()
            .filter(|f| !cls.immutable_fields.contains(&f.name) && f.name != "_new")
            .map(|f| TypedExpr {
                span: f.span,
                ..field_of(&new_field, &f.name, &f.ty)
            })
            .collect();
        let yields = mutable
            .as_chunks()
            .0
            .iter()
            .map(|[field, history]| (field.clone(), history.clone()))
            .collect();
        Some(Self {
            boogie_name: cls.boogie_name.clone(),
            body_span: cls.iterator_body_span.unwrap_or(cls.span),
            kept: members.valid_reads.to_vec(),
            new_field,
            yields,
            yield_requires: members.move_next.requires.iter().skip(1).cloned().collect(),
            yield_ensures: user_ensures(members.move_next, true),
        })
    }

    fn field_name(&self, field_read: &TypedExpr) -> BoogieExpr {
        let short = match &field_read.kind {
            TypedExprKind::FieldRead { field, .. } => field.as_str(),
            _ => "",
        };
        BoogieExpr::var(format!("{}.{short}", self.boogie_name))
    }

    /// `|this.ys| == $_yieldCount` for every history field.
    fn yield_count_matches(&self, pb: &mut ProcBuilder<'_, '_>, out: &mut Vec<BoogieCmd>) {
        for (_, history) in &self.yields {
            let history = lower_expr(pb.ctx, history, &pb.env, None);
            out.push(BoogieCmd::Assume(BoogieExpr::eq(
                BoogieExpr::var(YIELD_COUNT),
                BoogieExpr::app("Seq#Length", vec![history]),
            )));
        }
    }

    /// Writes `value` to a field of `this`.
    fn write_field(
        &self,
        pb: &ProcBuilder<'_, '_>,
        field: &TypedExpr,
        value: BoogieExpr,
        out: &mut Vec<BoogieCmd>,
    ) {
        let Some(this) = pb.ctx.cur_this.clone() else {
            return;
        };
        let boxed = pb.ctx.box_expr(value, &field.ty);
        out.push(assign_heap(
            &pb.ctx.cur_heap,
            this,
            self.field_name(field),
            boxed,
        ));
        out.push(assume_heap_pred("$IsGoodHeap", &pb.ctx.cur_heap));
    }
}

/// Replaces the heap by a later one. Allocated objects keep their fields if `kept` holds for them;
/// `kept` gets the object `$o` and the heap before the change.
fn havoc_heap(
    pb: &mut ProcBuilder<'_, '_>,
    kept: impl FnOnce(&mut ProcBuilder<'_, '_>, &BoogieExpr, &BoogieExpr) -> BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    let heap = pb.ctx.cur_heap.clone();
    let before = BoogieExpr::var(pb.bind_local("yield_h", BoogieSort::Heap, heap.clone(), out));
    let kept = kept(pb, &BoogieExpr::var("$o"), &before);
    out.push(BoogieCmd::Havoc(vec!["$Heap".to_owned()]));
    out.push(assume_heap_pred("$IsGoodHeap", &heap));
    out.push(BoogieCmd::Assume(BoogieExpr::app(
        "$HeapSucc",
        vec![before.clone(), heap.clone()],
    )));
    out.push(assume_heap_pred("$IsHeapAnchor", &heap));
    emit_heap_frame_preservation(&before, &heap, BoogieExpr::not(kept), out);
}

fn in_frame(
    pb: &mut ProcBuilder<'_, '_>,
    obj: &BoogieExpr,
    frame: &[TypedExpr],
    heap: &BoogieExpr,
) -> BoogieExpr {
    obj_in_frame_expr(pb.ctx, obj, frame, &pb.env, heap.clone(), None)
}

/// `$YieldHavoc`, then the `yield requires` clauses.
fn yield_havoc(pb: &mut ProcBuilder<'_, '_>, it: &IteratorState, out: &mut Vec<BoogieCmd>) {
    havoc_heap(pb, |pb, o, heap| in_frame(pb, o, &it.kept, heap), out);
    for req in &it.yield_requires {
        let cond = lower_expr(pb.ctx, &req.expr, &pb.env, Some(default_fuel()));
        out.push(BoogieCmd::Assume(cond));
    }
    out.push(save_iter_heap(pb));
}

fn save_iter_heap(pb: &ProcBuilder<'_, '_>) -> BoogieCmd {
    BoogieCmd::Assign(vec![(OLD_ITER_HEAP.to_owned(), pb.ctx.cur_heap.clone())])
}

/// Runs `f` with `old` as the state after the last `yield`.
fn with_iter_heap<T>(
    pb: &mut ProcBuilder<'_, '_>,
    f: impl FnOnce(&mut ProcBuilder<'_, '_>) -> T,
) -> T {
    let entry = std::mem::replace(&mut pb.ctx.old_heap, BoogieExpr::var(OLD_ITER_HEAP));
    let result = f(pb);
    pb.ctx.old_heap = entry;
    result
}

pub(super) fn lower_yield(
    pb: &mut ProcBuilder<'_, '_>,
    values: &[TypedExpr],
    span: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let Some(it) = pb.iterator.clone() else {
        return;
    };
    if !values.is_empty() {
        let update = TypedStmt {
            kind: TypedStmtKind::Assign {
                lhs: it.yields.iter().filter_map(|(y, _)| as_lhs(y)).collect(),
                rhs: values.iter().cloned().map(TypedAssignRhs::Expr).collect(),
            },
            span,
        };
        let start = out.len();
        lower_stmt(pb, &update, out);
        // The implicit targets of yield are declared by the signature,
        // but an assignment in a new body has not been checked before.
        if !span.is_copy() && it.yields.iter().any(|(field, _)| field.span.is_copy()) {
            for cmd in &mut out[start..] {
                cmd.force_checks();
            }
        }
    }
    for (field, history) in &it.yields {
        let appended = TypedExpr {
            kind: TypedExprKind::Binary {
                op: BinOp::Add,
                left: Box::new(history.clone()),
                right: Box::new(TypedExpr {
                    kind: TypedExprKind::SeqDisplay(vec![field.clone()]),
                    ty: history.ty.clone(),
                    span,
                }),
            },
            ty: history.ty.clone(),
            span,
        };
        let value = lower_expr(pb.ctx, &appended, &pb.env, None);
        it.write_field(pb, history, value, out);
    }
    out.push(BoogieCmd::Assign(vec![(
        YIELD_COUNT.to_owned(),
        BoogieExpr::bin(
            BBinOp::Add,
            BoogieExpr::var(YIELD_COUNT),
            BoogieExpr::int(1),
        ),
    )]));
    it.yield_count_matches(pb, out);
    with_iter_heap(pb, |pb| {
        for ens in &it.yield_ensures {
            let fuel = Some(default_fuel());
            let cond = lower_assert_expr(pb.ctx, &ens.expr, &pb.env, fuel.clone());
            let error = GoalError {
                at: Some(span),
                message: "possible violation of yield-ensures condition",
                kind: "yield-ensures violation",
            };
            split_goal(pb.ctx, &ens.expr, cond)
                .with_error(ens.error_message.as_deref())
                .emit(pb.ctx, &error, out, |meta| {
                    // An inherited yield did not establish a postcondition
                    // first introduced by this refinement.
                    meta.is_forced = span.is_copy() && !ens.span.is_copy();
                });
            let known = lower_expr(pb.ctx, &ens.expr, &pb.env, fuel);
            out.push(BoogieCmd::Assume(known));
        }
    });
    yield_havoc(pb, &it, out);
}

fn as_lhs(field_read: &TypedExpr) -> Option<TypedAssignLhs> {
    let TypedExprKind::FieldRead {
        receiver,
        owner,
        field,
    } = &field_read.kind
    else {
        return None;
    };
    Some(TypedAssignLhs::Field {
        receiver: receiver.clone(),
        owner: *owner,
        const_id: None,
        field: field.clone(),
        ty: field_read.ty.clone(),
        span: field_read.span,
    })
}

/// Adds the object that `new` made to `this._new`.
pub(super) fn record_new_object(
    pb: &mut ProcBuilder<'_, '_>,
    obj: &BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    let Some(it) = pb.iterator.clone() else {
        return;
    };
    let known = lower_expr(pb.ctx, &it.new_field, &pb.env, None);
    let boxed = BoogieExpr::app("Box_Ref", vec![obj.clone()]);
    let extended = BoogieExpr::app("Set#UnionOne", vec![known, boxed]);
    it.write_field(pb, &it.new_field, extended, out);
}

/// `$IterCollectNewObjects`: adds the objects that a call allocated since `before` to `this._new`.
pub(super) fn record_new_objects(
    pb: &mut ProcBuilder<'_, '_>,
    before: &BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    let Some(it) = pb.iterator.clone() else {
        return;
    };
    let known = lower_expr(pb.ctx, &it.new_field, &pb.env, None);
    let set = pb.ctx.fresh_var("iter_new");
    let sort = pb.ctx.sort_of_ty(&it.new_field.ty);
    pb.locals.push((set.clone(), sort));
    out.push(BoogieCmd::Havoc(vec![set.clone()]));
    let set = BoogieExpr::var(set);
    let obj = BoogieExpr::var("$o");
    let has = |s: &BoogieExpr| {
        BoogieExpr::Select(
            Box::new(s.clone()),
            Box::new(BoogieExpr::app("Box_Ref", vec![obj.clone()])),
        )
    };
    let is_new = BoogieExpr::and(
        BoogieExpr::neq(obj.clone(), BoogieExpr::var("null")),
        BoogieExpr::and(
            BoogieExpr::not(is_allocated(before, &obj)),
            is_allocated(&pb.ctx.cur_heap, &obj),
        ),
    );
    out.push(BoogieCmd::Assume(BoogieExpr::forall(
        vec![("$o".to_owned(), BoogieSort::Ref)],
        vec![vec![has(&set)]],
        None,
        BoogieExpr::eq(has(&set), BoogieExpr::or(has(&known), is_new)),
    )));
    it.write_field(pb, &it.new_field, set, out);
}

/// An assignment to the field `_new` of an iterator must not add objects.
pub(super) fn check_new_shrinks(
    pb: &mut ProcBuilder<'_, '_>,
    obj: &BoogieExpr,
    field: &str,
    value: &BoogieExpr,
    span: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let is_new_field = field.strip_suffix("._new").is_some_and(|owner| {
        let classes = &pb.ctx.prog.program.classes;
        (classes.iter()).any(|c| c.is_iterator && c.boogie_name == owner)
    });
    if !is_new_field {
        return;
    }
    let ty = Ty::Set(Box::new(Ty::Object { nullable: true }));
    let read = vec![pb.ctx.cur_heap.clone(), obj.clone(), BoogieExpr::var(field)];
    let known = pb.ctx.unbox_expr(BoogieExpr::app("read", read), &ty);
    let meta = pb.ctx.alloc_assert(
        span,
        None,
        "an assignment to _new is only allowed to shrink the set",
        "assignment shrinks",
    );
    let subset = BoogieExpr::app("Set#Subset", vec![value.clone(), known]);
    out.push(BoogieCmd::Assert(meta, subset));
}

/// The implicit loop invariant `fresh(_new)`.
fn new_is_fresh(pb: &mut ProcBuilder<'_, '_>) -> Option<BoogieExpr> {
    let new_field = pb.iterator.as_ref()?.new_field.clone();
    let fresh = TypedExpr {
        ty: Ty::Bool,
        span: new_field.span,
        kind: TypedExprKind::Fresh {
            at_label: None,
            expr: Box::new(new_field),
        },
    };
    Some(lower_assert_expr(
        pb.ctx,
        &fresh,
        &pb.env,
        Some(default_fuel()),
    ))
}

pub(super) fn assert_new_is_fresh(
    pb: &mut ProcBuilder<'_, '_>,
    span: Span,
    out: &mut Vec<BoogieCmd>,
) {
    if let Some(fresh) = new_is_fresh(pb) {
        let message = "assertion could not be proved";
        let meta = pb
            .ctx
            .alloc_assert(span, None, message, "invariant violation");
        out.push(BoogieCmd::Assert(meta, fresh));
    }
}

/// What holds at the head of a loop in an iterator, after the loop changed the state.
pub(super) fn assume_loop_head(
    pb: &mut ProcBuilder<'_, '_>,
    spec: &WhileSpec<'_>,
    out: &mut Vec<BoogieCmd>,
) {
    let Some(it) = pb.iterator.clone() else {
        return;
    };
    if spec.body.is_some_and(|b| b.iter().any(stmt_yields)) {
        out.push(BoogieCmd::Havoc(vec![OLD_ITER_HEAP.to_owned()]));
        it.yield_count_matches(pb, out);
        out.extend(iter_heap_facts(pb));
    }
    if let Some(fresh) = new_is_fresh(pb) {
        out.push(BoogieCmd::Assume(fresh));
    }
}

fn iter_heap_facts(pb: &ProcBuilder<'_, '_>) -> [BoogieCmd; 2] {
    let old = BoogieExpr::var(OLD_ITER_HEAP);
    [
        assume_heap_pred("$IsGoodHeap", &old),
        BoogieCmd::Assume(BoogieExpr::app(
            "$HeapSucc",
            vec![old, pb.ctx.cur_heap.clone()],
        )),
    ]
}

fn stmt_yields(stmt: &TypedStmt) -> bool {
    match &stmt.kind {
        TypedStmtKind::Yield(_) => true,
        TypedStmtKind::Block(body) | TypedStmtKind::Opaque { body, .. } => {
            body.iter().any(stmt_yields)
        }
        TypedStmtKind::Label { stmt, .. } => stmt_yields(stmt),
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => then_branch.iter().any(stmt_yields) || else_branch.as_deref().is_some_and(stmt_yields),
        TypedStmtKind::IfCase { cases } => {
            (cases.iter()).any(|(_, body, _)| body.iter().any(stmt_yields))
        }
        TypedStmtKind::While { body, .. } | TypedStmtKind::For { body, .. } => {
            (body.iter().flatten()).any(stmt_yields)
        }
        TypedStmtKind::Match { cases, .. } => {
            (cases.iter()).any(|c| c.body.iter().any(stmt_yields))
        }
        _ => false,
    }
}

/// Emits the procedures of an iterator: the well-formedness of `Valid` and of the specification,
/// and the correctness of the body. The constructor has its own procedure.
pub fn lower_iterator(ctx: &mut LowerCtx<'_>, cls: &ClassHir) {
    let Some(members) = iterator_members(ctx, cls) else {
        return;
    };
    let ctor = members.ctor;
    if ctor.is_included && !ctx.opts.verify_included_files {
        return;
    }
    let Some(state) = IteratorState::new(cls, &members) else {
        return;
    };
    let mut method = MethodHir {
        name: cls.name.clone(),
        full_name: if cls.module_path.is_empty() {
            cls.name.clone()
        } else {
            format!("{}.{}", cls.module_path.join("."), cls.name)
        },
        kind: MethodKind::Method,
        params: ctor.params.clone(),
        returns: Vec::new(),
        requires: ctor.requires.clone(),
        ensures: user_ensures(members.move_next, false),
        is_included: ctor.is_included,
        resource_limit: ctor.resource_limit,
        isolate_assertions: ctor.isolate_assertions,
        time_limit: ctor.time_limit,
        body: cls.iterator_body.clone(),
        ..members.move_next.clone()
    };
    // The body may change `this` and the objects of the modifies clause. Its new objects are fresh.
    method.modifies.truncate(1);
    (method.modifies).extend(cls.iterator_modifies.iter().cloned());

    in_iterator_proc(ctx, cls, &method, &members, &state, lower_valid_wf);
    // `{:verify false}` is not an attribute of the implicit members.
    if ctor.verify_disabled {
        return;
    }
    in_iterator_proc(ctx, cls, &method, &members, &state, lower_spec_wf);
    if method.body.is_some() {
        in_iterator_proc(ctx, cls, &method, &members, &state, lower_body);
    }
}

/// The calls of an iterator have the measure of `MoveNext`.
fn set_caller(
    ctx: &mut LowerCtx<'_>,
    move_next: &MethodHir,
    method: &MethodHir,
    env: &HashMap<LocalId, BoogieExpr>,
) {
    ctx.caller = CallerMeasure::new(
        ctx,
        (move_next.id, move_next.scc_id),
        (&move_next.decreases, move_next.has_explicit_decreases),
        None,
        method.this_param.as_ref(),
        &[],
        env,
    )
    .map(std::rc::Rc::new);
}

/// `this` is an iterator of the class `cls`.
fn this_facts(cls: &ClassHir, this: &BoogieExpr) -> [BoogieCmd; 2] {
    let class = BoogieExpr::app("dtype", vec![this.clone()]);
    [
        BoogieExpr::neq(this.clone(), BoogieExpr::var("null")),
        BoogieExpr::eq(class, BoogieExpr::int(i64::from(cls.id.0))),
    ]
    .map(BoogieCmd::Assume)
}

struct ProcSpec {
    name: String,
    verbose_name: String,
    kind: &'static str,
    body: Vec<BoogieCmd>,
}

/// Makes a procedure over `this` and the parameters, and drops it if it has no proof obligation.
fn in_iterator_proc(
    ctx: &mut LowerCtx<'_>,
    cls: &ClassHir,
    method: &MethodHir,
    members: &IteratorMembers<'_>,
    state: &IteratorState,
    lower: impl FnOnce(
        &mut ProcBuilder<'_, '_>,
        &ClassHir,
        &IteratorMembers<'_>,
        Vec<BoogieCmd>,
    ) -> Option<ProcSpec>,
) {
    let saved = (
        ctx.heap_in_scope,
        ctx.in_ghost_wf,
        ctx.old_heap.clone(),
        ctx.cur_heap.clone(),
        ctx.cur_this.take(),
        ctx.cur_this_sort.take(),
    );
    // The fields that the constructor before this procedure had to set.
    ctx.ctor_defass_fields.clear();
    ctx.ctor_type_facts.clear();
    ctx.heap_in_scope = true;
    ctx.in_ghost_wf = true;
    ctx.cur_heap = BoogieExpr::var("$Heap");
    ctx.old_heap = BoogieExpr::var("$Heap_old");
    ctx.label_heaps.clear();

    let heap = ctx.cur_heap.clone();
    let mut pre = vec![
        assume_heap_pred("$IsGoodHeap", &heap),
        BoogieCmd::Assign(vec![("$Heap_old".to_owned(), heap.clone())]),
        assume_heap_pred("$IsHeapAnchor", &heap),
    ];
    let mut params = Vec::new();
    let mut env = HashMap::new();
    let mut local_tys = HashMap::new();
    for p in method.this_param.iter().chain(&method.params) {
        let name = format!("v_{}", p.id.0);
        let var = BoogieExpr::var(&name);
        params.push((name, ctx.sort_of_ty(&p.ty)));
        env.insert(p.id, var.clone());
        local_tys.insert(p.id, p.ty.clone());
        assume_var_and_alloc_constraints(ctx, true, &var, &p.ty, &heap, &mut pre);
    }
    if let Some(tp) = &method.this_param {
        let this = BoogieExpr::var(format!("v_{}", tp.id.0));
        pre.extend(this_facts(cls, &this));
        if let Some(tp) = &members.ctor.this_param {
            env.insert(tp.id, this.clone());
        }
        ctx.cur_this_sort = Some(ctx.sort_of_ty(&tp.ty));
        ctx.cur_this = Some(this);
    }
    ctx.has_call = false;
    ctx.contains_hide = (cls.iterator_body.as_deref()).is_some_and(statements_contain_hide);
    set_caller(ctx, members.move_next, method, &env);
    let mut pb = ProcBuilder {
        ctx,
        locals: vec![
            ("$Heap".to_owned(), BoogieSort::Heap),
            ("$Heap_old".to_owned(), BoogieSort::Heap),
            (OLD_ITER_HEAP.to_owned(), BoogieSort::Heap),
        ],
        local_tys,
        env,
        method,
        ensures_list: Vec::new(),
        return_vars: Vec::new(),
        tracked_defass: BTreeMap::new(),
        return_trackers: BTreeMap::new(),
        ctor_consts: Vec::new(),
        new_object: None,
        k_param_ref: None,
        loop_labels: Vec::new(),
        reveal_scopes: 0,
        label_scopes: HashMap::new(),
        loop_modifies: None,
        next_proof: None,
        iterator: Some(state.clone()),
    };
    if let Some(spec) = lower(&mut pb, cls, members, pre) {
        pb.ctx.push_proc(BoogieProc {
            name: spec.name,
            verbose_name: spec.verbose_name,
            member_name: method.full_name.clone(),
            kind: spec.kind,
            file_id: method.file_id,
            is_included: method.is_included,
            arithmetic_solver: pb.ctx.arithmetic_solver(&cls.module_path),
            resource_limit: method.resource_limit,
            isolate_assertions: method.isolate_assertions,
            time_limit: method.time_limit,
            span: cls.span,
            params,
            locals: pb.locals,
            body: spec.body,
            has_call: pb.ctx.has_call,
            proof_deps: Vec::new(),
            is_method_or_ctor: false,
            body_start: state.body_span,
        });
    }
    ctx.caller = None;
    ctx.contains_hide = false;
    (
        ctx.heap_in_scope,
        ctx.in_ghost_wf,
        ctx.old_heap,
        ctx.cur_heap,
        ctx.cur_this,
        ctx.cur_this_sort,
    ) = saved;
}

/// The reads clause of `Valid` must cover the fields that it mentions.
fn lower_valid_wf(
    pb: &mut ProcBuilder<'_, '_>,
    cls: &ClassHir,
    members: &IteratorMembers<'_>,
    mut body: Vec<BoogieCmd>,
) -> Option<ProcSpec> {
    let this = pb.ctx.cur_this.clone()?;
    let heap = pb.ctx.cur_heap.clone();
    let signature = pb
        .ctx
        .prog
        .program
        .refining_iterator_origins
        .get(&cls.span)
        .copied()
        .unwrap_or(cls.span);
    for clause in members.valid_reads.iter().skip(1) {
        // Immutable fields are functions of this. Only the mutable
        // fields of the reads frame require a heap read.
        if let TypedExprKind::FieldRead { field, .. } = &clause.kind
            && cls.immutable_fields.contains(field)
        {
            continue;
        }
        let readable = in_frame(pb, &this, members.valid_reads, &heap);
        let mut meta = pb.ctx.alloc_assert(
            signature,
            None,
            "insufficient reads clause to read field",
            "well-formedness",
        );
        meta.is_forced = signature.is_copy();
        body.push(BoogieCmd::Assert(meta, readable));
    }
    Some(ProcSpec {
        name: format!("CheckWellformed$${}.Valid", cls.boogie_name),
        verbose_name: format!("{}.Valid (well-formedness)", cls.name),
        kind: "well-formedness",
        body,
    })
}

fn check_wf(pb: &mut ProcBuilder<'_, '_>, exprs: &[TypedExpr], out: &mut Vec<BoogieCmd>) {
    for e in exprs {
        pb.emit_wf(e, out);
    }
}

fn check_wf_and_assume(
    pb: &mut ProcBuilder<'_, '_>,
    clauses: &[SpecClauseHir],
    out: &mut Vec<BoogieCmd>,
) {
    for clause in clauses {
        pb.emit_wf(&clause.expr, out);
        assume_clause(pb, clause, out);
    }
}

fn assume_clause(pb: &mut ProcBuilder<'_, '_>, clause: &SpecClauseHir, out: &mut Vec<BoogieCmd>) {
    let cond = lower_expr(pb.ctx, &clause.expr, &pb.env, Some(default_fuel()));
    out.push(BoogieCmd::Assume(cond));
}

fn lower_spec_wf(
    pb: &mut ProcBuilder<'_, '_>,
    cls: &ClassHir,
    members: &IteratorMembers<'_>,
    mut body: Vec<BoogieCmd>,
) -> Option<ProcSpec> {
    let it = pb.iterator.clone()?;
    let valid = members.move_next.requires.first()?;
    let defaults = default_values(&members.ctor.params);
    check_default_values(pb.ctx, defaults, &pb.env, None, &mut body);
    check_wf_and_assume(pb, &members.ctor.requires, &mut body);
    check_wf(pb, &cls.iterator_modifies, &mut body);
    check_wf(pb, &cls.iterator_reads, &mut body);
    check_wf(pb, &cls.iterator_decreases, &mut body);
    for ens in &members.ctor.ensures {
        assume_clause(pb, ens, &mut body);
    }

    // `$IterHavoc0`: only the objects of `_reads` that the iterator does not change are kept.
    let reads = it.kept.get(1..2)?;
    let modified = members.move_next.modifies.get(..2)?;
    havoc_heap(
        pb,
        |pb, o, heap| {
            let read = in_frame(pb, o, reads, heap);
            let changed = in_frame(pb, o, modified, heap);
            BoogieExpr::and(read, BoogieExpr::not(changed))
        },
        &mut body,
    );
    assume_clause(pb, valid, &mut body);
    check_wf_and_assume(pb, &it.yield_requires, &mut body);
    body.push(save_iter_heap(pb));

    // `$IterHavoc1`: a call of `MoveNext`.
    let frame = &members.move_next.modifies;
    havoc_heap(
        pb,
        |pb, o, heap| BoogieExpr::not(in_frame(pb, o, frame, heap)),
        &mut body,
    );
    with_iter_heap(pb, |pb| {
        let implicit = members.move_next.ensures.iter();
        for ens in implicit
            .filter(|e| e.span == valid.span && matches!(e.expr.kind, TypedExprKind::Fresh { .. }))
        {
            assume_clause(pb, ens, &mut body);
        }
        let mut at_yield = Vec::new();
        let mut at_end = Vec::new();
        assume_clause(pb, valid, &mut at_yield);
        for (field, history) in &it.yields {
            let entry = std::mem::replace(&mut pb.ctx.cur_heap, BoogieExpr::var(OLD_ITER_HEAP));
            let before = lower_expr(pb.ctx, history, &pb.env, None);
            pb.ctx.cur_heap = entry;
            let now = lower_expr(pb.ctx, history, &pb.env, None);
            let last = lower_expr(
                pb.ctx,
                &TypedExpr {
                    kind: TypedExprKind::SeqDisplay(vec![field.clone()]),
                    ty: history.ty.clone(),
                    span: field.span,
                },
                &pb.env,
                None,
            );
            let grown = BoogieExpr::app("Seq#Append", vec![before.clone(), last]);
            at_yield.push(BoogieCmd::Assume(BoogieExpr::eq(now.clone(), grown)));
            at_end.push(BoogieCmd::Assume(BoogieExpr::eq(now, before)));
        }
        check_wf_and_assume(pb, &it.yield_ensures, &mut at_yield);
        check_wf_and_assume(pb, &pb.method.ensures, &mut at_end);
        body.push(BoogieCmd::If {
            cond: None,
            then_cmds: at_yield,
            else_cmds: at_end,
        });
    });
    body.iter().any(cmd_has_assert).then(|| ProcSpec {
        name: format!("CheckWellFormed$${}", cls.boogie_name),
        verbose_name: format!("{} (well-formedness)", cls.name),
        kind: "well-formedness",
        body,
    })
}

fn lower_body(
    pb: &mut ProcBuilder<'_, '_>,
    cls: &ClassHir,
    members: &IteratorMembers<'_>,
    mut body: Vec<BoogieCmd>,
) -> Option<ProcSpec> {
    let it = pb.iterator.clone()?;
    let stmts = pb.method.body.as_deref()?;
    declare_implicit_k_locals(
        pb.ctx,
        pb.method,
        &mut pb.locals,
        &mut pb.local_tys,
        &mut pb.env,
        &mut body,
    );
    assume_opacity(pb, stmts, &mut body);
    for req in &members.ctor.requires {
        let cond = lower_expr(pb.ctx, &req.expr, &pb.env, Some(default_fuel()));
        body.push(BoogieCmd::Assume(match &req.label {
            Some(label) => {
                BoogieExpr::implies(BoogieExpr::var(format!("$reveal_lbl_{label}")), cond)
            }
            None => cond,
        }));
    }
    for ens in &members.ctor.ensures {
        assume_clause(pb, ens, &mut body);
    }
    pb.locals.push((YIELD_COUNT.to_owned(), BoogieSort::Int));
    let no_yields = BoogieExpr::eq(BoogieExpr::var(YIELD_COUNT), BoogieExpr::int(0));
    body.push(BoogieCmd::Assume(no_yields));
    it.yield_count_matches(pb, &mut body);
    yield_havoc(pb, &it, &mut body);

    pb.ctx.in_ghost_wf = false;
    for stmt in stmts {
        lower_stmt(pb, stmt, &mut body);
    }
    // Clients get the ensures clauses from MoveNext, so "old" in them refers to the heap on entry
    // to that call (`$_OldIterHeap`), and they must be checked even when the body has no other
    // proof obligation.
    with_iter_heap(pb, |pb| {
        for ens in &pb.method.ensures {
            let cond = lower_assert_expr(pb.ctx, &ens.expr, &pb.env, Some(default_fuel()));
            pb.ensures_list.push((
                split_goal(pb.ctx, &ens.expr, cond).with_error(ens.error_message.as_deref()),
                None,
            ));
        }
    });
    if !pb.ensures_list.is_empty() {
        pb.emit_postconditions(it.body_span, true, &mut body);
    }
    if !pb.ctx.has_call && !body.iter().any(cmd_has_assert) {
        return None;
    }
    ensure_reveal_lbl_locals(&body, &mut pb.locals);
    Some(ProcSpec {
        name: format!("Impl$${}", cls.boogie_name),
        verbose_name: format!("{} (correctness)", cls.name),
        kind: "correctness",
        body,
    })
}

/// Which functions are opaque at the start of the body.
fn assume_opacity(pb: &ProcBuilder<'_, '_>, stmts: &[TypedStmt], out: &mut Vec<BoogieCmd>) {
    if pb.ctx.auto_reveal_opacity {
        let mut seeds = HashSet::new();
        for clause in pb.method.requires.iter().chain(&pb.method.ensures) {
            collect_direct_fn_callees_expr(&clause.expr, &mut seeds);
        }
        for s in stmts {
            collect_direct_fn_callees_stmt(s, &mut seeds);
        }
        let depth = pb.method.auto_reveal_depth.unwrap_or(1);
        emit_auto_reveal_assumptions(pb.ctx, &seeds, None, depth, out);
    }
}
