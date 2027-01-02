//! The `reads` clause of the function, lambda or method that is checked, and what it lets the
//! callees read.

use std::collections::HashMap;
use std::hash::BuildHasher;
use std::rc::Rc;

use bayleaf_core::Span;
use bayleaf_resolve::{DefId, FunctionHir, LocalId, MethodHir, Ty, TypedExpr, TypedExprKind};
use bayleaf_syntax::{BinOp, FunctionKind, MethodKind};

use super::LowerCtx;
use super::expr::{
    WfItem, ensure_apply_decl, ensure_reads_decl, ensure_requires_decl, is_allocated_ref,
    lower_expr, lower_frame_expr, obj_in_lowered_frames,
};
use super::stmt::{FrameItem, FrameTarget, frame_field, obj_in_items};
use crate::ir::ast::{BBinOp, BoogieExpr, BoogieSort};

/// The values of the expressions of a `reads` clause.
#[derive(Default)]
pub struct ReadsFrame {
    items: Vec<FrameItem>,
    functions: Vec<FunctionFrame>,
    /// Objects that are newer than this heap are always in the frame.
    entry_heap: Option<BoogieExpr>,
    /// The frame of `reads *`.
    includes_all: bool,
    /// The clause to which a failing access belongs. A default argument
    /// has no such scope.
    scope: Option<ReadScope>,
}

/// A function in a frame: all that it reads for an argument (`f.reads`), or all its results.
struct FunctionFrame {
    heap: BoogieExpr,
    value: BoogieExpr,
    arity: usize,
    /// The type of the results, or `None` for `f.reads`.
    result: Option<Ty>,
}

impl FunctionFrame {
    fn new<S: BuildHasher + Clone>(
        ctx: &mut LowerCtx<'_>,
        frame: &TypedExpr,
        env: &HashMap<LocalId, BoogieExpr, S>,
        fuel: Option<&BoogieExpr>,
    ) -> Option<Self> {
        if let Some(function) = function_of_reads(frame)
            && let Ty::Arrow { params, .. } = function.ty.unwrap_subset_base()
        {
            let value = lower_expr(ctx, function, env, fuel.cloned());
            return Some(Self {
                heap: ctx.arrow_heap(function),
                value,
                arity: params.len(),
                result: None,
            });
        }
        let Ty::Arrow { params, ret, .. } = frame.ty.unwrap_subset_base() else {
            return None;
        };
        let value = lower_expr(ctx, frame, env, fuel.cloned());
        Some(Self {
            heap: ctx.arrow_heap(frame),
            value,
            arity: params.len(),
            result: Some(ret.as_ref().clone()),
        })
    }

    /// The function reads nothing for all arguments.
    fn has_no_reads(&self, ctx: &mut LowerCtx<'_>) -> BoogieExpr {
        let args = (0..self.arity).map(|i| format!("$arg{i}"));
        let mut binders: Vec<_> = args.map(|a| (a, BoogieSort::Box)).collect();
        let mut call_args = vec![self.heap.clone(), self.value.clone()];
        call_args.extend(binders.iter().map(|(a, _)| BoogieExpr::var(a)));
        let set = BoogieExpr::app(ensure_reads_decl(ctx, self.arity), call_args);
        let member = select_ref(set, &BoogieExpr::var("$o"));
        binders.push(("$o".to_owned(), BoogieSort::Ref));
        let trigger = vec![vec![member.clone()]];
        BoogieExpr::forall(binders, trigger, None, BoogieExpr::not(member))
    }

    /// Whether `obj` is in the frame for some arguments.
    fn includes(&self, ctx: &mut LowerCtx<'_>, obj: &BoogieExpr) -> BoogieExpr {
        let args: Vec<String> = (0..self.arity).map(|i| format!("$arg{i}")).collect();
        let mut call_args = vec![self.heap.clone(), self.value.clone()];
        call_args.extend(args.iter().map(BoogieExpr::var));
        let (trigger, member) = match &self.result {
            None => {
                let set = BoogieExpr::app(ensure_reads_decl(ctx, self.arity), call_args);
                let member = select_ref(set, obj);
                (member.clone(), member)
            }
            Some(ty) => {
                let requires = ensure_requires_decl(ctx, self.arity);
                let requires = BoogieExpr::app(requires, call_args.clone());
                let result = BoogieExpr::app(ensure_apply_decl(ctx, self.arity), call_args);
                let value = ctx.unbox_expr(result.clone(), ty);
                let member = obj_in_lowered_frames(ctx, obj, &[(value, ty.clone())]);
                (result, BoogieExpr::and(requires, member))
            }
        };
        if args.is_empty() {
            return member;
        }
        BoogieExpr::not(BoogieExpr::forall(
            args.into_iter().map(|a| (a, BoogieSort::Box)).collect(),
            vec![vec![trigger]],
            None,
            BoogieExpr::not(member),
        ))
    }
}

fn select_ref(set: BoogieExpr, obj: &BoogieExpr) -> BoogieExpr {
    BoogieExpr::Select(
        Box::new(set),
        Box::new(BoogieExpr::app("Box_Ref", vec![obj.clone()])),
    )
}

/// Dafny's frame axiom for a typed function value. Agreement on the
/// objects in either reads set preserves all three selectors. Keep the
/// argument types here because the selectors themselves use boxes.
pub(super) fn arrow_frame(ctx: &LowerCtx<'_>, value: &BoogieExpr, params: &[Ty]) -> BoogieExpr {
    let h0 = BoogieExpr::var("$h0");
    let h1 = BoogieExpr::var("$h1");
    let mut vars = vec![
        ("$h0".to_owned(), BoogieSort::Heap),
        ("$h1".to_owned(), BoogieSort::Heap),
    ];
    let succ = BoogieExpr::app("$HeapSucc", vec![h0.clone(), h1.clone()]);
    let mut guard = BoogieExpr::and(
        succ.clone(),
        BoogieExpr::and(
            BoogieExpr::app("$IsGoodHeap", vec![h0.clone()]),
            BoogieExpr::app("$IsGoodHeap", vec![h1.clone()]),
        ),
    );
    let mut args = vec![value.clone()];
    for (index, ty) in params.iter().enumerate() {
        let name = format!("$bx_{index}");
        let arg = BoogieExpr::var(&name);
        if let Some(condition) = ctx.boxed_constraint_at(&arg, ty, 0) {
            guard = BoogieExpr::and(guard, condition);
        }
        vars.push((name, BoogieSort::Box));
        args.push(arg);
    }
    let selector = |name: &str, heap: &BoogieExpr| {
        BoogieExpr::app(
            format!("{name}#{}", params.len()),
            std::iter::once(heap.clone())
                .chain(args.iter().cloned())
                .collect(),
        )
    };
    let agrees = |heap: &BoogieExpr| {
        let o = BoogieExpr::var("$o");
        let field = BoogieExpr::var("$field");
        let read =
            |h: &BoogieExpr| BoogieExpr::app("read", vec![h.clone(), o.clone(), field.clone()]);
        let member = select_ref(selector("Reads", heap), &o);
        BoogieExpr::forall(
            vec![
                ("$o".to_owned(), BoogieSort::Ref),
                ("$field".to_owned(), BoogieSort::Field),
            ],
            Vec::new(),
            None,
            BoogieExpr::implies(
                BoogieExpr::and(BoogieExpr::neq(o.clone(), BoogieExpr::var("null")), member),
                BoogieExpr::eq(read(&h0), read(&h1)),
            ),
        )
    };
    let triggers = ["Reads", "Requires", "Apply"]
        .map(|name| vec![succ.clone(), selector(name, &h1)])
        .to_vec();
    let same = |name| BoogieExpr::eq(selector(name, &h0), selector(name, &h1));
    // An application in this frame fact is not a source-level call.
    // Guard it so #canCall cannot grant its own precondition.
    let in_domain = BoogieExpr::and(selector("Requires", &h0), selector("Requires", &h1));
    let equal = BoogieExpr::and(
        BoogieExpr::and(same("Reads"), same("Requires")),
        BoogieExpr::implies(in_domain, same("Apply")),
    );
    let unchanged = BoogieExpr::or(agrees(&h0), agrees(&h1));
    BoogieExpr::forall(
        vars,
        triggers,
        None,
        BoogieExpr::implies(BoogieExpr::and(guard, unchanged), equal),
    )
}

/// The function `f`, if `frame` is `f.reads` or `f.reads(x)`.
fn read_function(frame: &TypedExpr) -> Option<&TypedExpr> {
    match &frame.kind {
        TypedExprKind::ArrowReads { callee, .. } => Some(callee),
        // `(f.reads)(x)`
        TypedExprKind::Apply { callee, .. } => function_of_reads(callee),
        _ => function_of_reads(frame),
    }
}

/// The function `f`, if `frame` is `f.reads`.
fn function_of_reads(frame: &TypedExpr) -> Option<&TypedExpr> {
    match &frame.kind {
        TypedExprKind::FieldRead {
            receiver, field, ..
        } if field == "reads" && matches!(receiver.ty.unwrap_subset_base(), Ty::Arrow { .. }) => {
            Some(receiver)
        }
        _ => None,
    }
}

#[derive(Clone, Copy)]
enum ReadScope {
    Function(FunctionKind),
    Method(MethodKind),
    Lambda,
}

impl ReadScope {
    fn designator(self) -> &'static str {
        match self {
            Self::Function(kind) => match kind {
                FunctionKind::Function | FunctionKind::FunctionMethod => "function",
                FunctionKind::Predicate | FunctionKind::PredicateMethod => "predicate",
                FunctionKind::TwostateFunction => "twostate function",
                FunctionKind::TwostatePredicate => "twostate predicate",
                FunctionKind::LeastPredicate => "least predicate",
                FunctionKind::GreatestPredicate => "greatest predicate",
            },
            Self::Method(kind) => match kind {
                MethodKind::Method => "method",
                MethodKind::Constructor => "constructor",
                MethodKind::Lemma => "lemma",
                MethodKind::TwostateLemma => "twostate lemma",
                MethodKind::GreatestLemma => "greatest lemma",
                MethodKind::LeastLemma => "least lemma",
            },
            Self::Lambda => "lambda",
        }
    }
}

/// A source-level receiver for ReadFrameSubset advice. Retain an explicit
/// `this`, while the implicit receiver shares the span of its own field.
fn read_path(e: &TypedExpr) -> Option<String> {
    match &e.kind {
        TypedExprKind::This => Some("this".to_owned()),
        TypedExprKind::Local(_, name) | TypedExprKind::IntLit(name) => Some(name.clone()),
        TypedExprKind::FieldRead {
            receiver, field, ..
        }
        | TypedExprKind::DatatypeDestructor {
            receiver,
            field_name: field,
            ..
        } => {
            if matches!(receiver.kind, TypedExprKind::This) && e.span == receiver.span {
                Some(field.clone())
            } else {
                Some(format!("{}.{field}", read_path(receiver)?))
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            let args = indices.iter().map(read_path).collect::<Option<Vec<_>>>()?;
            Some(format!("{}[{}]", read_path(receiver)?, args.join(", ")))
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let bound =
                |arg: Option<&TypedExpr>| arg.map_or_else(|| Some(String::new()), read_path);
            Some(format!(
                "{}[{}..{}]",
                read_path(receiver)?,
                bound(start.as_deref())?,
                bound(end.as_deref())?
            ))
        }
        TypedExprKind::Let {
            vars,
            rhs,
            body,
            is_such_that: false,
            ..
        } if vars.len() == rhs.len() => {
            let bindings = vars
                .iter()
                .map(|var| format!("{}: {}", var.name, var.ty))
                .collect::<Vec<_>>()
                .join(", ");
            let values = rhs
                .iter()
                .map(read_path)
                .collect::<Option<Vec<_>>>()?
                .join(", ");
            Some(format!("var {bindings} := {values}; {}", read_path(body)?))
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => Some(format!(
            "if {} then {} else {}",
            read_path(cond)?,
            read_path(then_branch)?,
            read_path(else_branch)?
        )),
        TypedExprKind::Binary { op, left, right } => {
            let op = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                _ => return None,
            };
            let operand = |a: &TypedExpr| {
                let value = read_path(a)?;
                Some(if matches!(a.kind, TypedExprKind::Binary { .. }) {
                    format!("({value})")
                } else {
                    value
                })
            };
            Some(format!("{} {op} {}", operand(left)?, operand(right)?))
        }
        _ => None,
    }
}

impl ReadsFrame {
    pub(super) fn of_function<S: BuildHasher + Clone>(
        ctx: &mut LowerCtx<'_>,
        f: &FunctionHir,
        env: &HashMap<LocalId, BoogieExpr, S>,
    ) -> Self {
        let mut frame = if f.reads_star {
            Self::all()
        } else {
            Self::new(ctx, &f.reads, f.enclosing_datatype, env, None)
        };
        frame.scope = Some(ReadScope::Function(f.kind));
        frame
    }

    pub(super) fn of_lambda<S: BuildHasher + Clone>(
        ctx: &mut LowerCtx<'_>,
        reads: &[TypedExpr],
        env: &HashMap<LocalId, BoogieExpr, S>,
        fuel: Option<&BoogieExpr>,
    ) -> Self {
        Self {
            scope: Some(ReadScope::Lambda),
            ..Self::new(ctx, reads, None, env, fuel)
        }
    }

    /// Dafny's ReadFrameSubset uses the original access path and the
    /// innermost frame, including a lambda's own frame, in its advice.
    pub(super) fn access_error(&self, expr: &TypedExpr) -> String {
        let (kind, receiver, field) = match &expr.kind {
            TypedExprKind::FieldRead {
                receiver, field, ..
            } => ("field", receiver, Some(field)),
            TypedExprKind::Index { receiver, .. } => ("array element", receiver, None),
            TypedExprKind::Slice { receiver, .. } => {
                ("the indicated range of array elements", receiver, None)
            }
            _ => unreachable!("field or array access"),
        };
        let message = format!("insufficient reads clause to read {kind}");
        let Some(scope) = self.scope else {
            let what = if field.is_some() {
                "Mutable fields"
            } else {
                "Array elements"
            };
            return format!(
                "{message}; {what} cannot be accessed within certain scopes, such as default values, the right-hand side of constants, or co-recursive calls"
            );
        };
        let Some(object) = read_path(receiver) else {
            return message;
        };
        let lambda = matches!(scope, ReadScope::Lambda);
        let extraction = if lambda
            && self.items.is_empty()
            && self.functions.is_empty()
            && let Some(path) = read_path(expr)
        {
            format!("extracting {path} to a local variable before the lambda expression, or ")
        } else {
            String::new()
        };
        let specific = match field {
            Some(field) if !lambda => format!(" or 'reads {object}`{field}'"),
            _ => String::new(),
        };
        format!(
            "{message}; Consider {extraction}adding 'reads {object}'{specific} in the enclosing {} specification for resolution",
            scope.designator()
        )
    }

    /// The frame of `reads *`. As in Dafny, there are checks, which always hold.
    pub(super) fn all() -> Self {
        Self {
            includes_all: true,
            ..Self::default()
        }
    }

    pub(super) fn new<S: BuildHasher + Clone>(
        ctx: &mut LowerCtx<'_>,
        reads: &[TypedExpr],
        owner: Option<DefId>,
        env: &HashMap<LocalId, BoogieExpr, S>,
        fuel: Option<&BoogieExpr>,
    ) -> Self {
        let mut frame = Self::default();
        for r in reads {
            if let Some(function) = FunctionFrame::new(ctx, r, env, fuel) {
                frame.functions.push(function);
            } else {
                let (value, ty) = lower_frame_expr(ctx, r, env, fuel.cloned());
                frame.items.push(FrameItem {
                    value,
                    ty,
                    field: frame_field(ctx, owner, r),
                });
            }
        }
        frame
    }

    /// The frame of a method, which can also read the objects that it makes.
    pub(super) fn of_method<S: BuildHasher + Clone>(
        ctx: &mut LowerCtx<'_>,
        method: &MethodHir,
        env: &HashMap<LocalId, BoogieExpr, S>,
    ) -> Option<Rc<Self>> {
        let is_checked = ctx.opts.reads_clauses_on_methods && ctx.heap_in_scope;
        if !is_checked || !method.has_explicit_reads {
            return None;
        }
        if method.reads_star {
            return Some(Rc::new(Self::all()));
        }
        let entry_heap = ctx.old_heap.clone();
        let heap = std::mem::replace(&mut ctx.cur_heap, entry_heap.clone());
        let mut frame = Self::new(ctx, &method.reads, method.enclosing_datatype, env, None);
        ctx.cur_heap = heap;
        frame.entry_heap = Some(entry_heap);
        frame.scope = Some(ReadScope::Method(method.kind));
        Some(Rc::new(frame))
    }

    pub(super) fn includes(
        &self,
        ctx: &mut LowerCtx<'_>,
        obj: &BoogieExpr,
        target: FrameTarget<'_>,
    ) -> BoogieExpr {
        if self.includes_all {
            return BoogieExpr::BoolLit(true);
        }
        let mut included = obj_in_items(ctx, obj, &self.items, target);
        for function in &self.functions {
            included = BoogieExpr::or(included, function.includes(ctx, obj));
        }
        if let Some(heap) = &self.entry_heap {
            let is_new = BoogieExpr::not(is_allocated_ref(heap, obj.clone()));
            included = BoogieExpr::or(is_new, included);
        }
        included
    }

    /// Whether all that is in `self`, the frame of a callee, is in the frame of the caller.
    fn is_subset_of(&self, ctx: &mut LowerCtx<'_>, caller: &Self) -> Option<BoogieExpr> {
        let mut checks = Vec::new();
        for item in &self.items {
            let target = item
                .field
                .as_deref()
                .map_or(FrameTarget::WholeObject, FrameTarget::Field);
            if is_collection(&item.ty) {
                let o = BoogieExpr::var("$o");
                let member = obj_in_items(ctx, &o, std::slice::from_ref(item), target);
                let trigger = match &member {
                    BoogieExpr::Binary(BBinOp::Lt, _, count) => count.as_ref().clone(),
                    member => member.clone(),
                };
                checks.push(for_each_object(ctx, caller, member, trigger, target));
            } else {
                let obj = ctx.coerce_to_ref(item.value.clone(), &item.ty);
                let included = caller.includes(ctx, &obj, target);
                checks.push(BoogieExpr::implies(is_readable(ctx, &obj), included));
            }
        }
        for function in &self.functions {
            let member = function.includes(ctx, &BoogieExpr::var("$o"));
            checks.push(for_each_allocated(ctx, caller, member));
        }
        checks.into_iter().reduce(BoogieExpr::and)
    }
}

fn is_collection(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_subset_base(),
        Ty::Set(_) | Ty::ISet(_) | Ty::Seq(_) | Ty::MultiSet(_)
    )
}

/// `obj` is an object of the current heap. Other references have nothing to read.
fn is_readable(ctx: &LowerCtx<'_>, obj: &BoogieExpr) -> BoogieExpr {
    let is_object = BoogieExpr::neq(obj.clone(), BoogieExpr::var("null"));
    if !ctx.heap_in_scope {
        return is_object;
    }
    BoogieExpr::and(is_object, is_allocated_ref(&ctx.cur_heap, obj.clone()))
}

/// Each object `$o` that is a `member` is in the frame of the caller.
fn for_each_object(
    ctx: &mut LowerCtx<'_>,
    caller: &ReadsFrame,
    member: BoogieExpr,
    trigger: BoogieExpr,
    target: FrameTarget<'_>,
) -> BoogieExpr {
    let o = BoogieExpr::var("$o");
    let guard = BoogieExpr::and(member, is_readable(ctx, &o));
    let included = caller.includes(ctx, &o, target);
    BoogieExpr::forall(
        vec![("$o".to_owned(), BoogieSort::Ref)],
        vec![vec![trigger]],
        None,
        BoogieExpr::implies(guard, included),
    )
}

fn for_each_allocated(
    ctx: &mut LowerCtx<'_>,
    caller: &ReadsFrame,
    member: BoogieExpr,
) -> BoogieExpr {
    let alloc = vec![
        ctx.cur_heap.clone(),
        BoogieExpr::var("$o"),
        BoogieExpr::var("alloc"),
    ];
    let trigger = BoogieExpr::app("read", alloc);
    for_each_object(ctx, caller, member, trigger, FrameTarget::WholeObject)
}

/// The check holds by its form alone. An object is always in a frame that names it, as in the call
/// of a function with `reads this` from another one.
pub(super) fn holds_by_form(check: &BoogieExpr) -> bool {
    match check {
        BoogieExpr::BoolLit(value) => *value,
        BoogieExpr::Binary(BBinOp::Eq, a, b) => a == b,
        BoogieExpr::Binary(BBinOp::Implies, _, to) => holds_by_form(to),
        BoogieExpr::Binary(BBinOp::And, a, b) => holds_by_form(a) && holds_by_form(b),
        BoogieExpr::Binary(BBinOp::Or, a, b) => holds_by_form(a) || holds_by_form(b),
        BoogieExpr::Quant {
            is_forall: true,
            body,
            ..
        }
        | BoogieExpr::Let(_, body) => holds_by_form(body),
        _ => false,
    }
}

/// Checks that a callee with the frame `callee`, or with `reads *`, reads only what the current
/// `reads` clause permits.
pub(super) fn check_callee_frame(
    ctx: &mut LowerCtx<'_>,
    span: Span,
    message: &str,
    callee: Option<&ReadsFrame>,
) -> Option<WfItem> {
    let permitted = ctx.cur_reads_frames.clone()?;
    let covered = match callee {
        None => for_each_allocated(ctx, &permitted, BoogieExpr::BoolLit(true)),
        Some(frame) => frame.is_subset_of(ctx, &permitted)?,
    };
    Some(WfItem::Reads(span, message.to_owned(), covered))
}

/// The check of the `reads` clause for a call of the function `callee`.
pub(super) fn check_function_call<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    call: &TypedExpr,
    callee: &FunctionHir,
    env: &HashMap<LocalId, BoogieExpr, S>,
) -> Vec<WfItem> {
    let TypedExprKind::FunctionCall {
        owner_args,
        type_args,
        receiver,
        args,
        ..
    } = &call.kind
    else {
        return Vec::new();
    };
    // As in Dafny, the frame of `reads {}` is so clearly empty that there is no check.
    let is_empty = |frame: &TypedExpr| match &frame.kind {
        TypedExprKind::SetDisplay { elems, .. } | TypedExprKind::MultiSetDisplay(elems) => {
            elems.is_empty()
        }
        _ => false,
    };
    if ctx.cur_reads_frames.is_none() || !callee.reads_star && callee.reads.iter().all(is_empty) {
        return Vec::new();
    }
    let message = "insufficient reads clause to invoke function";
    if callee.reads_star {
        return Vec::from_iter(check_callee_frame(ctx, call.span, message, None));
    }
    let mut callee_env = HashMap::new();
    for (p, a) in callee.params.iter().zip(args) {
        let value = lower_expr(ctx, a, env, None);
        callee_env.insert(p.id, ctx.coerce_to_expected_sort(value, &a.ty, &p.ty));
    }
    let saved = (
        ctx.cur_this.clone(),
        ctx.cur_this_sort.clone(),
        ctx.active_type_param_tags.clone(),
        ctx.active_type_param_tys.clone(),
    );
    if let Some(this) = &callee.this_param {
        if let Some(r) = receiver {
            let value = lower_expr(ctx, r, env, None);
            ctx.cur_this = Some(ctx.coerce_to_expected_sort(value, &r.ty, &this.ty));
            ctx.cur_this_sort = Some(ctx.sort_of_ty(&this.ty));
        }
        callee_env.extend(ctx.cur_this.clone().map(|value| (this.id, value)));
    }
    let owner_tags = ctx.owner_tag_args(callee.enclosing_datatype, callee.is_static, owner_args);
    let type_tags: Vec<BoogieExpr> = type_args.iter().map(|ty| ctx.type_tag_expr(ty)).collect();
    ctx.bind_owner_tags(callee.enclosing_datatype, owner_tags);
    for ((tp, ty), tag) in callee.type_params.iter().zip(type_args).zip(type_tags) {
        ctx.active_type_param_tags.insert(tp.id, tag);
        ctx.active_type_param_tys.insert(tp.id, ty.clone());
    }
    // A function of type `-->` or `->` reads nothing.
    let reads: Vec<TypedExpr> = (callee.reads.iter())
        .filter(|r| !read_function(r).is_some_and(|f| reads_nothing(callee, args, f)))
        .cloned()
        .collect();
    let mut items = Vec::new();
    for (p, a) in callee.params.iter().zip(args) {
        if !reads.is_empty()
            && is_function_without_reads(&a.ty)
            && let Ty::Arrow { params, .. } = a.ty.unwrap_subset_base()
            && let Some(value) = callee_env.get(&p.id)
        {
            let function = FunctionFrame {
                heap: ctx.cur_heap.clone(),
                value: value.clone(),
                arity: params.len(),
                result: None,
            };
            items.push(WfItem::Assume(function.has_no_reads(ctx)));
        }
    }
    let owner = callee.enclosing_datatype;
    let frame = ReadsFrame::new(ctx, &reads, owner, &callee_env, None);
    (
        ctx.cur_this,
        ctx.cur_this_sort,
        ctx.active_type_param_tags,
        ctx.active_type_param_tys,
    ) = saved;
    items.extend(check_callee_frame(ctx, call.span, message, Some(&frame)));
    items
}

/// A function of type `-->` or `->`.
fn is_function_without_reads(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_subset_base(),
        Ty::Arrow { kind, .. } if !matches!(kind, bayleaf_syntax::ArrowKind::Total)
    )
}

/// The parameter `function` of `callee` has an argument with a type that does not read.
fn reads_nothing(callee: &FunctionHir, args: &[TypedExpr], function: &TypedExpr) -> bool {
    let TypedExprKind::Local(id, _) = &function.kind else {
        return false;
    };
    (callee.params.iter().zip(args)).any(|(p, a)| p.id == *id && is_function_without_reads(&a.ty))
}
