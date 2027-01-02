mod big_int;
pub mod can_call;
pub mod coinduction;
pub mod decls;
pub mod expr;
mod goals;
mod ground_integer;
mod instance;
mod intervals;
pub mod lambda_canon;
mod loop_measure;
mod param_dt;
mod reads;
mod sequence_instances;
pub mod stmt;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_resolve::datatypes::{DatatypeRules, DefaultValue, DefaultValues, has_default};
use bayleaf_resolve::{
    ClassHir, DatatypeHir, DefId, FunctionHir, LocalId, MethodHir, NewtypeHir, REVEAL_ALL,
    REVEAL_SCOPE_END, REVEAL_SCOPE_START, SubsetTypeHir, TraitHir, Ty, TypeParamHir, TypedExpr,
    TypedExprKind, TypedStmtKind,
};
use bayleaf_rewrite::RewrittenProgram;

use crate::ir::ast::{
    AssertMeta, BBinOp, BoogieCmd, BoogieDecl, BoogieExpr, BoogieProc, BoogieProgram, BoogieSort,
    RevealCmd,
};
use crate::ir::prelude::{build_core_theory, preprocess_prelude};
use crate::ir::proof_dep::{ProofDep, ProofDepKind};

/// Width at which numeric terms need the robust arithmetic solver, including
/// room for products of several terms. See the wide-arithmetic reproducer in KNOWN_BUGS.md.
pub const WIDE_NUMERAL_DIGITS: usize = 128;

/// The tag of a type parameter or an abstract type, which can be equal to any other type.
const UNKNOWN_TYPE: &str = "$UnknownType";

pub type LambdaCaptureKey = lambda_canon::LambdaCanonKey;
pub type CompCaptureKey = lambda_canon::CompCanonKey;
pub type SeqGenCaptureKey = (Span, Vec<LocalId>, bool, bool, bool);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SeqLitKey {
    Bool(bool),
    Int(String),
    Real(String),
    Bv(String, u32),
    Char(u32),
    Str(Vec<u32>),
    NullaryCtor(String),
}

/// Key for deduplicating `LetST_*` Skolem witness declarations per `var x :| P` node.
pub type LetStKey = (Vec<LocalId>, Vec<(String, BoogieSort)>, Vec<BoogieSort>);

/// The first number for the checks of parts, after those of all other checks.
const PART_IDS: usize = 1 << 30;

#[allow(clippy::struct_excessive_bools)]
pub struct LowerCtx<'a> {
    pub prog: &'a RewrittenProgram,
    pub opts: &'a DafnyOptions,
    pub decls: Vec<BoogieDecl>,
    pub core_decl_count: usize,
    pub procs: Vec<BoogieProc>,
    pub datatypes_by_id: HashMap<DefId, &'a DatatypeHir>,
    datatype_rules: DatatypeRules,
    pub subsets_by_id: HashMap<DefId, &'a SubsetTypeHir>,
    pub newtypes_by_id: HashMap<DefId, &'a NewtypeHir>,
    pub functions_by_id: HashMap<DefId, &'a FunctionHir>,
    pub methods_by_id: HashMap<DefId, &'a MethodHir>,
    pub classes_by_id: HashMap<DefId, &'a ClassHir>,
    pub traits_by_id: HashMap<DefId, &'a TraitHir>,
    pub heap_funcs: HashSet<DefId>,
    pub heap_methods: HashSet<DefId>,
    pub auto_reveal_opacity: bool,
    pub consts_by_id: HashMap<DefId, &'a bayleaf_resolve::ConstHir>,
    pub bodyless_loops: &'a HashMap<Span, bayleaf_resolve::LoopFrame>,
    pub cur_heap: BoogieExpr,
    pub old_heap: BoogieExpr,
    pub cur_this: Option<BoogieExpr>,
    pub cur_this_sort: Option<BoogieSort>,
    pub extra_fields: BTreeSet<String>,
    pub label_heaps: HashMap<String, String>,
    pub tuple_arities: BTreeSet<usize>,
    pub bv_widths: BTreeSet<u32>,
    pub apply_arities: BTreeSet<usize>,
    pub requires_arities: BTreeSet<usize>,
    /// Arrows whose type checks use Apply or Requires.
    partial_arrow_arities: std::cell::RefCell<BTreeSet<usize>>,
    /// The widths of the bit-vectors that are converted to a number.
    nat_from_bv_widths: std::cell::RefCell<BTreeSet<u32>>,
    /// Arrows that need heap-indexed selectors in the facts for their type.
    reading_arrow_arities: std::cell::RefCell<BTreeSet<usize>>,
    /// The arrow types with a number in [`HAS_FUNCTION_TYPE`], and those that an obligation wants.
    function_types: std::cell::RefCell<Vec<Ty>>,
    wanted_function_types: std::cell::RefCell<std::collections::BTreeSet<i64>>,
    /// The name of each value of a declared function, with the number of its type.
    handle_types: Vec<(String, i64)>,
    uses_lambda_facts: std::cell::Cell<bool>,
    pub reads_arities: BTreeSet<usize>,
    /// Handle constructors emitted for first-class `f.reads` and `f.requires`.
    member_handles: BTreeSet<String>,
    pub(crate) cur_reads_frames: Option<Rc<reads::ReadsFrame>>,
    pub cur_reads_star_star: bool,
    /// In the postcondition of a function with a body, where Dafny does not check `reads`.
    pub skips_reads_checks: bool,
    pub can_call: can_call::CanCallSymbols,
    pub lambda_handles: HashMap<LambdaCaptureKey, String>,
    pub(crate) comp_handles: HashMap<CompCaptureKey, String>,
    pub fn_handles: HashMap<(DefId, String, bool), String>,
    pub seq_gen_handles: HashMap<SeqGenCaptureKey, String>,
    pub let_st_handles: HashMap<LetStKey, Vec<String>>,
    pub string_lits: HashMap<Vec<u32>, String>,
    pub seq_lits: HashMap<Vec<SeqLitKey>, String>,
    pub string_lit_id_fn_emitted: bool,
    pub seq_create_emitted: bool,
    pub is_alloc_box_emitted: bool,
    pub instantiated_dt_is: HashMap<(DefId, String), String>,
    pub instantiated_dt_specs: Vec<(DefId, Vec<Ty>, String)>,
    /// The member whose procedure is lowered, if its calls can need a termination check.
    pub caller: Option<std::rc::Rc<stmt::CallerMeasure>>,
    /// While checking a postcondition, an exact self-call denotes the arbitrary result local.
    pub checking_result: Option<(DefId, LocalId)>,
    pub def_rec_scc: Option<(Option<usize>, DefId)>,
    pub prefix_pred_ctx: Option<(Option<usize>, DefId, BoogieExpr)>,
    pub focal_body_preds: Option<(HashSet<DefId>, BoogieExpr)>,
    pub lit_unroll_scc: Option<(Option<usize>, DefId)>,
    pub lit_unroll_all_rec: bool,
    pub in_codatatype_ctor: bool,
    pub heap_in_scope: bool,
    pub in_ghost_wf: bool,
    /// The declaration has a `hide` statement: as in Dafny, no predicate is inlined there.
    pub contains_hide: bool,
    /// The method currently being translated. Declaration axioms and
    /// function definitions must never use method-local reductions.
    active_method: Option<DefId>,
    /// See [`BoogieProc::has_call`].
    pub has_call: bool,
    /// The definite-assignment trackers of the fields, in the first division of a constructor.
    pub(super) ctor_defass_fields: BTreeMap<String, String>,
    /// The types of these fields, which hold after the checks of the trackers.
    pub(super) ctor_type_facts: Vec<BoogieExpr>,
    /// A ghost method, loop or `modify` statement of the program can change the heap.
    pub(super) has_ghost_frames: bool,
    pub in_old_wf: bool,
    /// The next expression is a precondition or a part of one that Dafny also assumes. See
    /// [`expr::wf_precondition`].
    pub(super) in_precondition: bool,
    pub alloc_datatypes: HashSet<DefId>,
    pub type_tags: std::cell::RefCell<HashMap<String, i64>>,
    pub type_ctor_decls: std::cell::RefCell<BTreeMap<String, usize>>,
    /// Traits whose predicate occurs in the lowered program.
    tested_traits: std::cell::RefCell<BTreeSet<DefId>>,
    /// Tag-parameterized datatype predicates emitted for fixed generic parameters.
    param_dt_preds: std::cell::RefCell<BTreeMap<(DefId, String), param_dt::ParamDtSpec>>,
    /// Set while a type test is lowered: a part that cannot be expressed is then unprovable.
    strict_type_tests: std::cell::Cell<bool>,
    /// Type parameters with one fixed value in the current procedure.
    constant_type_params: HashSet<u32>,
    pub active_type_param_tags: HashMap<u32, BoogieExpr>,
    pub active_type_param_tys: HashMap<u32, Ty>,
    /// Whether lowering a precondition instantiated a quantified variable's domain.
    instantiated_binder: bool,
    /// The procedures that assume a value for [`CTOR_THIS`]; it is null in all others.
    pub(super) ctor_this_procs: HashSet<String>,
    /// Class and trait type parameters, with the declaring type and the position in its list.
    class_type_params: HashMap<u32, (DefId, usize)>,
    /// Set while the tag of an owner type argument is lowered; see [`Self::owner_tag_expr`].
    class_tags_from_this: std::cell::Cell<bool>,
    /// The `$TyArgOf` functions in use, with the declaring type and the position of the parameter.
    ty_arg_fns: std::cell::RefCell<BTreeMap<String, (DefId, usize)>>,
    /// A static function or const of a generic class or trait takes tag parameters. Only then the
    /// type arguments that an object has for a trait are of interest.
    has_owner_tags: bool,
    pub no_ref_type_params: HashSet<u32>,
    pub no_ref_opaques: HashSet<DefId>,
    type_param_defaults: HashMap<u32, DefaultValue>,
    opaque_defaults: HashMap<DefId, DefaultValue>,
    pub induction_mode: Option<u8>,
    /// Set only by [`translate_for_reachability`].
    pub reachability: Option<ReachabilityLowering>,
    pub has_extreme_predicates: bool,
    /// Whether unsat-core proof dependency tracking is active for this lowering.
    pub track_proof_deps: bool,
    pub in_call_by_block: bool,
    pub proof_deps: Vec<ProofDep>,
    pub cur_proc_deps: Vec<String>,
    next_proof_dep_id: usize,
    next_assert_id: usize,
    /// Numbers the names for the parts of conditions. A name can change the time of a proof, so the
    /// other names must not depend on the parts.
    next_part_id: usize,
    next_tmp_id: usize,
}

fn datatype_exhaustiveness(dt: &DatatypeHir, value: &BoogieExpr) -> BoogieExpr {
    let typed = BoogieExpr::app(format!("$Is_{}", dt.boogie_name), vec![value.clone()]);
    let mut cases = BoogieExpr::BoolLit(false);
    for ctor in &dt.ctors {
        let disc = format!("is#{}.{}", dt.boogie_name, ctor.name);
        cases = BoogieExpr::or(cases, BoogieExpr::app(disc, vec![value.clone()]));
    }
    BoogieExpr::implies(typed, cases)
}

pub(super) fn dt_destructor_name(dt: &DatatypeHir, field_name: &str) -> String {
    if dt.ctors.iter().any(|c| c.name == field_name) {
        format!("{}.dest#{field_name}", dt.boogie_name)
    } else {
        format!("{}.{field_name}", dt.boogie_name)
    }
}

/// Left-folds `parts` with `&&`; `true` when empty.
pub(super) fn conjunction(parts: impl IntoIterator<Item = BoogieExpr>) -> BoogieExpr {
    parts
        .into_iter()
        .reduce(BoogieExpr::and)
        .unwrap_or(BoogieExpr::BoolLit(true))
}

/// Appends `next` to an optional conjunction.
pub(super) fn conjoin(acc: &mut Option<BoogieExpr>, next: BoogieExpr) {
    *acc = Some(match acc.take() {
        None => next,
        Some(prev) => BoogieExpr::and(prev, next),
    });
}

/// `Unbox_Bool(read(heap, r, alloc))`
pub(super) fn read_alloc(heap: BoogieExpr, r: BoogieExpr) -> BoogieExpr {
    BoogieExpr::app(
        "Unbox_Bool",
        vec![BoogieExpr::app(
            "read",
            vec![heap, r, BoogieExpr::var("alloc")],
        )],
    )
}

/// `r == null || read(heap, r, alloc)`
pub(super) fn ref_is_alloc_expr(heap: &BoogieExpr, r: BoogieExpr) -> BoogieExpr {
    BoogieExpr::or(
        BoogieExpr::eq(r.clone(), BoogieExpr::var("null")),
        read_alloc(heap.clone(), r),
    )
}

/// `forall h, k, x :: $HeapSucc(h, k) && F(h, x) ==> F(k, x)`
pub(super) fn heap_monotonic_axiom(
    fn_name: &str,
    binder: &str,
    sort: BoogieSort,
    uses: Vec<String>,
) -> BoogieDecl {
    let h = BoogieExpr::var("h");
    let k = BoogieExpr::var("k");
    let x = BoogieExpr::var(binder);
    let heap_succ = BoogieExpr::app("$HeapSucc", vec![h.clone(), k.clone()]);
    let at_h = BoogieExpr::app(fn_name, vec![h, x.clone()]);
    let at_k = BoogieExpr::app(fn_name, vec![k, x]);
    BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("k".to_owned(), BoogieSort::Heap),
                (binder.to_owned(), sort),
            ],
            vec![vec![heap_succ.clone(), at_h.clone()]],
            None,
            BoogieExpr::implies(BoogieExpr::and(heap_succ, at_h), at_k),
        ),
        uses,
    }
}

/// What a call must know about the type of one argument.
pub(super) struct ArgumentConstraint {
    /// The type of the parameter for this call.
    pub(super) ty: Ty,
    pub(super) constraint: BoogieExpr,
    /// All values of the static type of the argument satisfy the constraint. As in Dafny, there is
    /// then no obligation; the constraint is only a fact for the proofs after the call.
    pub(super) is_known: bool,
}

const fn arrow_freedom(kind: bayleaf_syntax::ArrowKind) -> u8 {
    match kind {
        bayleaf_syntax::ArrowKind::Pure => 0,
        bayleaf_syntax::ArrowKind::Partial => 1,
        bayleaf_syntax::ArrowKind::Total => 2,
    }
}

/// A function of the arrow type `src` accepts each argument that the arrow type `dst` allows.
fn accepts_arguments(src: &Ty, dst: &Ty) -> bool {
    match (unwrap_ghost_ty(src), unwrap_ghost_ty(dst)) {
        (Ty::Arrow { params: own, .. }, Ty::Arrow { params: wanted, .. }) => {
            (wanted.iter().zip(own)).all(|(wanted, own)| is_value_subtype(wanted, own))
        }
        _ => true,
    }
}

/// Whether a function has a type `->`, `-->` or `~>` because of its declaration.
const HAS_FUNCTION_TYPE: &str = "$HasFunctionType";

/// Whether a function is a lambda expression. The second argument is the number of the wanted type,
/// so that an obligation that fails does not prove the next one.
const IS_LAMBDA: &str = "$IsLambda";

/// `src` is an arrow type that allows more preconditions or more `reads` than the arrow type `dst`,
/// or that accepts fewer arguments.
fn narrows_arrow(src: &Ty, dst: &Ty) -> bool {
    if let (Some(src), Some(dst)) = (element_type(src), element_type(dst)) {
        return narrows_arrow(src, dst);
    }
    if let (Ty::Map(_, src), Ty::Map(_, dst)) = (src, dst) {
        return narrows_arrow(src, dst);
    }
    let arrow = |ty: &Ty| match unwrap_ghost_ty(ty) {
        Ty::Arrow { kind, .. } => Some(arrow_freedom(*kind)),
        _ => None,
    };
    let (Some(from), Some(to)) = (arrow(src), arrow(dst)) else {
        return false;
    };
    from > to || !accepts_arguments(src, dst)
}

/// `ty` has an arrow type inside, such as `map<int, int -> int>`.
fn has_inner_arrow(ty: &Ty) -> bool {
    let mut found = false;
    ty.for_each_child(&mut |child| {
        found = found || matches!(child, Ty::Arrow { .. }) || has_inner_arrow(child);
    });
    found
}

const fn is_partial_arrow(ty: &Ty) -> bool {
    matches!(ty, Ty::Arrow { kind, .. } if !matches!(kind, bayleaf_syntax::ArrowKind::Pure))
}

/// Each value of type `a` is a value of type `b`: the types are equal, or `b` is a base type of the
/// subset type `a`, also for the elements of a sequence or a set. The kind of an arrow type (`->`,
/// `-->`, `~>`) is not part of the comparison: see [`narrows_arrow`]. A function that accepts more
/// arguments, or that has fewer results, is also a value of the arrow type.
fn is_value_subtype(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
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
                && p1.iter().zip(p2).all(|(a, b)| is_value_subtype(b, a))
                && is_value_subtype(r1, r2)
        }
        (Ty::Seq(a), Ty::Seq(b)) | (Ty::Set(a), Ty::Set(b)) => is_value_subtype(a, b),
        (Ty::Nat, Ty::Int) => true,
        // A signature can have a newtype whose base type is not final yet.
        (Ty::Newtype { id: a, .. }, Ty::Newtype { id: b, .. }) => a == b,
        _ if a == b => true,
        (Ty::Subset { base, .. }, _) => is_value_subtype(base, b),
        _ => false,
    }
}

/// As [`LowerCtx::has_checked_type`], but `e` is a function. There is no check of the arrow types in the type
/// arguments of a datatype, a class or a tuple, so the part of such a value is not in this list. The
/// text for a lambda expression has all that is known about it.
fn has_checked_arrow_type(e: &TypedExpr) -> bool {
    let has_no_arguments = |receiver: &TypedExpr| {
        matches!(
            unwrap_ghost_ty(&receiver.ty),
            Ty::Datatype { args, .. } | Ty::Class { args, .. } | Ty::Trait { args, .. }
                if args.is_empty()
        )
    };
    match &e.kind {
        TypedExprKind::Local(..)
        | TypedExprKind::ConstRef(..)
        | TypedExprKind::FunctionCall { .. } => true,
        TypedExprKind::FieldRead { receiver, .. }
        | TypedExprKind::DatatypeDestructor { receiver, .. } => has_no_arguments(receiver),
        TypedExprKind::Index { receiver, .. } => {
            matches!(
                receiver.ty.unwrap_subset_base(),
                Ty::Seq(_) | Ty::Map(..) | Ty::Array { .. }
            ) && has_checked_arrow_type(receiver)
        }
        TypedExprKind::Let { body, .. } | TypedExprKind::StmtExpr { expr: body, .. } => {
            body.ty == e.ty && has_checked_arrow_type(body)
        }
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => has_checked_arrow_type(then_branch) && has_checked_arrow_type(else_branch),
        TypedExprKind::Match { cases, .. } => {
            !cases.is_empty() && cases.iter().all(|c| has_checked_arrow_type(&c.body))
        }
        _ => false,
    }
}

fn element_type(ty: &Ty) -> Option<&Ty> {
    match ty {
        Ty::Set(elem) | Ty::ISet(elem) | Ty::MultiSet(elem) | Ty::Seq(elem) => Some(elem),
        _ => None,
    }
}

/// Each element of a collection satisfies `fits`. The solver uses the class of an element only if the
/// proof has the class of that element already. If not, each element would add a term for it.
fn each_element(
    var: &(String, BoogieSort),
    term: &BoogieExpr,
    range: &BoogieExpr,
    fits: BoogieExpr,
) -> BoogieExpr {
    let fact = |trigger: Vec<BoogieExpr>, weight: Option<i32>, body: BoogieExpr| {
        let body = BoogieExpr::implies(range.clone(), body);
        BoogieExpr::forall(vec![var.clone()], vec![trigger], weight, body)
    };
    let class_of = |e: &BoogieExpr| match e {
        BoogieExpr::Binary(BBinOp::Eq, class, _) if matches!(&**class, BoogieExpr::App(name, _) if name == "dtype") => {
            Some((**class).clone())
        }
        _ => None,
    };
    match &fits {
        BoogieExpr::Binary(BBinOp::And, non_null, class) => {
            if let Some(trigger) = class_of(class) {
                return BoogieExpr::and(
                    fact(vec![term.clone()], None, (**non_null).clone()),
                    fact(vec![term.clone(), trigger], Some(10), (**class).clone()),
                );
            }
        }
        BoogieExpr::Binary(BBinOp::Implies, _, class) => {
            if let Some(trigger) = class_of(class) {
                return fact(vec![term.clone(), trigger], Some(10), fits);
            }
        }
        _ => {}
    }
    fact(vec![term.clone()], None, fits)
}

/// Substitution pairing each declared type parameter with its argument.
pub(super) fn type_param_mapping(params: &[TypeParamHir], args: &[Ty]) -> Vec<(u32, Ty)> {
    params
        .iter()
        .map(|tp| tp.id)
        .zip(args.iter().cloned())
        .collect()
}

#[must_use]
pub fn default_related_message(kind: &str, message: &str) -> &'static str {
    match kind {
        "postcondition violation" => "this is the postcondition that could not be proved",
        "precondition violation" if !message.starts_with("function precondition") => {
            "this is the precondition that could not be proved"
        }
        "yield-ensures violation" | "yield ensures violation" => {
            "this is the yield ensures that could not be proved"
        }
        "decreases violation" | "termination" | "termination violation" => {
            "this decreases clause was not satisfied"
        }
        _ => "this proposition could not be proved",
    }
}

/// The object that the current constructor makes. The heap has it as allocated from the start, but
/// its consts get their values at `new;`: only then can they refer to newer objects. The
/// allocation axioms of the consts thus leave this object out.
pub(super) const CTOR_THIS: &str = "$CtorThis";

/// True if `c` is a member of the values of its declaring type.
pub(super) const fn const_has_receiver(c: &bayleaf_resolve::ConstHir) -> bool {
    !c.is_static && c.enclosing_type.is_some()
}

fn ty_mentions_param(ty: &Ty, param: u32) -> bool {
    let probe = [(param, Ty::Error)];
    ty.substitute_params(&probe) != *ty
}

pub(super) fn const_boogie_name(c: &bayleaf_resolve::hir::ConstHir) -> String {
    if const_has_receiver(c) {
        format!("{}#const", c.boogie_name)
    } else {
        c.boogie_name.clone()
    }
}

fn collect_type_param_flags(
    prog: &bayleaf_resolve::ResolvedProgram,
) -> (HashSet<u32>, HashMap<u32, DefaultValue>) {
    let mut no_ref = HashSet::new();
    let mut defaults = HashMap::new();
    for tp in prog
        .datatypes
        .iter()
        .flat_map(|d| &d.type_params)
        .chain(prog.subsets.iter().flat_map(|s| &s.type_params))
        .chain(prog.newtypes.iter().flat_map(|n| &n.type_params))
        .chain(prog.opaques.iter().flat_map(|o| &o.type_params))
        .chain(prog.classes.iter().flat_map(|c| &c.type_params))
        .chain(prog.traits.iter().flat_map(|t| &t.type_params))
        .chain(prog.functions.iter().flat_map(|f| &f.type_params))
        .chain(prog.methods.iter().flat_map(|m| &m.type_params))
    {
        if tp.is_no_ref {
            no_ref.insert(tp.id);
        }
        defaults.insert(tp.id, declared_default(tp.is_auto_init, tp.is_nonempty));
    }
    (no_ref, defaults)
}

const fn declared_default(is_auto_init: bool, is_nonempty: bool) -> DefaultValue {
    match (is_auto_init, is_nonempty) {
        (true, _) => DefaultValue::Compiled,
        (_, true) => DefaultValue::Ghost,
        _ => DefaultValue::None,
    }
}

impl DefaultValues for LowerCtx<'_> {
    fn rules(&self) -> &DatatypeRules {
        &self.datatype_rules
    }

    fn datatype(&self, id: DefId) -> Option<&DatatypeHir> {
        self.datatypes_by_id.get(&id).copied()
    }

    fn declared(&self, ty: &Ty) -> DefaultValue {
        let ghost_witnesses = &self.prog.program.ghost_witnesses;
        let witness = match ty {
            Ty::Newtype { id, .. } | Ty::Subset { id, .. } if ghost_witnesses.contains(id) => {
                return DefaultValue::Ghost;
            }
            Ty::TypeParam { id, .. } => {
                let default = self.type_param_defaults.get(id).copied();
                return default.unwrap_or(DefaultValue::None);
            }
            Ty::Opaque { id, .. } => {
                let default = self.opaque_defaults.get(id).copied();
                return default.unwrap_or(DefaultValue::None);
            }
            Ty::Newtype { id, .. } => self.newtypes_by_id.get(id).map(|nt| &nt.witness),
            Ty::Subset { id, .. } => self.subsets_by_id.get(id).map(|s| &s.witness),
            _ => return DefaultValue::None,
        };
        match witness {
            Some(bayleaf_resolve::TypedWitness::Star) => DefaultValue::None,
            Some(bayleaf_resolve::TypedWitness::Ghost(_)) => DefaultValue::Ghost,
            _ => DefaultValue::Compiled,
        }
    }
}

/// Maps each type parameter of a class or trait to its declaring type and its index there.
fn collect_class_type_params(
    program: &bayleaf_resolve::ResolvedProgram,
) -> HashMap<u32, (DefId, usize)> {
    program
        .classes
        .iter()
        .map(|c| (c.id, &c.type_params))
        .chain(program.traits.iter().map(|t| (t.id, &t.type_params)))
        .flat_map(|(id, tps)| tps.iter().enumerate().map(move |(i, tp)| (tp.id, (id, i))))
        .collect()
}

fn has_static_member_of_generic_owner(program: &bayleaf_resolve::ResolvedProgram) -> bool {
    let classes = program.classes.iter().map(|c| (c.id, &c.type_params));
    let traits = program.traits.iter().map(|t| (t.id, &t.type_params));
    let generic: HashSet<DefId> = classes
        .chain(traits)
        .filter(|(_, tps)| !tps.is_empty())
        .map(|(id, _)| id)
        .collect();
    let functions = program
        .functions
        .iter()
        .map(|f| (f.is_static, f.enclosing_datatype));
    let consts = program
        .consts
        .iter()
        .map(|c| (c.is_static, c.enclosing_type));
    functions
        .chain(consts)
        .any(|(is_static, owner)| is_static && owner.is_some_and(|o| generic.contains(&o)))
}

fn can_call_symbols(functions: &[FunctionHir]) -> can_call::CanCallSymbols {
    let mut symbols = can_call::CanCallSymbols::default();
    for f in functions {
        let can_call = format!("{}#canCall", f.boogie_name);
        if matches!(
            f.kind,
            bayleaf_syntax::FunctionKind::GreatestPredicate
                | bayleaf_syntax::FunctionKind::LeastPredicate
        ) {
            symbols.insert(&format!("{}#", f.boogie_name), can_call.clone(), 2);
        }
        symbols.insert(&f.boogie_name, can_call, usize::from(f.is_recursive));
    }
    symbols
}

static CORE_THEORY_UNICODE: std::sync::OnceLock<Vec<BoogieDecl>> = std::sync::OnceLock::new();
static CORE_THEORY_ASCII: std::sync::OnceLock<Vec<BoogieDecl>> = std::sync::OnceLock::new();

fn cached_core_theory(unicode_char: bool) -> Vec<BoogieDecl> {
    if unicode_char {
        CORE_THEORY_UNICODE
            .get_or_init(|| build_core_theory(true))
            .clone()
    } else {
        CORE_THEORY_ASCII
            .get_or_init(|| build_core_theory(false))
            .clone()
    }
}

impl<'a> LowerCtx<'a> {
    /// Whether `id` in `file_id` is suppressed by another member with `@VerifyOnly` / `{:only}`
    /// in the same file.
    pub(super) fn is_suppressed_by_verify_only(
        &self,
        file_id: bayleaf_core::FileId,
        id: DefId,
    ) -> bool {
        self.prog
            .program
            .verify_only_files
            .contains(&file_id.source())
            && !self.prog.program.verify_only_defs.contains(&id)
    }

    #[must_use]
    #[allow(clippy::too_many_lines)]
    pub fn new(prog: &'a RewrittenProgram, opts: &'a DafnyOptions) -> Self {
        let datatypes_by_id = prog.program.datatypes.iter().map(|d| (d.id, d)).collect();
        let subsets_by_id: HashMap<DefId, &SubsetTypeHir> =
            prog.program.subsets.iter().map(|s| (s.id, s)).collect();
        let datatype_rules = DatatypeRules::new(&prog.program, opts.general_traits, |id| {
            subsets_by_id
                .get(&id)
                .is_some_and(|s| s.witness.expr().is_some())
        });
        let newtypes_by_id = prog.program.newtypes.iter().map(|n| (n.id, n)).collect();
        let functions_by_id = prog.program.functions.iter().map(|f| (f.id, f)).collect();
        let methods_by_id = prog.program.methods.iter().map(|m| (m.id, m)).collect();
        let classes_by_id = prog.program.classes.iter().map(|c| (c.id, c)).collect();
        let traits_by_id = prog.program.traits.iter().map(|t| (t.id, t)).collect();
        let (no_ref_type_params, type_param_defaults) = collect_type_param_flags(&prog.program);
        let characteristics = &prog.program.type_characteristics;
        let no_ref_opaques = prog.program.opaques.iter();
        let no_ref_opaques = no_ref_opaques
            .filter(|o| o.is_no_ref)
            .map(|o| o.id)
            .chain(
                characteristics
                    .iter()
                    .filter(|(_, c)| c.is_no_ref)
                    .map(|(id, _)| *id),
            )
            .collect();
        let opaques = prog.program.opaques.iter();
        let opaque_defaults = opaques
            .map(|o| (o.id, declared_default(o.is_auto_init, o.is_nonempty)))
            .chain(
                characteristics
                    .iter()
                    .map(|(id, c)| (*id, declared_default(c.is_auto_init, c.is_nonempty))),
            )
            .collect();

        let has_extreme_predicates = prog.program.functions.iter().any(|f| {
            matches!(
                f.kind,
                bayleaf_syntax::FunctionKind::GreatestPredicate
                    | bayleaf_syntax::FunctionKind::LeastPredicate
            )
        });

        let decls = cached_core_theory(opts.unicode_char);
        let core_decl_count = decls.len();

        Self {
            prog,
            opts,
            decls,
            core_decl_count,
            procs: Vec::new(),
            datatypes_by_id,
            datatype_rules,
            subsets_by_id,
            newtypes_by_id,
            functions_by_id,
            methods_by_id,
            classes_by_id,
            traits_by_id,
            heap_funcs: HashSet::new(),
            heap_methods: HashSet::new(),
            auto_reveal_opacity: opts.default_function_opacity.as_deref()
                == Some("AutoRevealDependencies"),
            consts_by_id: prog.program.consts.iter().map(|c| (c.id, c)).collect(),
            bodyless_loops: &prog.program.bodyless_loops,
            cur_heap: BoogieExpr::var("$Heap"),
            old_heap: BoogieExpr::var("$Heap_old"),
            cur_this: None,
            cur_this_sort: None,
            extra_fields: BTreeSet::new(),
            label_heaps: HashMap::new(),
            tuple_arities: BTreeSet::new(),
            bv_widths: BTreeSet::new(),
            apply_arities: (0..=6).collect(),
            requires_arities: BTreeSet::new(),
            partial_arrow_arities: std::cell::RefCell::default(),
            nat_from_bv_widths: std::cell::RefCell::default(),
            reading_arrow_arities: std::cell::RefCell::default(),
            function_types: std::cell::RefCell::default(),
            wanted_function_types: std::cell::RefCell::default(),
            handle_types: Vec::new(),
            uses_lambda_facts: std::cell::Cell::new(false),
            reads_arities: BTreeSet::new(),
            member_handles: BTreeSet::new(),
            cur_reads_frames: None,
            cur_reads_star_star: false,
            skips_reads_checks: false,
            can_call: can_call_symbols(&prog.program.functions),
            lambda_handles: HashMap::new(),
            comp_handles: HashMap::new(),
            fn_handles: HashMap::new(),
            seq_gen_handles: HashMap::new(),
            let_st_handles: HashMap::new(),
            string_lits: HashMap::new(),
            seq_lits: HashMap::new(),
            string_lit_id_fn_emitted: false,
            seq_create_emitted: false,
            is_alloc_box_emitted: false,
            instantiated_dt_is: HashMap::new(),
            instantiated_dt_specs: Vec::new(),
            caller: None,
            checking_result: None,
            def_rec_scc: None,
            prefix_pred_ctx: None,
            focal_body_preds: None,
            lit_unroll_scc: None,
            lit_unroll_all_rec: false,
            in_codatatype_ctor: false,
            heap_in_scope: false,
            in_ghost_wf: false,
            contains_hide: false,
            active_method: None,
            has_call: false,
            ctor_defass_fields: BTreeMap::new(),
            ctor_type_facts: Vec::new(),
            has_ghost_frames: !prog.program.ghost_frames.is_empty()
                || prog
                    .program
                    .methods
                    .iter()
                    .any(|m| m.is_ghost && !m.modifies.is_empty()),
            in_old_wf: false,
            in_precondition: false,
            alloc_datatypes: HashSet::new(),
            type_tags: std::cell::RefCell::new(HashMap::new()),
            type_ctor_decls: std::cell::RefCell::new(BTreeMap::new()),
            tested_traits: std::cell::RefCell::default(),
            param_dt_preds: std::cell::RefCell::default(),
            strict_type_tests: std::cell::Cell::new(false),
            constant_type_params: HashSet::new(),
            active_type_param_tags: HashMap::new(),
            active_type_param_tys: HashMap::new(),
            instantiated_binder: false,
            ctor_this_procs: HashSet::new(),
            class_type_params: collect_class_type_params(&prog.program),
            class_tags_from_this: std::cell::Cell::new(false),
            ty_arg_fns: std::cell::RefCell::new(BTreeMap::new()),
            has_owner_tags: has_static_member_of_generic_owner(&prog.program),
            no_ref_type_params,
            no_ref_opaques,
            type_param_defaults,
            opaque_defaults,
            induction_mode: opts.induction_mode,
            reachability: None,
            has_extreme_predicates,
            track_proof_deps: opts.needs_unsat_cores(),
            in_call_by_block: false,
            proof_deps: Vec::new(),
            cur_proc_deps: Vec::new(),
            next_proof_dep_id: 0,
            next_assert_id: 0,
            next_part_id: 0,
            next_tmp_id: 0,
        }
    }

    /// Allocate a proof-dependency tracking ID (`idN`). Returns an empty string if tracking is off.
    pub fn alloc_proof_dep(&mut self, span: Span, kind: ProofDepKind, add_to_proc: bool) -> String {
        if !self.track_proof_deps {
            return String::new();
        }
        let id = format!("id{}", self.next_proof_dep_id);
        self.next_proof_dep_id += 1;
        if add_to_proc {
            self.cur_proc_deps.push(id.clone());
        }
        self.proof_deps.push(ProofDep {
            id: id.clone(),
            span,
            kind,
        });
        id
    }

    /// Emit a tracked assumption when unsat-core tracking is enabled, otherwise a plain `Assume`.
    pub fn tracked_assume(
        &mut self,
        span: Span,
        kind: ProofDepKind,
        expr: BoogieExpr,
    ) -> BoogieCmd {
        if !self.track_proof_deps {
            return BoogieCmd::Assume(expr);
        }
        let id = self.alloc_proof_dep(span, kind, true);
        BoogieCmd::TrackedAssume(id, expr)
    }

    pub fn alloc_assert(
        &mut self,
        span: Span,
        related: Option<Span>,
        message: impl Into<String>,
        kind: &'static str,
    ) -> AssertMeta {
        self.alloc_assert_full(span, related, message, kind, false, false)
    }

    pub fn alloc_assert_full(
        &mut self,
        span: Span,
        related: Option<Span>,
        message: impl Into<String>,
        kind: &'static str,
        is_split_here: bool,
        is_focus: bool,
    ) -> AssertMeta {
        let id = self.next_assert_id;
        self.next_assert_id += 1;
        let message = message.into();
        // Dafny shows a second location only for a condition of a specification.
        let has_related = !matches!(
            kind,
            AssertMeta::TYPE_CHECK
                | AssertMeta::LAMBDA_TYPE_CHECK
                | "modifies violation"
                | "well-formedness"
        );
        let related = related.filter(|_| has_related);
        let related_message = related.map(|_| default_related_message(kind, &message).to_owned());
        AssertMeta {
            id,
            span,
            related,
            related_message,
            error_message: None,
            nested: Vec::new(),
            message,
            kind,
            is_split_here,
            is_path_split: false,
            is_focus,
            is_forced: false,
            track_id: None,
        }
    }

    /// Gives the checks in `parts`, which were allocated last, numbers outside the usual range. The
    /// first keeps its number, because it stands for the whole condition.
    fn renumber_parts(&mut self, parts: &mut [BoogieCmd]) {
        let mut checks = parts.iter_mut().filter_map(|part| match part {
            BoogieCmd::Assert(meta, _) => Some(meta),
            _ => None,
        });
        let Some(first) = checks.next() else {
            return;
        };
        self.next_assert_id = first.id + 1;
        for meta in checks {
            meta.id = PART_IDS + self.next_part_id;
            self.next_part_id += 1;
        }
    }

    /// A name for a value that only the parts of a condition use.
    fn fresh_part_var(&mut self, prefix: &str) -> String {
        self.next_part_id += 1;
        format!("{prefix}_{}", self.next_part_id)
    }

    /// Where Dafny reports the call that is the whole statement, or the whole `new`, at `span`.
    pub fn call_token(&self, span: Span) -> Span {
        (self.prog.program.call_tokens.get(&span).copied()).unwrap_or(span)
    }

    /// Dafny reports a constructed value at the constructor name. Synthetic
    /// expressions without an identifier retain their original location.
    pub(super) fn value_span(&self, expr: &TypedExpr) -> Span {
        if matches!(expr.kind, TypedExprKind::DatatypeCtor { .. })
            && let Some(&token) = self.prog.program.constructor_tokens.get(&expr.span)
        {
            return token;
        }
        expr.value_span()
    }

    /// Whether the inherited call at `at` calls a method of the refining module. That module can
    /// change what the preconditions mean, so Dafny proves them again.
    pub fn is_refining_callee(&self, callee: &MethodHir, at: Span) -> bool {
        let copy = usize::try_from(at.file.copy()).unwrap_or_default();
        (copy.checked_sub(1))
            .and_then(|i| self.prog.program.refining_module_paths.get(i))
            .is_some_and(|path| *path == callee.module_path)
    }

    fn arithmetic_solver(&self, module_path: &[String]) -> Option<u32> {
        self.prog
            .program
            .module_arithmetic_solvers
            .get(module_path)
            .copied()
    }

    /// Adds a procedure to verify. Dafny does not verify a declaration that a module inherits.
    pub fn push_proc(&mut self, mut proc: BoogieProc) {
        let mut proc_deps = std::mem::take(&mut self.cur_proc_deps);
        if proc.span.is_copy() {
            return;
        }
        if self.track_proof_deps {
            self.attach_default_assert_track_ids(&mut proc.body, &mut proc_deps);
            proc.proof_deps = proc_deps;
        }
        proc.body
            .iter_mut()
            .for_each(crate::ir::ast::BoogieCmd::assume_inherited);
        self.can_call.finish_proc();
        self.procs.push(proc);
    }

    fn attach_default_assert_track_ids(
        &mut self,
        cmds: &mut [BoogieCmd],
        proc_deps: &mut Vec<String>,
    ) {
        for cmd in cmds {
            match cmd {
                BoogieCmd::Assert(meta, _) if meta.track_id.is_none() => {
                    let description = proof_obligation_success_desc(&meta.message);
                    let is_definite_assignment = meta.is_definite_assignment();
                    let proved_outside_user_code =
                        meta.span.is_copy() || meta.message.contains("override");
                    let is_assert_stmt = meta.kind == "assertion violation"
                        || meta.message.contains("assertion could not be proved");
                    let id = format!("id{}", self.next_proof_dep_id);
                    self.next_proof_dep_id += 1;
                    proc_deps.push(id.clone());
                    self.proof_deps.push(ProofDep {
                        id: id.clone(),
                        span: meta.span,
                        kind: ProofDepKind::ProofObligation {
                            description,
                            is_assert_stmt,
                            is_assert_false: false,
                            is_contradiction: false,
                            proved_outside_user_code,
                            is_definite_assignment,
                            has_by_block: false,
                        },
                    });
                    meta.track_id = Some(id);
                }
                BoogieCmd::Goal { parts, .. } => {
                    self.attach_default_assert_track_ids(parts, proc_deps);
                }
                BoogieCmd::Block(body) | BoogieCmd::LoopScope { body, .. } => {
                    self.attach_default_assert_track_ids(body, proc_deps);
                }
                BoogieCmd::If {
                    then_cmds,
                    else_cmds,
                    ..
                } => {
                    self.attach_default_assert_track_ids(then_cmds, proc_deps);
                    self.attach_default_assert_track_ids(else_cmds, proc_deps);
                }
                BoogieCmd::Label(_, inner) => {
                    self.attach_default_assert_track_ids(std::slice::from_mut(inner), proc_deps);
                }
                _ => {}
            }
        }
    }

    #[must_use]
    pub fn collect_trait_ancestors(&self, extends: &[Ty]) -> Vec<DefId> {
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        self.visit_trait_ancestors(extends, &mut seen, &mut out);
        out
    }

    fn visit_trait_ancestors(
        &self,
        extends: &[Ty],
        seen: &mut HashSet<DefId>,
        out: &mut Vec<DefId>,
    ) {
        for ty in extends {
            if let Ty::Trait { id, .. } = ty.unwrap_newtype_and_subset_base()
                && seen.insert(*id)
            {
                out.push(*id);
                if let Some(tr) = self.traits_by_id.get(id) {
                    self.visit_trait_ancestors(&tr.extends, seen, out);
                }
            }
        }
    }

    fn find_declaring_trait_field(&self, extends: &[Ty], field: &str) -> Option<String> {
        self.collect_trait_ancestors(extends)
            .into_iter()
            .rev()
            .filter_map(|tid| self.traits_by_id.get(&tid))
            .find(|t| t.fields.iter().any(|f| f.name == field))
            .map(|t| t.boogie_name.clone())
    }

    #[must_use]
    pub fn resolve_field_boogie_name(
        &self,
        owner: Option<DefId>,
        rec_ty: &Ty,
        field: &str,
    ) -> String {
        let Some(oid) = owner.or_else(|| match rec_ty.unwrap_newtype_and_subset_base() {
            Ty::Class { id, .. } | Ty::Trait { id, .. } => Some(*id),
            _ => None,
        }) else {
            return format!("_Field.{field}");
        };
        if let Some(c) = self.classes_by_id.get(&oid) {
            let owner_bname = self
                .find_declaring_trait_field(&c.extends, field)
                .unwrap_or_else(|| c.boogie_name.clone());
            return format!("{owner_bname}.{field}");
        }
        if let Some(t) = self.traits_by_id.get(&oid) {
            let owner_bname = self
                .find_declaring_trait_field(&t.extends, field)
                .unwrap_or_else(|| t.boogie_name.clone());
            return format!("{owner_bname}.{field}");
        }
        format!("_Field.{field}")
    }

    pub fn field_boogie_name(&mut self, owner: Option<DefId>, rec_ty: &Ty, field: &str) -> String {
        let name = self.resolve_field_boogie_name(owner, rec_ty, field);
        self.extra_fields.insert(name.clone());
        name
    }

    /// The type parameters of the type `owner`.
    pub(super) fn type_params_of(&self, owner: DefId) -> &'a [TypeParamHir] {
        if let Some(d) = self.datatypes_by_id.get(&owner) {
            return &d.type_params;
        }
        if let Some(c) = self.classes_by_id.get(&owner) {
            return &c.type_params;
        }
        if let Some(t) = self.traits_by_id.get(&owner) {
            return &t.type_params;
        }
        if let Some(n) = self.newtypes_by_id.get(&owner) {
            return &n.type_params;
        }
        self.prog
            .program
            .opaques
            .iter()
            .find(|o| o.id == owner)
            .map_or(&[], |o| &o.type_params)
    }

    /// The type parameters of the declaring type that a member takes as tag parameters. An
    /// instance member of a class or trait takes none: the object determines them.
    pub(super) fn owner_tag_params(
        &self,
        owner: Option<DefId>,
        is_static: bool,
    ) -> &'a [TypeParamHir] {
        match owner {
            Some(o)
                if is_static
                    || !(self.classes_by_id.contains_key(&o)
                        || self.traits_by_id.contains_key(&o)
                        || self.newtypes_by_id.contains_key(&o)) =>
            {
                self.type_params_of(o)
            }
            _ => &[],
        }
    }

    /// The tag parameters of `f`: those of the declaring type, then its own.
    pub(super) fn fn_tag_params(&self, f: &FunctionHir) -> Vec<TypeParamHir> {
        self.owner_tag_params(f.enclosing_datatype, f.is_static)
            .iter()
            .chain(&f.type_params)
            .cloned()
            .collect()
    }

    /// The tag of a type argument of a member's declaring type. A type parameter of the enclosing
    /// class has no tag variable in an instance member; its tag is then a function of `this`.
    pub(super) fn owner_tag_expr(&self, ty: &Ty) -> BoogieExpr {
        let prev = self.class_tags_from_this.replace(true);
        let tag = self.type_tag_expr(ty);
        self.class_tags_from_this.set(prev);
        tag
    }

    pub(super) fn owner_tag_args(
        &self,
        owner: Option<DefId>,
        is_static: bool,
        owner_args: &[Ty],
    ) -> Vec<BoogieExpr> {
        (0..self.owner_tag_params(owner, is_static).len())
            .map(|i| self.owner_tag_expr(owner_args.get(i).unwrap_or(&Ty::Int)))
            .collect()
    }

    /// The tag arguments of a call of `f`, in the order of [`Self::fn_tag_params`].
    pub(super) fn fn_tag_args(
        &self,
        f: &FunctionHir,
        owner_args: &[Ty],
        type_args: &[Ty],
    ) -> Vec<BoogieExpr> {
        let mut tags = self.owner_tag_args(f.enclosing_datatype, f.is_static, owner_args);
        for i in 0..f.type_params.len() {
            tags.push(self.type_tag_expr(type_args.get(i).unwrap_or(&Ty::Int)));
        }
        tags
    }

    /// The tags of all type arguments of the declaring type of a callee.
    pub(super) fn callee_owner_tags(
        &self,
        owner: Option<DefId>,
        owner_args: &[Ty],
    ) -> Vec<BoogieExpr> {
        let count = owner.map_or(0, |o| self.type_params_of(o).len());
        if count != owner_args.len() {
            return Vec::new();
        }
        owner_args.iter().map(|a| self.owner_tag_expr(a)).collect()
    }

    /// Binds the tags of the callee's declaring type while its specification is lowered at a call.
    /// `tags` comes from [`Self::callee_owner_tags`] or [`Self::owner_tag_args`].
    pub(super) fn bind_owner_tags(&mut self, owner: Option<DefId>, tags: Vec<BoogieExpr>) {
        let Some(owner) = owner else {
            return;
        };
        let mut tags = tags.into_iter();
        for tp in self.type_params_of(owner) {
            match tags.next() {
                Some(tag) => self.active_type_param_tags.insert(tp.id, tag),
                None => self.active_type_param_tags.remove(&tp.id),
            };
        }
    }

    /// The tags of the type arguments of the receiver of a call, for [`Self::bind_class_tags`].
    pub(super) fn class_tag_args(
        &self,
        owner: Option<DefId>,
        owner_args: &[Ty],
    ) -> Vec<(u32, BoogieExpr, Ty)> {
        let Some(owner) = owner.filter(|_| self.owner_tag_params(owner, false).is_empty()) else {
            return Vec::new();
        };
        (self.type_params_of(owner).iter().zip(owner_args))
            .map(|(tp, arg)| (tp.id, self.type_tag_expr(arg), arg.clone()))
            .collect()
    }

    /// Gives the type parameters of the class or trait of a callee the arguments of the receiver.
    /// The clauses of the callee name them.
    pub(super) fn bind_class_tags(&mut self, tags: Vec<(u32, BoogieExpr, Ty)>) {
        for (id, tag, arg) in tags {
            self.active_type_param_tags.insert(id, tag);
            self.active_type_param_tys.insert(id, arg);
        }
    }

    /// True if the tag of `ty`, as an owner type argument, is a function of `this`.
    pub(super) fn owner_tag_mentions_this(&self, ty: &Ty) -> bool {
        self.class_type_params.iter().any(|(tp, _)| {
            !self.active_type_param_tags.contains_key(tp) && ty_mentions_param(ty, *tp)
        })
    }

    /// The type of `this` in the members of `owner`.
    pub(super) fn owner_self_ty(&self, owner: DefId) -> Option<Ty> {
        let args: Vec<Ty> = self
            .type_params_of(owner)
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect();
        if let Some(d) = self.datatypes_by_id.get(&owner) {
            return Some(Ty::Datatype {
                id: owner,
                name: d.name.clone(),
                args,
            });
        }
        if let Some(c) = self.classes_by_id.get(&owner) {
            return Some(Ty::Class {
                id: owner,
                name: c.name.clone(),
                args,
                nullable: false,
            });
        }
        if let Some(t) = self.traits_by_id.get(&owner) {
            return Some(Ty::Trait {
                id: owner,
                name: t.name.clone(),
                args,
                nullable: false,
            });
        }
        if let Some(n) = self.newtypes_by_id.get(&owner) {
            return Some(Ty::Newtype {
                id: owner,
                name: n.name.clone(),
                base: Box::new(n.base.clone()),
            });
        }
        self.prog
            .program
            .opaques
            .iter()
            .find(|o| o.id == owner)
            .map(|o| Ty::Opaque {
                id: owner,
                name: o.name.clone(),
                args,
            })
    }

    /// The application of the function of `c` to its tag arguments and `this`. A const without
    /// parameters is a Boogie constant.
    pub(super) fn const_app(
        &self,
        c: &bayleaf_resolve::ConstHir,
        owner_args: &[Ty],
        this: Option<BoogieExpr>,
    ) -> BoogieExpr {
        let mut args = self.owner_tag_args(c.enclosing_type, c.is_static, owner_args);
        args.extend(this);
        if args.is_empty() {
            BoogieExpr::var(const_boogie_name(c))
        } else {
            BoogieExpr::app(const_boogie_name(c), args)
        }
    }

    pub fn fresh_var(&mut self, prefix: &str) -> String {
        let id = self.next_tmp_id;
        self.next_tmp_id += 1;
        format!("{prefix}_{id}")
    }

    /// Changes when a fresh name is taken or a declaration is emitted.
    pub(super) const fn emission_mark(&self) -> (usize, usize) {
        (self.next_tmp_id, self.decls.len())
    }

    fn intern_type_ctor(&self, name: String, args: Vec<BoogieExpr>) -> BoogieExpr {
        self.type_ctor_decls
            .borrow_mut()
            .entry(name.clone())
            .or_insert(args.len());
        BoogieExpr::app(name, args)
    }

    fn try_compound_type_tag(&self, eff_ty: &Ty) -> Option<BoogieExpr> {
        let (ctor, tag_tys): (String, Vec<&Ty>) = match eff_ty {
            Ty::Seq(inner) => ("$T_Seq".to_owned(), vec![inner]),
            Ty::Set(inner) => ("$T_Set".to_owned(), vec![inner]),
            Ty::ISet(inner) => ("$T_ISet".to_owned(), vec![inner]),
            Ty::MultiSet(inner) => ("$T_MSet".to_owned(), vec![inner]),
            Ty::Ghost(inner) => ("$T_Ghost".to_owned(), vec![inner]),
            Ty::Map(k, v) => ("$T_Map".to_owned(), vec![k, v]),
            Ty::IMap(k, v) => ("$T_IMap".to_owned(), vec![k, v]),
            Ty::Array {
                dims,
                elem,
                nullable,
            } => (
                format!("$T_Arr_{dims}_{}", usize::from(*nullable)),
                vec![elem],
            ),
            Ty::Tuple(es) if !es.is_empty() => {
                (format!("$T_Tup_{}", es.len()), es.iter().collect())
            }
            Ty::Arrow { kind, params, ret } => {
                let mut tys: Vec<&Ty> = params.iter().collect();
                tys.push(ret);
                (format!("$T_ArrFn_{kind:?}_{}", params.len()), tys)
            }
            Ty::Datatype { id, args, .. } if !args.is_empty() => {
                (format!("$T_Dt_{}", id.0), args.iter().collect())
            }
            Ty::Class {
                id, args, nullable, ..
            } if !args.is_empty() => (
                format!("$T_Cls_{}_{}", id.0, usize::from(*nullable)),
                args.iter().collect(),
            ),
            Ty::Trait {
                id, args, nullable, ..
            } if !args.is_empty() => (
                format!("$T_Tr_{}_{}", id.0, usize::from(*nullable)),
                args.iter().collect(),
            ),
            Ty::Opaque { id, args, .. } if !args.is_empty() => {
                (format!("$T_Op_{}", id.0), args.iter().collect())
            }
            Ty::Subset { id, base, args, .. } if !args.is_empty() => {
                let mut tys = vec![base.as_ref()];
                tys.extend(args.iter());
                (format!("$T_Sub_{}", id.0), tys)
            }
            _ => return None,
        };
        let tags: Vec<BoogieExpr> = tag_tys.into_iter().map(|t| self.type_tag_expr(t)).collect();
        Some(self.intern_type_ctor(ctor, tags))
    }

    pub fn type_tag_expr(&self, ty: &Ty) -> BoogieExpr {
        if let Ty::TypeParam { id, .. } = ty {
            if let Some(e) = self.active_type_param_tags.get(id) {
                return e.clone();
            }
            if self.class_tags_from_this.get()
                && let Some(&(owner, idx)) = self.class_type_params.get(id)
                && let Some(this) = self.cur_this.clone()
            {
                return self.ty_arg_of(owner, idx, this);
            }
        }
        if matches!(ty, Ty::Opaque { .. }) {
            let under = self.resolve_opaque_underlying(ty);
            if !matches!(under, Ty::Opaque { .. }) {
                return self.type_tag_expr(under);
            }
        }
        if let Some(ctor_tag) = self.try_compound_type_tag(ty) {
            return ctor_tag;
        }
        let key = canonical_ty_key(ty);
        let mut tags = self.type_tags.borrow_mut();
        let next = i64::try_from(tags.len() + 1).unwrap_or(1);
        let tag = BoogieExpr::int(*tags.entry(key).or_insert(next));
        if matches!(ty, Ty::TypeParam { .. } | Ty::Opaque { .. }) {
            BoogieExpr::app(UNKNOWN_TYPE, vec![tag])
        } else {
            tag
        }
    }

    /// The number of the field `name` in a memory location. It is positive.
    fn location_tag(&self, name: &str) -> BoogieExpr {
        let mut tags = self.type_tags.borrow_mut();
        let next = i64::try_from(tags.len() + 1).unwrap_or(1);
        BoogieExpr::int(*tags.entry(format!("field {name}")).or_insert(next))
    }

    /// The tag of type argument `idx` of the object `obj`, as an instance of `owner`.
    fn ty_arg_of(&self, owner: DefId, idx: usize, obj: BoogieExpr) -> BoogieExpr {
        if self.classes_by_id.contains_key(&owner) {
            return instance::type_arg_of(obj, idx);
        }
        let name = format!("$TyArgOf_{}_{idx}", owner.0);
        self.ty_arg_fns
            .borrow_mut()
            .insert(name.clone(), (owner, idx));
        BoogieExpr::app(name, vec![obj])
    }

    /// The type arguments that `obj` has as an instance of the trait `ty`.
    pub(super) fn type_args_fact(&self, obj: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        if !self.has_owner_tags {
            return None;
        }
        let Ty::Trait {
            id: owner, args, ..
        } = ty
        else {
            return None;
        };
        if !self.trait_is_ref_trait(*owner) {
            return None;
        }
        args.iter()
            .enumerate()
            .filter(|(_, arg)| self.has_owner_tag(arg))
            .map(|(i, arg)| {
                BoogieExpr::eq(
                    self.ty_arg_of(*owner, i, obj.clone()),
                    self.owner_tag_expr(arg),
                )
            })
            .reduce(BoogieExpr::and)
    }

    /// False if `arg` is a closed type with a constraint, such as `nat`. Not each conversion from
    /// `Tr<nat>` to `Tr<int>` is rejected, so an object must not have both arguments.
    pub(super) fn has_owner_tag(&self, arg: &Ty) -> bool {
        !self.ty_is_concrete_runtime_rec(arg, 0) || !self.ty_has_refinement_constraint(arg)
    }

    /// Applies the active type-parameter instantiation to `ty`.
    pub(super) fn substitute_active_tys<'t>(&self, ty: &'t Ty) -> Cow<'t, Ty> {
        if self.active_type_param_tys.is_empty() {
            return Cow::Borrowed(ty);
        }
        let mapping: Vec<(u32, Ty)> = self
            .active_type_param_tys
            .iter()
            .map(|(&id, t)| (id, t.clone()))
            .collect();
        Cow::Owned(ty.substitute_params(&mapping))
    }

    #[must_use]
    pub fn fn_is_reveal_guarded(&self, f: &FunctionHir) -> bool {
        f.is_opaque || (self.auto_reveal_opacity && f.body.is_some() && !f.is_axiom)
    }

    #[must_use]
    pub fn const_is_reveal_guarded(&self, c: &bayleaf_resolve::ConstHir) -> bool {
        c.is_opaque
    }

    /// The commands for a `hide` or `reveal` statement, or for a marker of a scope. Without a `hide`
    /// statement in the declaration there are none: every definition is visible.
    pub(super) fn reveal_cmds(&self, stmt: &TypedStmtKind) -> Vec<RevealCmd> {
        if !self.contains_hide {
            return Vec::new();
        }
        let named = |targets: &[DefId], cmd: fn(String) -> RevealCmd| {
            targets
                .iter()
                .filter_map(|id| {
                    let function = self.functions_by_id.get(id).map(|f| f.boogie_name.clone());
                    function.or_else(|| Some(const_boogie_name(self.consts_by_id.get(id)?)))
                })
                .map(cmd)
                .collect::<Vec<_>>()
        };
        match stmt {
            TypedStmtKind::Hide { targets, hide_all } => {
                let mut cmds = named(targets, RevealCmd::Hide);
                if *hide_all {
                    cmds.insert(0, RevealCmd::HideAll);
                }
                cmds
            }
            TypedStmtKind::Reveal {
                targets, labels, ..
            } => {
                let markers = labels.iter().filter_map(|label| match label.as_str() {
                    REVEAL_SCOPE_START => Some(RevealCmd::Push),
                    REVEAL_SCOPE_END => Some(RevealCmd::Pop),
                    REVEAL_ALL => Some(RevealCmd::RevealAll),
                    _ => None,
                });
                markers.chain(named(targets, RevealCmd::Reveal)).collect()
            }
            _ => Vec::new(),
        }
    }

    /// The Boolean constant that `reveal` assumes for `target`. An opaque const that has parameters
    /// has none; see [`expr::const_definition_at`].
    pub(super) fn reveal_flag(&self, target: DefId) -> Option<String> {
        if let Some(f) = self.functions_by_id.get(&target) {
            return self
                .fn_is_reveal_guarded(f)
                .then(|| format!("reveal_{}", f.boogie_name));
        }
        let c = self.consts_by_id.get(&target)?;
        let per_use = c.is_opaque
            && (const_has_receiver(c)
                || !self
                    .owner_tag_params(c.enclosing_type, c.is_static)
                    .is_empty());
        (!per_use && self.const_is_reveal_guarded(c))
            .then(|| format!("reveal_{}", const_boogie_name(c)))
    }

    #[must_use]
    pub fn trait_is_ref_trait(&self, id: DefId) -> bool {
        let Some(tr) = self.traits_by_id.get(&id) else {
            return false;
        };
        let has_obj = |extends: &[Ty]| {
            extends
                .iter()
                .any(|e| matches!(e.unwrap_newtype_and_subset_base(), Ty::Object { .. }))
        };
        if has_obj(&tr.extends) {
            return true;
        }
        self.collect_trait_ancestors(&tr.extends)
            .into_iter()
            .any(|aid| {
                self.traits_by_id
                    .get(&aid)
                    .is_some_and(|a| has_obj(&a.extends))
            })
    }

    pub(super) fn is_ghost_var(&self, v: &bayleaf_resolve::VarDeclHir) -> bool {
        v.is_ghost || self.prog.program.ghost_locals.contains(&v.id)
    }

    /// A variable or a field of this type has no value until the program assigns one.
    pub(super) fn lacks_default(&self, is_ghost: bool, ty: &Ty) -> bool {
        // The default value of a non-null array type is an array without elements.
        let has_value = matches!(ty, Ty::Array { .. })
            || if is_ghost {
                has_default(self, ty, DefaultValue::Ghost)
            } else {
                self.is_auto_init_ty(ty)
            };
        !has_value
    }

    /// Dafny tracks whether this local or out-parameter has a value.
    pub(super) fn has_defass_tracker(&self, is_ghost: bool, ty: &Ty) -> bool {
        self.opts.enforce_determinism
            || !self.opts.relax_definite_assignment
            || self.lacks_default(is_ghost, ty)
    }

    #[must_use]
    pub fn is_auto_init_ty(&self, ty: &Ty) -> bool {
        has_default(self, ty, DefaultValue::Compiled)
    }

    pub(crate) fn set_caller_part(&mut self, part: stmt::CallerPart) {
        if let Some(caller) = &mut self.caller {
            std::rc::Rc::make_mut(caller).part = part;
        }
    }

    #[must_use]
    pub fn is_ref_ty(&self, ty: &Ty) -> bool {
        match ty.unwrap_newtype_and_subset_base() {
            Ty::Class { .. } | Ty::Array { .. } | Ty::Object { .. } => true,
            Ty::Trait { id, .. } => self.trait_is_ref_trait(*id),
            _ => false,
        }
    }

    fn resolve_opaque_underlying<'b>(&'b self, mut ty: &'b Ty) -> &'b Ty {
        for _ in 0..8 {
            let Ty::Opaque { id, .. } = ty else {
                break;
            };
            if let Some(next) = self.prog.program.synonym_tys.get(id) {
                if matches!(next, Ty::Opaque { id: nid, .. } if nid == id) {
                    break;
                }
                ty = next;
            } else {
                break;
            }
        }
        ty
    }

    #[must_use]
    pub fn sort_of_ty(&self, ty: &Ty) -> BoogieSort {
        if let Ty::Subset { id, base, .. } = ty {
            return self
                .subsets_by_id
                .get(id)
                .map_or_else(|| self.sort_of_ty(base), |s| self.sort_of_ty(&s.base));
        }
        match ty.unwrap_subset_base() {
            Ty::Bool => BoogieSort::Bool,
            Ty::Int | Ty::Nat | Ty::Ordinal => BoogieSort::Int,
            Ty::Field => BoogieSort::Named("Field".to_owned()),
            Ty::Char => BoogieSort::Char,
            Ty::Real => BoogieSort::Real,
            Ty::Fp32 => BoogieSort::Fp32,
            Ty::Fp64 => BoogieSort::Fp64,
            Ty::BitVec(w) => {
                if *w == 0 {
                    BoogieSort::Int
                } else {
                    BoogieSort::BitVec(*w)
                }
            }
            Ty::Seq(_) => BoogieSort::Seq,
            Ty::Set(_) | Ty::ISet(_) => BoogieSort::Set,
            Ty::MultiSet(_) => BoogieSort::MultiSet,
            Ty::Map(_, _) | Ty::IMap(_, _) => BoogieSort::Map,
            Ty::Tuple(es) if es.len() == 1 => self.sort_of_ty(&es[0]),
            Ty::Datatype { .. } | Ty::Tuple(_) => BoogieSort::Datatype,
            Ty::Arrow { .. } => BoogieSort::Handle,
            Ty::Opaque { name, .. } => {
                let under = self.resolve_opaque_underlying(ty);
                if matches!(under, Ty::Opaque { .. }) {
                    BoogieSort::Named(format!("Opaque.{name}"))
                } else {
                    self.sort_of_ty(under)
                }
            }
            Ty::Newtype { id, base, .. } => self
                .newtypes_by_id
                .get(id)
                .map_or_else(|| self.sort_of_ty(base), |nt| self.sort_of_ty(&nt.base)),
            Ty::Ghost(base) => self.sort_of_ty(base),
            Ty::Class { .. } | Ty::Array { .. } | Ty::Object { .. } => BoogieSort::Ref,
            Ty::Trait { id, .. } => {
                if self.trait_is_ref_trait(*id) {
                    BoogieSort::Ref
                } else {
                    BoogieSort::Box
                }
            }
            _ => BoogieSort::Box,
        }
    }

    /// Suffix of the `Box_*`/`Unbox_*` pair for `ty`; `None` when it is already boxed.
    fn box_suffix(&self, ty: &Ty) -> Option<Cow<'static, str>> {
        Some(match self.sort_of_ty(ty) {
            BoogieSort::Bool => "Bool".into(),
            BoogieSort::Char => "Char".into(),
            BoogieSort::Real => "Real".into(),
            BoogieSort::Fp32 => "Fp32".into(),
            BoogieSort::Fp64 => "Fp64".into(),
            BoogieSort::Seq => "Seq".into(),
            BoogieSort::Set => "Set".into(),
            BoogieSort::MultiSet => "MultiSet".into(),
            BoogieSort::Map => "Map".into(),
            BoogieSort::Datatype => "Dt".into(),
            BoogieSort::Handle => "Handle".into(),
            BoogieSort::Ref => "Ref".into(),
            BoogieSort::BitVec(w) => format!("Bv{w}").into(),
            BoogieSort::Box => return None,
            BoogieSort::Named(n) => n.into(),
            _ => "Int".into(),
        })
    }

    /// A box representing a value of `ty` must be in the image of its boxing function.
    fn box_sort_guard(&self, boxed: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        self.box_suffix(ty)
            .map(|tag| crate::ir::prelude::box_sort_guard(boxed.clone(), &tag))
    }

    /// Restrict an erased slot to its representation sort before checking refinements.
    fn boxed_constraint_at(&self, boxed: &BoogieExpr, ty: &Ty, depth: usize) -> Option<BoogieExpr> {
        self.slot_constraint_at(&self.unbox_expr(boxed.clone(), ty), ty, depth)
    }

    /// The value of a typed slot after coercion. A generic field can be stored
    /// in a box even when the instantiated field has a concrete sort.
    fn slot_constraint_at(&self, value: &BoogieExpr, ty: &Ty, depth: usize) -> Option<BoogieExpr> {
        // Keep the concrete preimage in this fact. A nonempty set supplies a
        // boxed member, but the witness of a Dafny choice has the element sort.
        let mut constraint = self.unboxed_from(value, ty);
        if let Some(c) = self.type_constraint_at(value, ty, depth, false) {
            conjoin(&mut constraint, c);
        }
        constraint
    }

    #[must_use]
    pub fn box_expr(&self, expr: BoogieExpr, ty: &Ty) -> BoogieExpr {
        match self.box_suffix(ty) {
            Some(suffix) => BoogieExpr::app(format!("Box_{suffix}"), vec![expr]),
            None => expr,
        }
    }

    #[must_use]
    pub fn coerce_to_ref(&self, expr: BoogieExpr, ty: &Ty) -> BoogieExpr {
        if self.sort_of_ty(ty) == BoogieSort::Ref {
            return expr;
        }
        if let BoogieExpr::App(ref name, ref args) = expr
            && name == "Box_Ref"
            && args.len() == 1
        {
            return args[0].clone();
        }
        let boxed = self.box_expr(expr, ty);
        BoogieExpr::app("Unbox_Ref", vec![boxed])
    }

    #[must_use]
    pub fn unbox_expr(&self, expr: BoogieExpr, ty: &Ty) -> BoogieExpr {
        match self.box_suffix(ty) {
            Some(suffix) => BoogieExpr::app(format!("Unbox_{suffix}"), vec![expr]),
            None => expr,
        }
    }

    fn lit_wrapper(&self, ty: &Ty) -> Option<&'static str> {
        Some(match self.sort_of_ty(ty) {
            BoogieSort::Bool => "LitBool",
            BoogieSort::Int => "LitInt",
            BoogieSort::Char => "LitChar",
            BoogieSort::Real => "LitReal",
            BoogieSort::Fp32 => "LitFp32",
            BoogieSort::Fp64 => "LitFp64",
            BoogieSort::Seq => "LitSeq",
            BoogieSort::Set => "LitSet",
            BoogieSort::MultiSet => "LitMultiSet",
            BoogieSort::Map => "LitMap",
            BoogieSort::Datatype => "LitDt",
            BoogieSort::Box => "LitBox",
            _ => return None,
        })
    }

    #[must_use]
    pub fn lit_wrap(&self, expr: BoogieExpr, ty: &Ty) -> BoogieExpr {
        let Some(wrapper) = self.lit_wrapper(ty) else {
            return expr;
        };
        if matches!(&expr, BoogieExpr::App(func, _) if func == wrapper) {
            return expr;
        }
        BoogieExpr::app(wrapper, vec![expr])
    }

    #[must_use]
    pub fn has_lit_wrap(&self, ty: &Ty) -> bool {
        self.lit_wrapper(ty).is_some()
    }

    #[must_use]
    pub fn eq_expr(&self, left: BoogieExpr, right: BoogieExpr, ty: &Ty) -> BoogieExpr {
        match ty.unwrap_subset_base() {
            Ty::Seq(_) => BoogieExpr::app("Seq#Equal", vec![left, right]),
            Ty::Set(_) | Ty::ISet(_) => BoogieExpr::app("Set#Equal", vec![left, right]),
            Ty::MultiSet(_) => BoogieExpr::app("MultiSet#Equal", vec![left, right]),
            Ty::Map(_, _) | Ty::IMap(_, _) => BoogieExpr::app("Map#Equal", vec![left, right]),
            Ty::Datatype { id, .. } if self.datatypes_by_id.contains_key(id) => {
                let bname = &self.datatypes_by_id[id].boogie_name;
                BoogieExpr::app(format!("{bname}#Equal"), vec![left, right])
            }
            _ => BoogieExpr::eq(left, right),
        }
    }

    #[must_use]
    pub fn coerce_to_expected_sort(
        &self,
        expr: BoogieExpr,
        actual_ty: &Ty,
        expected_ty: &Ty,
    ) -> BoogieExpr {
        let actual_s = self.sort_of_ty(actual_ty);
        let expected_s = self.sort_of_ty(expected_ty);
        if actual_s == expected_s {
            expr
        } else if expected_s == BoogieSort::Box {
            // CondApplyBox: passing an already erased value directly to another
            // erased slot preserves its representation. Do this only for a typed
            // coercion, never in box_expr itself: the latter also constructs
            // the guards that check the representation of arbitrary boxes.
            if let BoogieExpr::App(name, args) = &expr
                && let [boxed] = args.as_slice()
                && let Some(suffix) = name.strip_prefix("Unbox_")
                && self.box_suffix(actual_ty).as_deref() == Some(suffix)
            {
                return boxed.clone();
            }
            self.box_expr(expr, actual_ty)
        } else if actual_s == BoogieSort::Box {
            self.unbox_expr(expr, expected_ty)
        } else if matches!(actual_s, BoogieSort::Named(_))
            || matches!(expected_s, BoogieSort::Named(_))
        {
            let boxed = self.box_expr(expr, actual_ty);
            self.unbox_expr(boxed, expected_ty)
        } else {
            expr
        }
    }

    #[must_use]
    pub fn quant_binder_type_guard(expr: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        match ty {
            Ty::Map(_, _) | Ty::IMap(_, _) => Some(BoogieExpr::app("$IsMap", vec![expr.clone()])),
            Ty::Subset { base, .. } | Ty::Ghost(base) => Self::quant_binder_type_guard(expr, base),
            _ => None,
        }
    }

    #[must_use]
    pub fn assumption_only_type_guard(&self, expr: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        if let Some(guard) = Self::quant_binder_type_guard(expr, ty) {
            return Some(guard);
        }
        match ty {
            // Dafny's $IsA performs a depth-one case split on datatype inputs.
            // Instantiate the existing exhaustiveness axiom here, even when
            // a constructor is excluded by inequality instead of a query.
            Ty::Datatype { id, .. } => {
                let dt = self.datatypes_by_id.get(id)?;
                (dt.ctors.len() > 1).then(|| datatype_exhaustiveness(dt, expr))
            }
            Ty::Nat if self.has_extreme_predicates => {
                Some(BoogieExpr::app("ORD#IsNat", vec![expr.clone()]))
            }
            Ty::Subset { base, .. } | Ty::Ghost(base) => {
                self.assumption_only_type_guard(expr, base)
            }
            _ => None,
        }
    }

    /// Dafny checks the literal or the const `e`. The check is always true, so it is not in our
    /// text, but Boogie counts it.
    pub(super) fn has_literal_check(&self, e: &TypedExpr) -> bool {
        fn is_constrained(ctx: &LowerCtx<'_>, ty: &Ty) -> bool {
            let Ty::Newtype { id, base, .. } = ty else {
                return matches!(ty, Ty::Nat | Ty::Subset { .. });
            };
            ctx.newtypes_by_id
                .get(id)
                .is_some_and(|n| n.constraint.is_some())
                || is_constrained(ctx, base)
        }
        let is_literal = matches!(e.kind, TypedExprKind::IntLit(_) | TypedExprKind::RealLit(_));
        let patterns = &self.prog.program.constrained_literal_patterns;
        let in_pattern = patterns.contains(&e.span);
        if matches!(e.ty, Ty::Newtype { .. }) {
            (is_literal || in_pattern) && is_constrained(self, &e.ty)
        } else {
            in_pattern
        }
    }

    /// The fact that a variable or a result has type `ty`, as in a `where` clause of Dafny. The
    /// constraint of a type of numbers, bitvectors or `bool` does not give `#canCall` here.
    #[must_use]
    pub fn type_constraint(&self, expr: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        self.type_constraint_at(expr, ty, 0, true)
    }

    /// Like `$Is(expr, ty)` in Dafny, which also gives `#canCall` for the calls in constraints.
    #[must_use]
    pub fn is_constraint(&self, expr: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
        self.type_constraint_at(expr, ty, 0, false)
    }

    #[must_use]
    pub fn ty_has_refinement_constraint(&self, ty: &Ty) -> bool {
        self.ty_has_refinement_rec(ty, false, &mut HashSet::new())
    }

    /// `in_field` is true for the type of a datatype field. The type arguments of an instance are
    /// examined first, so a type parameter in a field adds nothing, and the fields of each
    /// declaration need one visit for all instances.
    fn ty_has_refinement_rec(&self, ty: &Ty, in_field: bool, visited: &mut HashSet<DefId>) -> bool {
        match ty {
            Ty::Bool
            | Ty::Int
            | Ty::Real
            | Ty::Fp32
            | Ty::Fp64
            | Ty::Char
            | Ty::Ordinal
            | Ty::Field => false,
            Ty::BitVec(w) => *w == 0,
            Ty::Nat
            | Ty::Subset { .. }
            | Ty::Arrow { .. }
            | Ty::Class { .. }
            | Ty::Trait { .. }
            | Ty::Array { .. }
            | Ty::Object { .. }
            | Ty::Opaque { .. }
            | Ty::Proxy(_)
            | Ty::Error => true,
            Ty::TypeParam { .. } => !in_field,
            Ty::Newtype { id, base, .. } => {
                self.newtypes_by_id
                    .get(id)
                    .is_some_and(|nt| nt.constraint.is_some())
                    || self.ty_has_refinement_rec(base, in_field, visited)
            }
            Ty::Seq(inner)
            | Ty::Set(inner)
            | Ty::ISet(inner)
            | Ty::MultiSet(inner)
            | Ty::Ghost(inner) => self.ty_has_refinement_rec(inner, in_field, visited),
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.ty_has_refinement_rec(k, in_field, visited)
                    || self.ty_has_refinement_rec(v, in_field, visited)
            }
            Ty::Tuple(elems) => elems
                .iter()
                .any(|e| self.ty_has_refinement_rec(e, in_field, visited)),
            Ty::Datatype { id, args, .. } => {
                if args
                    .iter()
                    .any(|a| self.ty_has_refinement_rec(a, in_field, visited))
                {
                    return true;
                }
                if !visited.insert(*id) {
                    return false;
                }
                self.datatypes_by_id.get(id).is_none_or(|dt| {
                    dt.type_params.len() != args.len()
                        || dt
                            .ctors
                            .iter()
                            .flat_map(|c| &c.params)
                            .any(|field| self.ty_has_refinement_rec(&field.ty, true, visited))
                })
            }
        }
    }

    /// The obligation that a value of the static type `src_ty` has the type `dst_ty`. The static type
    /// says nothing about the value unless `is_certain`.
    #[must_use]
    pub fn assert_type_constraint(
        &self,
        expr: &BoogieExpr,
        src_ty: &Ty,
        dst_ty: &Ty,
        is_certain: bool,
    ) -> Option<BoogieExpr> {
        let behaves = self.assert_behavior(expr, src_ty, dst_ty, is_certain);
        self.function_type_obligation(expr, src_ty, dst_ty, behaves, false)
    }

    /// [`Self::assert_type_constraint`] for the value `expr` of `e` with the type `src_ty`.
    fn assert_value_type(
        &self,
        expr: &BoogieExpr,
        e: &TypedExpr,
        src_ty: &Ty,
        dst_ty: &Ty,
    ) -> Option<BoogieExpr> {
        let is_choice = matches!(
            e.kind,
            TypedExprKind::If { .. } | TypedExprKind::Match { .. }
        );
        let behaves = self.assert_behavior(expr, src_ty, dst_ty, self.has_checked_type(e));
        self.function_type_obligation(expr, src_ty, dst_ty, behaves, is_choice)
    }

    /// The obligation that the function `expr` of type `src` has the arrow type `dst`, where
    /// `behaves` says that its results and its clauses agree with `dst`. As in Dafny, this is
    /// sufficient only if both types have the same type arguments, or for a lambda expression. A
    /// declared function has only the types that follow from its declaration. `is_choice` says that
    /// `expr` is one of several functions, whose own types can be different from `src`.
    fn function_type_obligation(
        &self,
        expr: &BoogieExpr,
        src: &Ty,
        dst: &Ty,
        behaves: Option<BoogieExpr>,
        is_choice: bool,
    ) -> Option<BoogieExpr> {
        let (src, dst) = (unwrap_ghost_ty(src), unwrap_ghost_ty(dst));
        let (Ty::Arrow { kind, .. }, Ty::Arrow { .. }) = (src, dst) else {
            return behaves;
        };
        let has_same_arguments = self.is_value_subtype_of(dst, src);
        let can_be_choice =
            *kind == bayleaf_syntax::ArrowKind::Total && self.prog.program.has_reading_functions;
        let narrows = self.narrows_arrow_in(src, dst);
        if self.is_value_subtype_of(src, dst) && (!narrows || has_same_arguments && !can_be_choice)
        {
            return behaves;
        }
        let id = self.function_type_id(dst);
        let is_known = has_same_arguments && self.is_value_subtype_of(src, dst);
        let behaves = if is_known && (!is_choice || behaves.is_none()) {
            behaves?
        } else {
            self.uses_lambda_facts.set(true);
            let is_lambda = BoogieExpr::app(IS_LAMBDA, vec![expr.clone(), BoogieExpr::int(id)]);
            match behaves {
                Some(behaves) => BoogieExpr::and(is_lambda, behaves),
                None => is_lambda,
            }
        };
        if !can_be_choice {
            return Some(behaves);
        }
        self.wanted_function_types.borrow_mut().insert(id);
        let has_type = BoogieExpr::app(HAS_FUNCTION_TYPE, vec![expr.clone(), BoogieExpr::int(id)]);
        Some(BoogieExpr::or(has_type, behaves))
    }

    /// Like [`is_value_subtype`], also admitting declared reference subtyping (such as `C <: object`).
    fn is_value_subtype_of(&self, a: &Ty, b: &Ty) -> bool {
        match (a, b) {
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
                    && p1
                        .iter()
                        .zip(p2)
                        .all(|(a, b)| self.is_value_subtype_of(b, a))
                    && self.is_value_subtype_of(r1, r2)
            }
            (Ty::Seq(a), Ty::Seq(b)) | (Ty::Set(a), Ty::Set(b)) => self.is_value_subtype_of(a, b),
            (Ty::Nat, Ty::Int) => true,
            (Ty::Newtype { id: a, .. }, Ty::Newtype { id: b, .. }) => a == b,
            _ if a == b => true,
            (Ty::Subset { base, .. }, _) => self.is_value_subtype_of(base, b),
            _ => self.is_static_subtype(a, b),
        }
    }

    /// Like [`narrows_arrow`], using [`Self::is_value_subtype_of`] for argument contravariance.
    fn narrows_arrow_in(&self, src: &Ty, dst: &Ty) -> bool {
        if let (Some(src), Some(dst)) = (element_type(src), element_type(dst)) {
            return self.narrows_arrow_in(src, dst);
        }
        if let (Ty::Map(_, src), Ty::Map(_, dst)) = (src, dst) {
            return self.narrows_arrow_in(src, dst);
        }
        let arrow = |ty: &Ty| match unwrap_ghost_ty(ty) {
            Ty::Arrow { kind, .. } => Some(arrow_freedom(*kind)),
            _ => None,
        };
        let (Some(from), Some(to)) = (arrow(src), arrow(dst)) else {
            return false;
        };
        let accepts = match (unwrap_ghost_ty(src), unwrap_ghost_ty(dst)) {
            (Ty::Arrow { params: own, .. }, Ty::Arrow { params: wanted, .. }) => {
                (wanted.iter().zip(own)).all(|(w, o)| self.is_value_subtype_of(w, o))
            }
            _ => true,
        };
        from > to || !accepts
    }

    /// The number of a function type in [`HAS_FUNCTION_TYPE`].
    fn function_type_id(&self, ty: &Ty) -> i64 {
        let mut types = self.function_types.borrow_mut();
        let index = types
            .iter()
            .position(|known| known == ty)
            .unwrap_or_else(|| {
                types.push(ty.clone());
                types.len() - 1
            });
        i64::try_from(index).unwrap_or_default()
    }

    /// Keeps the declared type of `f`, whose value has the name `handle`.
    fn note_handle_type(
        &mut self,
        handle: &str,
        f: &FunctionHir,
        owner_args: &[Ty],
        type_args: &[Ty],
    ) {
        if !self.prog.program.has_reading_functions {
            return;
        }
        let owner = f
            .enclosing_datatype
            .map_or(&[][..], |id| self.type_params_of(id));
        let owner = owner.iter().map(|tp| tp.id).zip(owner_args.iter().cloned());
        let own = (f.type_params.iter().map(|tp| tp.id)).zip(type_args.iter().cloned());
        let mapping: Vec<(u32, Ty)> = owner.chain(own).collect();
        let part = |ty: &Ty| ty.substitute_params(&mapping);
        let ty = Ty::Arrow {
            kind: if !f.reads.is_empty() || f.reads_star {
                bayleaf_syntax::ArrowKind::Total
            } else if f.requires.is_empty() {
                bayleaf_syntax::ArrowKind::Pure
            } else {
                bayleaf_syntax::ArrowKind::Partial
            },
            params: f.params.iter().map(|p| part(&p.ty)).collect(),
            ret: Box::new(part(&f.return_ty)),
        };
        let id = self.function_type_id(&ty);
        self.handle_types.push((handle.to_owned(), id));
    }

    /// Declares the predicates of [`Self::function_type_obligation`], with the subtypes of each
    /// wanted type, the types of the declared functions, and the lambda expressions.
    fn declare_function_types(&mut self) {
        let value = || BoogieExpr::var("$f");
        let binder = |sort| vec![("$f".to_owned(), sort)];
        if self.uses_lambda_facts.get() {
            self.decls.push(BoogieDecl::Function {
                name: IS_LAMBDA.to_owned(),
                params: vec![
                    ("$f".to_owned(), BoogieSort::Handle),
                    ("$type".to_owned(), BoogieSort::Int),
                ],
                ret: BoogieSort::Bool,
                body: None,
                uses: Vec::new(),
            });
            let mut names: Vec<String> = self.lambda_handles.values().cloned().collect();
            names.sort();
            for name in names {
                self.declare_lambda_fact(&name);
            }
        }
        if !self.prog.program.has_reading_functions {
            return;
        }
        self.decls.push(BoogieDecl::Function {
            name: HAS_FUNCTION_TYPE.to_owned(),
            params: vec![
                ("$f".to_owned(), BoogieSort::Handle),
                ("$type".to_owned(), BoogieSort::Int),
            ],
            ret: BoogieSort::Bool,
            body: None,
            uses: Vec::new(),
        });
        let wanted = self.wanted_function_types.borrow().clone();
        if wanted.is_empty() {
            return;
        }
        for (name, id) in std::mem::take(&mut self.handle_types) {
            self.declare_handle_type(&name, id);
        }
        let types = self.function_types.borrow().clone();
        for to in wanted {
            let Some(target) = usize::try_from(to).ok().and_then(|to| types.get(to)) else {
                continue;
            };
            for (from, ty) in (0_i64..).zip(&types) {
                let has_same_arguments =
                    is_value_subtype(ty, target) && is_value_subtype(target, ty);
                if from == to || !has_same_arguments || narrows_arrow(ty, target) {
                    continue;
                }
                let has =
                    |id| BoogieExpr::app(HAS_FUNCTION_TYPE, vec![value(), BoogieExpr::int(id)]);
                self.decls.push(BoogieDecl::Axiom {
                    expr: BoogieExpr::forall(
                        binder(BoogieSort::Handle),
                        vec![vec![has(from)]],
                        None,
                        BoogieExpr::implies(has(from), has(to)),
                    ),
                    uses: vec![HAS_FUNCTION_TYPE.to_owned()],
                });
            }
        }
    }

    /// The binders for the captured values of the function value `name`, and this value.
    fn captured_handle(&self, name: &str) -> (Vec<(String, BoogieSort)>, BoogieExpr) {
        let captured = self.decls.iter().find_map(|decl| match decl {
            BoogieDecl::Function {
                name: n, params, ..
            } if n == name => Some(params.clone()),
            _ => None,
        });
        let captured = captured.unwrap_or_default();
        let handle = if captured.is_empty() {
            BoogieExpr::var(name)
        } else {
            let names = captured.iter().map(|(name, _)| BoogieExpr::var(name));
            BoogieExpr::app(name, names.collect())
        };
        (captured, handle)
    }

    /// Declares that the function value `name` is a lambda expression.
    fn declare_lambda_fact(&mut self, name: &str) {
        let (mut binders, handle) = self.captured_handle(name);
        binders.push(("$type".to_owned(), BoogieSort::Int));
        let fact = BoogieExpr::app(IS_LAMBDA, vec![handle, BoogieExpr::var("$type")]);
        self.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(binders, vec![vec![fact.clone()]], None, fact),
            uses: vec![name.to_owned()],
        });
    }

    /// Declares that the function value `name` has the type with the number `id`.
    fn declare_handle_type(&mut self, name: &str, id: i64) {
        let (binders, handle) = self.captured_handle(name);
        let args = vec![handle.clone(), BoogieExpr::int(id)];
        let mut expr = BoogieExpr::app(HAS_FUNCTION_TYPE, args);
        if !binders.is_empty() {
            expr = BoogieExpr::forall(binders, vec![vec![handle]], None, expr);
        }
        self.decls.push(BoogieDecl::Axiom {
            expr,
            uses: vec![name.to_owned()],
        });
    }

    /// The part of the obligation that does not depend on the declaration of a function.
    fn assert_behavior(
        &self,
        expr: &BoogieExpr,
        src_ty: &Ty,
        dst_ty: &Ty,
        is_certain: bool,
    ) -> Option<BoogieExpr> {
        let src = unwrap_ghost_ty(src_ty);
        let dst = unwrap_ghost_ty(dst_ty);
        let arrow = self.arrow_constraint(expr, src, dst);
        let objects = self.object_constraint(expr, src, dst, 0);
        let arrow = [arrow, objects]
            .into_iter()
            .flatten()
            .reduce(BoogieExpr::and);
        if is_certain
            && !self.ty_has_refinement_constraint(dst)
            && same_plain_concrete_ty(src, dst)
            && (src == dst || !has_inner_arrow(dst))
        {
            return arrow;
        }
        if self.mentions_reference(dst, 0) {
            if !is_certain || !self.is_static_subtype(src, dst) {
                return Some(self.full_type_test(expr, src, dst));
            }
            // The resolver can infer a type argument that is too narrow, such as `nat`. A dynamic
            // type has no such defect.
            if !self.mentions_subset(dst, 0) {
                return arrow;
            }
        }
        let parts = [
            self.is_constraint(expr, dst_ty),
            arrow,
            self.type_argument_constraint(expr, src, dst, 0),
        ];
        parts.into_iter().flatten().reduce(BoogieExpr::and)
    }

    /// The obligation that `value`, a function of type `src` in a field, has the arrow type `dst`.
    fn function_field_constraint(
        &self,
        value: &BoogieExpr,
        src: &Ty,
        dst: &Ty,
    ) -> Option<BoogieExpr> {
        if self.is_wider_arrow(src, dst, 0) {
            return None;
        }
        if let (
            Ty::Arrow { params, ret, .. },
            Ty::Arrow {
                params: to_params,
                ret: to_ret,
                ..
            },
        ) = (src, dst)
            && params == to_params
            && ret == to_ret
        {
            // The precondition and the `reads` clause of the function can be known.
            return self.arrow_constraint(value, src, dst);
        }
        let tag = self.type_tag_expr(dst);
        Some(BoogieExpr::app(
            "$IsType",
            vec![self.box_expr(value.clone(), dst), tag],
        ))
    }

    fn unprovable_type_constraint(&self, value: &BoogieExpr, ty: &Ty) -> BoogieExpr {
        let tag = self.type_tag_expr(ty);
        BoogieExpr::app("$IsType", vec![self.box_expr(value.clone(), ty), tag])
    }

    fn datatype_arg_constraint(
        &self,
        expr: &BoogieExpr,
        own: &[Ty],
        to: DefId,
        args: &[Ty],
        dst: &Ty,
        depth: usize,
    ) -> Option<BoogieExpr> {
        let dt = self.datatypes_by_id.get(&to)?;
        let has_instantiated_predicate = depth == 0
            && self
                .instantiated_dt_is
                .contains_key(&(to, canonical_ty_list_key(args)));
        let own = type_param_mapping(&dt.type_params, own);
        let mapping = type_param_mapping(&dt.type_params, args);
        let mut parts = Vec::new();
        for (ctor, field) in
            (dt.ctors.iter()).flat_map(|ctor| ctor.params.iter().map(move |f| (ctor, f)))
        {
            let from = field.ty.substitute_params(&own);
            let field_to = field.ty.substitute_params(&mapping);
            if from == field_to {
                continue;
            }
            let value = BoogieExpr::app(dt_destructor_name(dt, &field.name), vec![expr.clone()]);
            let value = self.coerce_to_expected_sort(value, &field.ty, &field_to);
            let is_recursive = matches!(&field_to, Ty::Datatype { id, .. } if *id == dt.id);
            let part = if matches!(field_to, Ty::Arrow { .. }) {
                self.function_field_constraint(&value, &from, &field_to)
            } else if is_recursive || depth > 3 {
                // The predicate for `dst` has the condition for the fields of its fields.
                (!has_instantiated_predicate && !self.ty_has_refinement_constraint(dst))
                    .then(|| self.unprovable_type_constraint(&value, &field_to))
            } else {
                self.type_argument_constraint(&value, &from, &field_to, depth + 1)
            };
            parts.extend(part.map(|part| {
                let disc = format!("is#{}.{}", dt.boogie_name, ctor.name);
                BoogieExpr::implies(BoogieExpr::app(disc, vec![expr.clone()]), part)
            }));
        }
        parts.into_iter().reduce(BoogieExpr::and)
    }

    fn map_arg_constraint(
        &self,
        expr: &BoogieExpr,
        kind: &str,
        from: (&Ty, &Ty),
        to: (&Ty, &Ty),
        depth: usize,
    ) -> Option<BoogieExpr> {
        let name = format!("$key_{depth}");
        let key = BoogieExpr::var(&name);
        let select = |part: &str| {
            let all = BoogieExpr::app(format!("{kind}#{part}"), vec![expr.clone()]);
            BoogieExpr::Select(Box::new(all), Box::new(key.clone()))
        };
        let is_in = select("Domain");
        let own_key = self.unbox_expr(key.clone(), to.0);
        let own_value = self.unbox_expr(select("Elements"), to.1);
        let parts = [
            self.type_argument_constraint(&own_key, from.0, to.0, depth + 1),
            self.type_argument_constraint(&own_value, from.1, to.1, depth + 1),
        ];
        let fits = parts.into_iter().flatten().reduce(BoogieExpr::and)?;
        Some(BoogieExpr::forall(
            vec![(name, BoogieSort::Box)],
            vec![vec![is_in.clone()]],
            None,
            BoogieExpr::implies(is_in, fits),
        ))
    }

    /// An object of a class has only the type arguments of its class. The obligation that the objects
    /// in the value `expr` of type `src` have the type arguments of `dst`: if these are different,
    /// there is no such object.
    fn object_constraint(
        &self,
        expr: &BoogieExpr,
        src: &Ty,
        dst: &Ty,
        depth: usize,
    ) -> Option<BoogieExpr> {
        if stmt::invariant_ref_mismatch(src, dst) {
            return Some(BoogieExpr::eq(expr.clone(), BoogieExpr::var("null")));
        }
        let name = format!("$object_{depth}");
        let elem = BoogieExpr::var(&name);
        let part = |value: BoogieExpr, src: &Ty, dst: &Ty| {
            self.object_constraint(&self.unbox_expr(value, dst), src, dst, depth + 1)
        };
        let select =
            |values: BoogieExpr| BoogieExpr::Select(Box::new(values), Box::new(elem.clone()));
        let (is_in, fits) = match (src.unwrap_subset_base(), dst.unwrap_subset_base()) {
            (Ty::Seq(src), Ty::Seq(dst)) => {
                let is_in = BoogieExpr::app("Seq#Contains", vec![expr.clone(), elem.clone()]);
                (is_in, part(elem.clone(), src, dst)?)
            }
            (Ty::Set(src), Ty::Set(dst)) | (Ty::ISet(src), Ty::ISet(dst)) => {
                (select(expr.clone()), part(elem.clone(), src, dst)?)
            }
            (Ty::MultiSet(src), Ty::MultiSet(dst)) => {
                let count = select(expr.clone());
                let is_in = BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), count);
                (is_in, part(elem.clone(), src, dst)?)
            }
            (Ty::Map(key, value), Ty::Map(to_key, to_value))
            | (Ty::IMap(key, value), Ty::IMap(to_key, to_value)) => {
                let map = |part: &str| BoogieExpr::app(part, vec![expr.clone()]);
                let value_fits = part(select(map("Map#Elements")), value, to_value);
                let parts = [part(elem.clone(), key, to_key), value_fits];
                let fits = parts.into_iter().flatten().reduce(BoogieExpr::and)?;
                (select(map("Map#Domain")), fits)
            }
            (Ty::Tuple(src), Ty::Tuple(dst)) => {
                let arity = src.len();
                return (src.iter().zip(dst).enumerate())
                    .filter_map(|(index, (src, dst))| {
                        let name = format!("_System.Tuple{arity}._{index}");
                        part(BoogieExpr::app(name, vec![expr.clone()]), src, dst)
                    })
                    .reduce(BoogieExpr::and);
            }
            _ => return None,
        };
        Some(BoogieExpr::forall(
            vec![(name, BoogieSort::Box)],
            vec![vec![is_in.clone()]],
            None,
            BoogieExpr::implies(is_in, fits),
        ))
    }

    /// For an arrow whose return value is itself an arrow, checks that each applied result
    /// satisfies the target arrow type (unless `is_wider_part` already proves it statically).
    fn arrow_return_constraint(
        &self,
        expr: &BoogieExpr,
        src: (&[Ty], &Ty),
        dst: (&[Ty], &Ty),
        depth: usize,
    ) -> Option<BoogieExpr> {
        let (params, ret) = src;
        let (to_params, to_ret) = dst;
        if params.len() != to_params.len() {
            return None;
        }
        let fits_param = |from: &Ty, to: &Ty| {
            !(matches!(to, Ty::Arrow { .. }) || has_inner_arrow(to)) || self.is_wider_part(from, to)
        };
        if !to_params
            .iter()
            .zip(params)
            .all(|(to, from)| fits_param(to, from))
        {
            return None;
        }
        if !(matches!(to_ret, Ty::Arrow { .. }) || has_inner_arrow(to_ret))
            || self.is_wider_part(ret, to_ret)
        {
            return None;
        }
        if !matches!((ret, to_ret), (Ty::Arrow { .. }, Ty::Arrow { .. })) || depth >= 4 {
            return None;
        }
        self.for_each_application(expr, to_params, depth, |app| {
            let applied = self.unbox_expr(app.clone(), to_ret);
            let arrow = self.arrow_constraint(&applied, ret, to_ret);
            let nested = self.type_argument_constraint(&applied, ret, to_ret, depth + 1);
            [arrow, nested]
                .into_iter()
                .flatten()
                .reduce(BoogieExpr::and)
        })
    }

    /// Dafny's arrow $Is axiom checks the result for each well-typed
    /// application in every good heap where the precondition holds.
    fn for_each_application(
        &self,
        value: &BoogieExpr,
        params: &[Ty],
        depth: usize,
        check: impl FnOnce(&BoogieExpr) -> Option<BoogieExpr>,
    ) -> Option<BoogieExpr> {
        let name = format!("$ap_heap_{depth}");
        let heap = BoogieExpr::var(&name);
        let mut vars = vec![(name, BoogieSort::Heap)];
        let mut guard = BoogieExpr::app("$IsGoodHeap", vec![heap.clone()]);
        let mut args = vec![heap, value.clone()];
        for (index, ty) in params.iter().enumerate() {
            let name = format!("$ap_{depth}_{index}");
            let arg = BoogieExpr::var(&name);
            if let Some(typed) = self.boxed_constraint_at(&arg, ty, depth + 1) {
                guard = BoogieExpr::and(guard, typed);
            }
            vars.push((name, BoogieSort::Box));
            args.push(arg);
        }
        let arity = params.len();
        let app = BoogieExpr::app(format!("Apply#{arity}"), args.clone());
        let result = check(&app)?;
        self.partial_arrow_arities.borrow_mut().insert(arity);
        // Keep this guard even for a target type `->`. Totality must be
        // checked separately, without assuming it from this Apply's #canCall.
        let requires = BoogieExpr::app(format!("Requires#{arity}"), args);
        Some(BoogieExpr::forall(
            vars,
            vec![vec![app]],
            None,
            BoogieExpr::implies(BoogieExpr::and(guard, requires), result),
        ))
    }

    /// The part of the obligation "`expr` of type `src` has the type `dst`" that comes from other type
    /// arguments of a datatype or an abstract type, where the declared variance does not allow them.
    /// As in Dafny, a value whose constructor has no such field has the type `dst` too.
    fn type_argument_constraint(
        &self,
        expr: &BoogieExpr,
        src: &Ty,
        dst: &Ty,
        depth: usize,
    ) -> Option<BoogieExpr> {
        let (src, dst) = (unwrap_ghost_ty(src), unwrap_ghost_ty(dst));
        // Dafny does not know the variance of an abstract type inside a value.
        let is_abstract_part = depth > 0
            && src != dst
            && matches!((src, dst), (Ty::Opaque { id: a, .. }, Ty::Opaque { id: b, .. }) if a == b);
        if !is_abstract_part && self.is_static_subtype(src, dst) {
            return None;
        }
        match (src, dst) {
            (
                Ty::Opaque {
                    id: from,
                    args: own,
                    ..
                },
                Ty::Opaque { id: to, args, .. },
            ) if from == to && own != args => Some(self.unprovable_type_constraint(expr, dst)),
            (
                Ty::Datatype {
                    id: from,
                    args: own,
                    ..
                },
                Ty::Datatype { id: to, args, .. },
            ) if from == to => self.datatype_arg_constraint(expr, own, *to, args, dst, depth),
            (Ty::Arrow { .. }, Ty::Arrow { .. }) if depth > 0 => {
                self.function_field_constraint(expr, src, dst)
            }
            // The obligation for the function itself is in `arrow_constraint`.
            (
                Ty::Arrow { params, ret, .. },
                Ty::Arrow {
                    params: to_params,
                    ret: to_ret,
                    ..
                },
            ) => {
                let fits = |from: &Ty, to: &Ty| {
                    !(matches!(to, Ty::Arrow { .. }) || has_inner_arrow(to))
                        || self.is_wider_part(from, to)
                };
                let is_wider = params.len() == to_params.len()
                    && to_params
                        .iter()
                        .zip(params)
                        .all(|(to, from)| fits(to, from))
                    && fits(ret, to_ret);
                if is_wider {
                    return None;
                }
                self.arrow_return_constraint(expr, (params, ret), (to_params, to_ret), depth)
                    .or_else(|| Some(self.unprovable_type_constraint(expr, dst)))
            }
            (Ty::Map(from_key, from), Ty::Map(to_key, to)) => {
                self.map_arg_constraint(expr, "Map", (from_key, from), (to_key, to), depth)
            }
            (Ty::IMap(from_key, from), Ty::IMap(to_key, to)) => {
                self.map_arg_constraint(expr, "IMap", (from_key, from), (to_key, to), depth)
            }
            // `arrow_constraint` has the obligation for these elements.
            (
                Ty::Seq(from) | Ty::Set(from) | Ty::ISet(from),
                Ty::Seq(_) | Ty::Set(_) | Ty::ISet(_),
            ) if depth == 0 && matches!(**from, Ty::Arrow { .. }) => None,
            (Ty::Tuple(from), Ty::Tuple(to)) if from.len() == to.len() => {
                let size = to.len();
                let parts = from
                    .iter()
                    .zip(to)
                    .enumerate()
                    .filter_map(|(i, (from, to))| {
                        let name = format!("_System.Tuple{size}._{i}");
                        let value = self.unbox_expr(BoogieExpr::app(name, vec![expr.clone()]), to);
                        self.type_argument_constraint(&value, from, to, depth + 1)
                    });
                parts.reduce(BoogieExpr::and)
            }
            (Ty::Seq(from), Ty::Seq(to))
            | (Ty::Set(from), Ty::Set(to))
            | (Ty::ISet(from), Ty::ISet(to)) => {
                let name = format!("$elem_{depth}");
                let elem = BoogieExpr::var(&name);
                let is_in = if matches!(dst, Ty::Seq(_)) {
                    BoogieExpr::app("Seq#Contains", vec![expr.clone(), elem.clone()])
                } else {
                    BoogieExpr::Select(Box::new(expr.clone()), Box::new(elem.clone()))
                };
                let value = self.unbox_expr(elem, to);
                let fits = self.type_argument_constraint(&value, from, to, depth + 1)?;
                Some(BoogieExpr::forall(
                    vec![(name, BoogieSort::Box)],
                    vec![vec![is_in.clone()]],
                    None,
                    BoogieExpr::implies(is_in, fits),
                ))
            }
            _ => None,
        }
    }

    /// A function of type `->` has no precondition, and only a function of type `~>` can read the
    /// heap. A function of the type `dst` accepts all arguments of that type. The obligation that the
    /// function `expr` of type `src` is a value of the arrow type `dst`.
    pub(super) fn arrow_constraint(
        &self,
        expr: &BoogieExpr,
        src: &Ty,
        dst: &Ty,
    ) -> Option<BoogieExpr> {
        if !narrows_arrow(src, dst) {
            return None;
        }
        // The elements of a multiset have no check.
        if matches!(src, Ty::MultiSet(_)) {
            return None;
        }
        if let (Ty::Map(_, src), Ty::Map(_, dst)) = (src, dst) {
            let key = BoogieExpr::var("$elem");
            let part = |name: &str| {
                let part = BoogieExpr::app(name, vec![expr.clone()]);
                BoogieExpr::Select(Box::new(part), Box::new(key.clone()))
            };
            let (is_in, value) = (part("Map#Domain"), part("Map#Elements"));
            let fits = self.arrow_constraint(&self.unbox_expr(value.clone(), dst), src, dst)?;
            return Some(BoogieExpr::forall(
                vec![("$elem".to_owned(), BoogieSort::Box)],
                vec![vec![is_in.clone()], vec![value]],
                None,
                BoogieExpr::implies(is_in, fits),
            ));
        }
        let is_seq = matches!(src, Ty::Seq(_));
        if let (Some(src), Some(dst)) = (element_type(src), element_type(dst)) {
            let elem = BoogieExpr::var("$elem");
            let is_in = if is_seq {
                BoogieExpr::app("Seq#Contains", vec![expr.clone(), elem.clone()])
            } else {
                BoogieExpr::Select(Box::new(expr.clone()), Box::new(elem.clone()))
            };
            let fits = self.arrow_constraint(&self.unbox_expr(elem, dst), src, dst)?;
            return Some(BoogieExpr::forall(
                vec![("$elem".to_owned(), BoogieSort::Box)],
                vec![vec![is_in.clone()]],
                None,
                BoogieExpr::implies(is_in, fits),
            ));
        }
        let (
            Ty::Arrow {
                kind: from,
                params: own_params,
                ..
            },
            Ty::Arrow { params, kind, .. },
        ) = (src, dst)
        else {
            return None;
        };
        let mut parts = Vec::new();
        let mut vars = Vec::new();
        // A reading function may be narrowed only if it reads nothing.
        // Dafny's empty-reads axiom makes that test heap independent, as
        // well as the precondition of a function that reads nothing.
        let heap = if *from == bayleaf_syntax::ArrowKind::Total && self.heap_in_scope {
            self.cur_heap.clone()
        } else {
            BoogieExpr::var("$OneHeap")
        };
        let mut args = vec![heap, expr.clone()];
        let mut guards = Vec::new();
        for (index, ty) in params.iter().enumerate() {
            let name = format!("$arg_{index}");
            let arg = BoogieExpr::var(&name);
            guards.extend(self.is_constraint(&arg, ty));
            if let Some(own) = own_params.get(index)
                && !is_value_subtype(ty, own)
            {
                parts.extend(self.is_constraint(&arg, own));
            }
            vars.push((name, self.sort_of_ty(ty)));
            args.push(self.box_expr(arg, ty));
        }
        let arity = params.len();
        let is_freer = arrow_freedom(*from) > arrow_freedom(*kind);
        if is_freer && *kind == bayleaf_syntax::ArrowKind::Pure {
            self.partial_arrow_arities.borrow_mut().insert(arity);
            parts.push(BoogieExpr::app(format!("Requires#{arity}"), args.clone()));
        }
        if is_freer && *from == bayleaf_syntax::ArrowKind::Total {
            self.reading_arrow_arities.borrow_mut().insert(arity);
            parts.push(BoogieExpr::app(
                "Set#Equal",
                vec![
                    BoogieExpr::app(format!("Reads#{arity}"), args),
                    BoogieExpr::app("Set#Empty", Vec::new()),
                ],
            ));
        }
        let body = parts.into_iter().reduce(BoogieExpr::and)?;
        let body = match guards.into_iter().reduce(BoogieExpr::and) {
            Some(guard) => BoogieExpr::implies(guard, body),
            None => body,
        };
        Some(if vars.is_empty() {
            body
        } else {
            BoogieExpr::forall(vars, Vec::new(), None, body)
        })
    }

    /// Whether the constraint of `ty` says all that a value of a wider type needs to be a value of
    /// `ty`. Only these types are sure to have such a constraint:
    ///
    /// - A scalar type, and a newtype or subset type of it without type parameters. The constraint
    ///   does not have the type arguments.
    /// - A built-in collection or a tuple of such types, if it is not nested too deep.
    /// - A type that is its own widest type: see [`Self::is_widest_type`].
    fn has_complete_constraint(&self, ty: &Ty, depth: usize) -> bool {
        let is_scalar = |ty: &Ty| {
            matches!(
                ty,
                Ty::Bool | Ty::Int | Ty::Nat | Ty::Real | Ty::Char | Ty::BitVec(_) | Ty::Ordinal
            )
        };
        let part = |part: &Ty| depth < 3 && self.has_complete_constraint(part, depth + 1);
        let is_named_scalar = |base: &Ty| {
            is_scalar(base)
                || matches!(base, Ty::Subset { .. } | Ty::Newtype { .. })
                    && self.has_complete_constraint(base, depth)
        };
        if self.is_widest_type(ty, depth) {
            return true;
        }
        match ty {
            Ty::Subset { base, args, .. } => args.is_empty() && is_named_scalar(base),
            Ty::Newtype { id, base, .. } => {
                self.type_params_of(*id).is_empty() && is_named_scalar(base)
            }
            Ty::Seq(elem) | Ty::Set(elem) | Ty::ISet(elem) | Ty::MultiSet(elem) => part(elem),
            Ty::Map(key, value) | Ty::IMap(key, value) => part(key) && part(value),
            Ty::Tuple(parts) => parts.iter().all(part),
            _ => is_scalar(ty),
        }
    }

    /// Whether no other type has all values of `ty` and more, so that `ty` needs no constraint.
    fn is_widest_type(&self, ty: &Ty, depth: usize) -> bool {
        let part = |part: &Ty| depth < 3 && self.is_widest_type(part, depth + 1);
        let program = &self.prog.program;
        // With a contravariant parameter, the type with the smaller argument is the wider one.
        let is_contravariant = |id: DefId| {
            (self.type_params_of(id).iter()).any(|tp| {
                use bayleaf_syntax::TypeVariance::Contravariant;
                program.type_param_variances.get(&tp.id) == Some(&Contravariant)
            })
        };
        match ty {
            Ty::Bool | Ty::Int | Ty::Real | Ty::Char | Ty::BitVec(_) | Ty::Ordinal => true,
            Ty::Datatype { id, args, .. } => {
                program
                    .find_datatype(*id)
                    .is_some_and(|d| d.extends.is_empty())
                    && !is_contravariant(*id)
                    && args.iter().all(part)
            }
            Ty::Opaque { id, args, .. } => {
                program
                    .find_opaque(*id)
                    .is_some_and(|o| o.extends.is_empty())
                    && !is_contravariant(*id)
                    && args.iter().all(part)
            }
            // Where the parameter is in scope, nothing is known about a wider type.
            Ty::TypeParam { id, .. } => {
                (program.type_param_bounds.get(id)).is_none_or(Vec::is_empty)
            }
            _ => false,
        }
    }

    /// The facts that the function `value` has its declared type, and that a function of type `->`
    /// has no precondition. A proof needs them where this function is also a value of a type `-->`
    /// or `~>`.
    ///
    /// The fact is only for arguments of the declared parameter types. There is no fact if our text
    /// cannot state the type of a parameter in full: see [`Self::has_complete_constraint`].
    pub(super) fn arrow_facts(&self, value: &BoogieExpr, ty: &Ty) -> Vec<BoogieExpr> {
        let Ty::Arrow { params, kind, .. } = unwrap_ghost_ty(ty) else {
            return Vec::new();
        };
        if *kind == bayleaf_syntax::ArrowKind::Total {
            self.reading_arrow_arities.borrow_mut().insert(params.len());
            return vec![reads::arrow_frame(self, value, params)];
        }
        let is_total = *kind == bayleaf_syntax::ArrowKind::Pure;
        let mut facts = Vec::new();
        if self.prog.program.has_reading_functions {
            let id = BoogieExpr::int(self.function_type_id(unwrap_ghost_ty(ty)));
            facts.push(BoogieExpr::app(HAS_FUNCTION_TYPE, vec![value.clone(), id]));
        }
        if !is_total || !params.iter().all(|ty| self.has_complete_constraint(ty, 0)) {
            return facts;
        }
        let mut vars = Vec::new();
        let mut args = vec![BoogieExpr::var("$OneHeap"), value.clone()];
        let mut guards = Vec::new();
        for (index, ty) in params.iter().enumerate() {
            let name = format!("$arg_{index}");
            let arg = BoogieExpr::var(&name);
            guards.extend(self.boxed_constraint_at(&arg, ty, 0));
            vars.push((name, BoogieSort::Box));
            args.push(arg);
        }
        let guard = guards.into_iter().reduce(BoogieExpr::and);
        let for_all = |trigger: BoogieExpr, fact: BoogieExpr| {
            let body = match &guard {
                Some(guard) => BoogieExpr::implies(guard.clone(), fact),
                None => fact,
            };
            if vars.is_empty() {
                body
            } else {
                BoogieExpr::forall(vars.clone(), vec![vec![trigger]], None, body)
            }
        };
        let arity = params.len();
        self.partial_arrow_arities.borrow_mut().insert(arity);
        let requires = BoogieExpr::app(format!("Requires#{arity}"), args);
        facts.push(for_all(requires.clone(), requires));
        facts
    }

    /// The obligation that the result `value` of a function with the body `body` has type `ty`. As
    /// in Dafny, a body with several branches has no obligation if no branch has one.
    pub(super) fn result_constraint(
        &self,
        value: &BoogieExpr,
        body: &TypedExpr,
        ty: &Ty,
    ) -> Option<BoogieExpr> {
        let constraint = self.value_constraint(value, body, ty)?;
        let has_obligation =
            |branch: &TypedExpr| self.result_constraint(value, branch, ty).is_some();
        let is_necessary = !matches!(unwrap_ghost_ty(ty), Ty::Arrow { .. })
            || match &body.kind {
                TypedExprKind::If {
                    then_branch,
                    else_branch,
                    ..
                } => has_obligation(then_branch) || has_obligation(else_branch),
                TypedExprKind::Match { cases, .. } => cases.iter().any(|c| has_obligation(&c.body)),
                _ => true,
            };
        is_necessary.then_some(constraint)
    }

    /// Removing keys can only restrict the graph of the left map. No entry
    /// can change its type, but a predicate on the whole map can fail.
    pub(super) fn map_removal_preserves_type(&self, e: &TypedExpr) -> bool {
        let TypedExprKind::Binary {
            op: bayleaf_syntax::BinOp::Sub,
            left,
            right,
        } = &e.kind
        else {
            return false;
        };
        let mut result = &e.ty;
        while let Ty::Newtype { id, base, .. } = result {
            if self
                .newtypes_by_id
                .get(id)
                .is_none_or(|decl| decl.constraint.is_some())
            {
                return false;
            }
            result = base;
        }
        matches!(result, Ty::Map(..) | Ty::IMap(..))
            && matches!(right.ty.unwrap_newtype_and_subset_base(), Ty::Set(_))
            && self.is_static_subtype(&left.ty, &e.ty)
            && self.has_checked_type(left)
    }

    /// Numeric operations with their own subset proof, independent of the
    /// type of the target to which their value may later be assigned.
    fn operation_subset<'e>(&self, e: &'e TypedExpr) -> Option<&'e Ty> {
        use bayleaf_syntax::{BinOp, UnOp};

        if self.prog.program.nat_synonym_checks.contains(&e.span) {
            return Some(&Ty::Nat);
        }
        if let TypedExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } = &e.kind
            && (self.prog.program.signed_integers.contains(&expr.span)
                || self.prog.program.signed_decimals.contains(&e.span))
        {
            // The literal is one value, never a subtraction whose result
            // has an independent type. Check it at the destination instead.
            return None;
        }
        if !self.prog.program.type_system_refresh
            && matches!(
                e.kind,
                TypedExprKind::Unary { op: UnOp::Neg, .. }
                    | TypedExprKind::Binary {
                        op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
                        ..
                    }
            )
            && matches!(e.ty, Ty::Nat | Ty::Subset { .. })
            && matches!(e.ty.unwrap_subset_base(), Ty::Nat | Ty::Int | Ty::Real)
        {
            return Some(&e.ty);
        }
        None
    }

    /// The value of `e` has type `e.ty` because of checks at other places: where a variable or a field
    /// gets its value, at the result of a function, or at the arguments of a call. The type of
    /// arithmetic comes from the context, so it is not in this list.
    ///
    /// Only a value with such a type can go without an obligation. For each other expression, a wrong
    /// type in the resolver must give a check that fails, and never a check that is missing.
    #[allow(clippy::too_many_lines)]
    pub(super) fn has_checked_type(&self, e: &TypedExpr) -> bool {
        if self.operation_subset(e).is_some() {
            return true;
        }
        if self.map_removal_preserves_type(e) {
            return true;
        }
        // For a refined map the binary operation itself has a well-formedness
        // obligation for the whole newtype, including its element constraints.
        // A use as another, narrower type must still check the destination.
        if matches!(
            e.kind,
            TypedExprKind::Binary {
                op: bayleaf_syntax::BinOp::Sub,
                ..
            }
        ) && matches!(e.ty, Ty::Newtype { .. })
            && matches!(
                e.ty.unwrap_newtype_and_subset_base(),
                Ty::Map(..) | Ty::IMap(..)
            )
        {
            return true;
        }
        // The literal range check and unary lowering each establish zero
        // for the sole value of bv0, represented as an integer in Boogie.
        if e.ty == Ty::BitVec(0)
            && (matches!(e.kind, TypedExprKind::IntLit(_))
                || matches!(&e.kind, TypedExprKind::Unary { expr, .. }
                    if expr.ty.unwrap_newtype_and_subset_base() == &Ty::BitVec(0)))
        {
            return true;
        }
        let has_type = |part: &TypedExpr, ty: &Ty| {
            self.is_static_subtype(&part.ty, ty) && self.has_checked_type(part)
        };
        // Each value of a basic type has that type.
        if matches!(
            unwrap_ghost_ty(&e.ty),
            Ty::Bool | Ty::Int | Ty::Real | Ty::Char
        ) {
            return true;
        }
        // The context gives such a type to a literal or an operation, whose value can be outside of it.
        let is_new_value = matches!(
            e.kind,
            TypedExprKind::StringLit(..)
                | TypedExprKind::SeqDisplay(_)
                | TypedExprKind::SetDisplay { .. }
                | TypedExprKind::MultiSetDisplay(_)
                | TypedExprKind::MapDisplay { .. }
                | TypedExprKind::DatatypeCtor { .. }
                | TypedExprKind::DatatypeUpdate { .. }
                | TypedExprKind::IndexUpdate { .. }
                | TypedExprKind::MapMember { .. }
                | TypedExprKind::Slice { .. }
                | TypedExprKind::Lambda { .. }
                | TypedExprKind::Binary { .. }
                | TypedExprKind::SeqComprehension { .. }
                | TypedExprKind::SetComprehension { .. }
                | TypedExprKind::MultiSetFrom(_)
                | TypedExprKind::Tuple(_)
        );
        if is_new_value && matches!(e.ty, Ty::Subset { .. } | Ty::Newtype { .. }) {
            return false;
        }
        match &e.kind {
            TypedExprKind::Local(..)
            | TypedExprKind::This
            | TypedExprKind::ConstRef(..)
            | TypedExprKind::FieldRead { .. }
            | TypedExprKind::FunctionCall { .. }
            | TypedExprKind::Cardinality(_)
            | TypedExprKind::ArrayLength { .. }
            | TypedExprKind::DatatypeCtor { .. }
            // Each element of a display was checked.
            | TypedExprKind::SetDisplay { .. }
            | TypedExprKind::MultiSetDisplay(_)
            | TypedExprKind::SeqDisplay(_)
            | TypedExprKind::MapDisplay { .. }
            | TypedExprKind::StringLit(..)
            // The cast itself has the check.
            | TypedExprKind::Cast { .. }
            | TypedExprKind::NewObject { .. }
            | TypedExprKind::NewArray { .. } => true,
            // The selector establishes its declared set<object?> result.
            TypedExprKind::ArrowReads { .. } =>
                matches!(&e.ty, Ty::Set(elem) if matches!(**elem, Ty::Object { nullable: true })),
            // The resolver can give `null` a type without null.
            TypedExprKind::Null => instance::is_nullable(&e.ty),
            TypedExprKind::Tuple(parts) => match &e.ty {
                Ty::Tuple(tys) => {
                    parts.len() == tys.len() && parts.iter().zip(tys).all(|(p, ty)| has_type(p, ty))
                }
                _ => false,
            },
            TypedExprKind::MultiSetFrom(from) => {
                element_type(&from.ty) == element_type(&e.ty) && self.has_checked_type(from)
            }
            TypedExprKind::Old { expr, .. } => has_type(expr, &e.ty),
            TypedExprKind::Apply { callee, .. } => self.has_checked_type(callee),
            TypedExprKind::If {
                then_branch,
                else_branch,
                ..
            } => [then_branch, else_branch]
                .into_iter()
                .all(|b| has_type(b, &e.ty)),
            TypedExprKind::Let { body, .. } | TypedExprKind::StmtExpr { expr: body, .. } => {
                has_type(body, &e.ty)
            }
            TypedExprKind::Match { cases, .. } => cases
                .iter()
                .all(|c| has_type(&c.body, &e.ty)),
            TypedExprKind::TupleIndex { receiver, .. }
            | TypedExprKind::DatatypeUpdate { receiver, .. }
            | TypedExprKind::DatatypeDestructor { receiver, .. }
            | TypedExprKind::Index { receiver, .. }
            | TypedExprKind::MapMember { receiver, .. }
            | TypedExprKind::Slice { receiver, .. } => self.has_checked_type(receiver),
            TypedExprKind::IndexUpdate { receiver, .. } => {
                (self.prog.program.type_system_refresh || !joins_null_display(receiver))
                    && self.has_checked_type(receiver)
            }
            TypedExprKind::Lambda { params, body, .. } => match &e.ty {
                Ty::Arrow {
                    params: param_tys,
                    ret,
                    ..
                } => {
                    has_type(body, ret)
                        && params.iter().map(|p| &p.ty).eq(param_tys)
                }
                _ => false,
            },
            // An operation on collections of one type has elements of its operands only.
            TypedExprKind::Binary { left, right, .. } => {
                matches!(
                    e.ty,
                    Ty::Seq(_)
                        | Ty::Set(_)
                        | Ty::ISet(_)
                        | Ty::MultiSet(_)
                        | Ty::Map(..)
                        | Ty::IMap(..)
                ) && (self.prog.program.type_system_refresh
                    || !(matches!(e.ty, Ty::Map(..) | Ty::IMap(..)) && joins_null_display(e)))
                    && [left, right].into_iter().all(|x| has_type(x, &e.ty))
            }
            TypedExprKind::SeqComprehension { init, .. } => match (&init.kind, element_type(&e.ty)) {
                (TypedExprKind::Lambda { body, .. }, Some(ty)) => {
                    has_type(body, ty)
                }
                _ => false,
            },
            TypedExprKind::SetComprehension {
                binders,
                term,
                map_val,
                ..
            } => {
                let (first, value) = match &e.ty {
                    Ty::Set(elem) | Ty::ISet(elem) => (elem, None),
                    Ty::Map(key, value) | Ty::IMap(key, value) => (key, Some(value)),
                    _ => return false,
                };
                let first_fits = term.as_ref().map_or_else(
                    || matches!(binders.as_slice(), [b] if b.ty == **first),
                    |t| has_type(t, first),
                );
                let value_fits = value.is_none_or(|ty| {
                    map_val
                        .as_ref()
                        .is_some_and(|v| has_type(v, ty))
                });
                first_fits && value_fits
            }
            _ => false,
        }
    }

    /// The obligation that `value`, the lowered form of `e`, has type `dst_ty`. As in Dafny, a
    /// value that already has this type has no obligation.
    pub(super) fn value_constraint(
        &self,
        value: &BoogieExpr,
        e: &TypedExpr,
        dst_ty: &Ty,
    ) -> Option<BoogieExpr> {
        let own = self.own_type(e);
        // Check declared variance through type arguments too. The value
        // comparison alone does not know a datatype's variance and ignores
        // the kind of an arrow nested inside another value.
        if self.has_checked_type(e)
            && !narrows_arrow(&own, dst_ty)
            && (self.is_static_subtype(&own, dst_ty)
                || (is_value_subtype(&own, dst_ty) && !has_inner_arrow(dst_ty)))
        {
            return None;
        }
        self.assert_value_type(value, e, &own, dst_ty)
    }

    /// What the arrow type of `e` says about its lowered form `value`, where `e` becomes a value of
    /// the arrow type `dst_ty`, which says less: a function of type `->` has no precondition, and
    /// only a function of type `~>` can read the heap.
    pub(super) fn widened_arrow_fact(
        &self,
        value: &BoogieExpr,
        e: &TypedExpr,
        dst_ty: &Ty,
    ) -> Option<BoogieExpr> {
        let own = self.own_type(e);
        let (Ty::Arrow { kind, params, .. }, Ty::Arrow { kind: to, .. }) =
            (unwrap_ghost_ty(&own), unwrap_ghost_ty(dst_ty))
        else {
            return None;
        };
        if arrow_freedom(*to) <= arrow_freedom(*kind) || !has_checked_arrow_type(e) {
            return None;
        }
        let mut facts = self.arrow_facts(value, &own);
        facts.extend(
            (*to == bayleaf_syntax::ArrowKind::Total)
                .then(|| self.reads_nothing_fact(value, params)),
        );
        facts.into_iter().reduce(BoogieExpr::and)
    }

    /// When a non-reading function is used at type `~>`, its reads set stays
    /// empty and its precondition is the same as in the canonical heap.
    fn reads_nothing_fact(&self, value: &BoogieExpr, params: &[Ty]) -> BoogieExpr {
        let arity = params.len();
        self.reading_arrow_arities.borrow_mut().insert(arity);
        let heap = BoogieExpr::var("$read_heap");
        let mut vars = vec![("$read_heap".to_owned(), BoogieSort::Heap)];
        let mut guard = BoogieExpr::app("$IsGoodHeap", vec![heap.clone()]);
        let mut args = vec![heap, value.clone()];
        for (index, ty) in params.iter().enumerate() {
            let name = format!("$arg_{index}");
            let arg = BoogieExpr::var(&name);
            if let Some(condition) = self.boxed_constraint_at(&arg, ty, 0) {
                guard = BoogieExpr::and(guard, condition);
            }
            vars.push((name, BoogieSort::Box));
            args.push(arg);
        }
        let reads = BoogieExpr::app(format!("Reads#{arity}"), args.clone());
        let requires = BoogieExpr::app(format!("Requires#{arity}"), args.clone());
        args[0] = BoogieExpr::var("$OneHeap");
        let original = BoogieExpr::app(format!("Requires#{arity}"), args);
        let nothing = BoogieExpr::app("Set#Empty", Vec::new());
        let body = BoogieExpr::and(
            BoogieExpr::app("Set#Equal", vec![reads.clone(), nothing]),
            BoogieExpr::eq(requires.clone(), original),
        );
        BoogieExpr::forall(
            vars,
            vec![vec![reads], vec![requires]],
            None,
            BoogieExpr::implies(guard, body),
        )
    }

    /// As in Dafny's HeapExprForArrow, only a `~>` application observes the
    /// caller's heap. A `->` or `-->` has no read effects.
    pub(super) fn arrow_heap(&self, callee: &TypedExpr) -> BoogieExpr {
        if matches!(
            self.own_type(callee).unwrap_subset_base(),
            Ty::Arrow {
                kind: bayleaf_syntax::ArrowKind::Total,
                ..
            }
        ) {
            self.cur_heap.clone()
        } else {
            BoogieExpr::var("$OneHeap")
        }
    }

    /// The type of `e`. As in Dafny, the clauses of a lambda expression and of a function decide
    /// the kind of its arrow type; the resolver gives them a fixed kind.
    pub(super) fn own_type<'e>(&self, e: &'e TypedExpr) -> std::borrow::Cow<'e, Ty> {
        if let Some(ty) = self.operation_subset(e) {
            return std::borrow::Cow::Borrowed(ty);
        }
        if let Some(ty) = self.own_object_type(e) {
            return std::borrow::Cow::Owned(ty);
        }
        let mut ty = std::borrow::Cow::Borrowed(&e.ty);
        if let Some(own) = self.own_arrow_kind(e)
            && let Ty::Arrow { kind, .. } = &e.ty
            && *kind != own
            && let Ty::Arrow { kind, .. } = ty.to_mut()
        {
            *kind = own;
        }
        // The elements of a display decide the type of the elements.
        if let TypedExprKind::SeqDisplay(elems) | TypedExprKind::SetDisplay { elems, .. } = &e.kind
            && matches!(element_type(&e.ty), Some(Ty::Arrow { .. }))
            && let Some(narrow) = elems
                .iter()
                .find(|x| element_type(&e.ty).is_some_and(|elem| !is_value_subtype(&x.ty, elem)))
            && let Ty::Seq(elem) | Ty::Set(elem) | Ty::ISet(elem) = ty.to_mut()
        {
            **elem = narrow.ty.clone();
        }
        if let TypedExprKind::SeqDisplay(elems) | TypedExprKind::SetDisplay { elems, .. } = &e.kind
            && matches!(element_type(&e.ty), Some(Ty::Arrow { .. }))
            && let Some(widest) = elems
                .iter()
                .filter_map(|x| self.own_arrow_kind(x))
                .max_by_key(|kind| arrow_freedom(*kind))
            && let Ty::Seq(elem) | Ty::Set(elem) | Ty::ISet(elem) = ty.to_mut()
            && let Ty::Arrow { kind, .. } = elem.as_mut()
        {
            *kind = widest;
        }
        ty
    }

    /// The type of `e` if a part of it has an object with other type arguments than `e.ty` says.
    fn own_object_type(&self, e: &TypedExpr) -> Option<Ty> {
        let part = |value: &TypedExpr, want: &Ty| {
            let own = (self.own_object_type(value)).unwrap_or_else(|| value.ty.clone());
            let value = BoogieExpr::var("null");
            (self.object_constraint(&value, &own, want, 0)).map(|_| own)
        };
        match (&e.kind, &e.ty) {
            (TypedExprKind::SeqDisplay(elems), Ty::Seq(elem)) => {
                let own = elems.iter().find_map(|x| part(x, elem))?;
                Some(Ty::Seq(Box::new(own)))
            }
            (TypedExprKind::MultiSetDisplay(elems), Ty::MultiSet(elem)) => {
                let own = elems.iter().find_map(|x| part(x, elem))?;
                Some(Ty::MultiSet(Box::new(own)))
            }
            (TypedExprKind::SetDisplay { elems, .. }, Ty::Set(elem) | Ty::ISet(elem)) => {
                let own = Box::new(elems.iter().find_map(|x| part(x, elem))?);
                let is_finite = matches!(e.ty, Ty::Set(_));
                Some(if is_finite {
                    Ty::Set(own)
                } else {
                    Ty::ISet(own)
                })
            }
            (
                TypedExprKind::MapDisplay { entries, .. },
                Ty::Map(key, value) | Ty::IMap(key, value),
            ) => {
                let own_key = entries.iter().find_map(|(x, _)| part(x, key));
                let own_value = entries.iter().find_map(|(_, x)| part(x, value));
                if own_key.is_none() && own_value.is_none() {
                    return None;
                }
                let key = own_key.map_or_else(|| key.clone(), Box::new);
                let value = own_value.map_or_else(|| value.clone(), Box::new);
                let is_finite = matches!(e.ty, Ty::Map(..));
                Some(if is_finite {
                    Ty::Map(key, value)
                } else {
                    Ty::IMap(key, value)
                })
            }
            (TypedExprKind::Tuple(parts), Ty::Tuple(types)) => {
                let own: Vec<Option<Ty>> =
                    parts.iter().zip(types).map(|(x, ty)| part(x, ty)).collect();
                if own.iter().all(Option::is_none) {
                    return None;
                }
                let types = own.into_iter().zip(types);
                Some(Ty::Tuple(
                    types
                        .map(|(own, ty)| own.unwrap_or_else(|| ty.clone()))
                        .collect(),
                ))
            }
            (
                TypedExprKind::If {
                    then_branch,
                    else_branch,
                    ..
                },
                ty,
            ) => part(then_branch, ty).or_else(|| part(else_branch, ty)),
            (TypedExprKind::Match { cases, .. }, ty) => {
                cases.iter().find_map(|case| part(&case.body, ty))
            }
            (TypedExprKind::Let { body, .. } | TypedExprKind::StmtExpr { expr: body, .. }, ty) => {
                part(body, ty)
            }
            _ => None,
        }
    }

    fn own_arrow_kind(&self, e: &TypedExpr) -> Option<bayleaf_syntax::ArrowKind> {
        use bayleaf_syntax::ArrowKind;
        let Ty::Arrow { kind, params, ret } = &e.ty else {
            return None;
        };
        let of_clauses = |reads: bool, requires: bool| match (reads, requires) {
            (true, _) => ArrowKind::Total,
            (false, true) => ArrowKind::Partial,
            (false, false) => ArrowKind::Pure,
        };
        let widest = |kinds: &mut dyn Iterator<Item = Option<ArrowKind>>| {
            kinds.flatten().max_by_key(|kind| arrow_freedom(*kind))
        };
        match &e.kind {
            // The resolver of the old type system gives this kind only where it is correct.
            TypedExprKind::If { .. } | TypedExprKind::Match { .. }
                if *kind == ArrowKind::Total && self.prog.program.has_reading_functions =>
            {
                Some(*kind)
            }
            TypedExprKind::Lambda {
                reads,
                reads_star,
                requires,
                ..
            } => Some(of_clauses(
                *reads_star || !reads.is_empty(),
                !requires.is_empty(),
            )),
            // A function without arguments is the function itself, and not a call.
            TypedExprKind::FunctionCall { func, args, .. } => {
                let f = self.functions_by_id.get(func)?;
                let is_value = args.len() < f.params.len()
                    || (f.params.is_empty() && params.is_empty() && **ret == f.return_ty);
                Some(if is_value {
                    of_clauses(f.reads_star || !f.reads.is_empty(), !f.requires.is_empty())
                } else {
                    *kind
                })
            }
            TypedExprKind::If {
                then_branch,
                else_branch,
                ..
            } => widest(
                &mut [then_branch, else_branch]
                    .into_iter()
                    .map(|b| self.own_arrow_kind(b)),
            ),
            TypedExprKind::Match { cases, .. } => {
                widest(&mut cases.iter().map(|c| self.own_arrow_kind(&c.body)))
            }
            TypedExprKind::Let { body, .. } | TypedExprKind::StmtExpr { expr: body, .. } => {
                self.own_arrow_kind(body)
            }
            _ => Some(*kind),
        }
    }

    /// The type of a parameter for one call, and the obligation that `arg` has this type. `value`
    /// is the lowered argument and has the sort of its own type, not the sort of the parameter: a
    /// parameter of type `T` takes a box, which says nothing about the type argument.
    pub(super) fn argument_constraint(
        &self,
        value: &BoogieExpr,
        arg: &TypedExpr,
        param_ty: &Ty,
        type_args: &[(u32, Ty)],
    ) -> Option<ArgumentConstraint> {
        let ty = param_ty.substitute_params(type_args);
        let own = self.own_type(arg);
        if is_value_subtype(&own, &ty) && self.has_checked_type(arg) && !narrows_arrow(&own, &ty) {
            if is_partial_arrow(&ty) {
                return None;
            }
            // Only the part that does not depend on type arguments: it is cheap to prove, and
            // the proofs after the call use it as a fact.
            if self.mentions_reference(param_ty, 0) {
                // The facts about the argument itself give its dynamic type.
                return None;
            }
            let value = self.coerce_to_expected_sort(value.clone(), &own, param_ty);
            // The parameters of an arrow type can have type parameters here, so they say nothing.
            let constraint = if narrows_arrow(&own, param_ty) {
                self.is_constraint(&value, param_ty)?
            } else {
                self.assert_behavior(&value, &own, param_ty, true)?
            };
            return Some(ArgumentConstraint {
                is_known: true,
                ty,
                constraint,
            });
        }
        if let Some(fields) = self.constructor_constraint(value, arg, &ty) {
            let constraint = fields.into_iter().reduce(BoogieExpr::and)?;
            return Some(ArgumentConstraint {
                ty,
                constraint,
                is_known: false,
            });
        }
        let value = self.coerce_to_expected_sort(value.clone(), &own, &ty);
        let constraint = self.assert_value_type(&value, arg, &own, &ty)?;
        Some(ArgumentConstraint {
            ty,
            constraint,
            is_known: false,
        })
    }

    /// For a constructor call: the obligations that each argument has the type that its field has in
    /// `ty`. `None` for each other expression.
    fn constructor_constraint(
        &self,
        value: &BoogieExpr,
        arg: &TypedExpr,
        ty: &Ty,
    ) -> Option<Vec<BoogieExpr>> {
        let TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } = &arg.kind
        else {
            return None;
        };
        let Ty::Datatype {
            id, args: ty_args, ..
        } = ty
        else {
            return None;
        };
        let dt = self
            .datatypes_by_id
            .get(datatype)
            .filter(|_| id == datatype)?;
        let mapping = type_param_mapping(&dt.type_params, ty_args);
        let mut constraints = Vec::new();
        for (field, a) in dt.ctors.get(*ctor_idx)?.params.iter().zip(args) {
            let field_value =
                BoogieExpr::app(dt_destructor_name(dt, &field.name), vec![value.clone()]);
            let field_value = self.coerce_to_expected_sort(field_value, &field.ty, &a.ty);
            constraints.extend(
                self.argument_constraint(&field_value, a, &field.ty, &mapping)
                    .filter(|c| !c.is_known)
                    .map(|c| c.constraint),
            );
        }
        Some(constraints)
    }

    /// The type arguments of a call: those of the type that declares the member, then its own.
    pub(super) fn call_type_args(
        &self,
        owner: Option<DefId>,
        owner_args: &[Ty],
        type_params: &[TypeParamHir],
        type_args: &[Ty],
    ) -> Vec<(u32, Ty)> {
        let mut mapping = owner.map_or_else(Vec::new, |id| {
            type_param_mapping(self.type_params_of(id), owner_args)
        });
        mapping.extend(type_param_mapping(type_params, type_args));
        mapping
    }

    #[allow(clippy::too_many_lines)]
    fn type_constraint_at(
        &self,
        expr: &BoogieExpr,
        ty: &Ty,
        depth: usize,
        is_where: bool,
    ) -> Option<BoogieExpr> {
        let form = if is_where && is_inline_constraint(ty) {
            "where"
        } else {
            "pred"
        };
        match ty {
            Ty::Nat => {
                // GetWhereClause inlines the source constraint of nat. Its zero
                // is a literal, unlike the numeric bound of a decreases check.
                let zero = BoogieExpr::int(0);
                let bound = if is_where {
                    self.lit_wrap(zero, &Ty::Int)
                } else {
                    zero
                };
                Some(BoogieExpr::bin(BBinOp::Le, bound, expr.clone()))
            }
            Ty::BitVec(0) => Some(BoogieExpr::eq(expr.clone(), BoogieExpr::int(0))),
            Ty::Subset { id, base, .. } => {
                let inner = if self.sort_of_ty(ty) == BoogieSort::Box
                    && self.sort_of_ty(base) != BoogieSort::Box
                {
                    Cow::Owned(self.unbox_expr(expr.clone(), base))
                } else {
                    Cow::Borrowed(expr)
                };
                let mut acc = self.type_constraint_at(&inner, base, depth, is_where);
                if let Some(sub) = self.subsets_by_id.get(id) {
                    let p = BoogieExpr::app(
                        format!("Subset#{}.{form}", sub.boogie_name),
                        vec![expr.clone()],
                    );
                    conjoin(&mut acc, p);
                }
                acc
            }
            Ty::Newtype { id, base, .. } => {
                let inner = if self.sort_of_ty(ty) == BoogieSort::Box
                    && self.sort_of_ty(base) != BoogieSort::Box
                {
                    Cow::Owned(self.unbox_expr(expr.clone(), base))
                } else {
                    Cow::Borrowed(expr)
                };
                let mut acc = self.type_constraint_at(&inner, base, depth, is_where);
                if let Some(nt) = self.newtypes_by_id.get(id)
                    && nt.constraint.is_some()
                {
                    let p = BoogieExpr::app(
                        format!("Newtype#{}.{form}", nt.boogie_name),
                        vec![expr.clone()],
                    );
                    conjoin(&mut acc, p);
                }
                acc
            }
            Ty::Seq(inner) => {
                let idx_name = format!("$idx_{depth}");
                let idx = BoogieExpr::var(&idx_name);
                let index = BoogieExpr::app("Seq#Index", vec![expr.clone(), idx.clone()]);
                let elem_c = self.boxed_constraint_at(&index, inner, depth + 1)?;
                let range =
                    expr::index_in_range(idx, BoogieExpr::app("Seq#Length", vec![expr.clone()]));
                let elements = each_element(&(idx_name, BoogieSort::Int), &index, &range, elem_c);
                // Even when no index is read, a nonempty sequence supplies
                // a value of its element type. This follows by taking i=0.
                if let Some(inhabited) = self.param_inhabited(inner) {
                    let length = BoogieExpr::app("Seq#Length", vec![expr.clone()]);
                    let nonempty = BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), length);
                    Some(BoogieExpr::and(
                        elements,
                        BoogieExpr::implies(nonempty, inhabited),
                    ))
                } else {
                    Some(elements)
                }
            }
            Ty::Datatype { id, args, .. } => self.datatypes_by_id.get(id).map(|dt| {
                if !args.is_empty()
                    && let Some(inst_name) = self
                        .instantiated_dt_is
                        .get(&(*id, canonical_ty_list_key(args)))
                {
                    return BoogieExpr::app(inst_name, vec![expr.clone()]);
                }
                if (dt_is_self_recursive(dt) || depth >= 4)
                    && let Some(param_pred) = self.param_datatype_constraint(expr, dt, args)
                {
                    return param_pred;
                }
                let mut acc =
                    BoogieExpr::app(format!("$Is_{}", dt.boogie_name), vec![expr.clone()]);
                if depth < 4
                    && !args.is_empty()
                    && dt.type_params.len() == args.len()
                    && !dt_is_self_recursive(dt)
                {
                    let mapping = type_param_mapping(&dt.type_params, args);
                    for ctor in &dt.ctors {
                        let disc = format!("is#{}.{}", dt.boogie_name, ctor.name);
                        for field in &ctor.params {
                            let inst_ty = field.ty.substitute_params(&mapping);
                            if inst_ty == field.ty || &inst_ty == ty {
                                continue;
                            }
                            if matches!(&inst_ty, Ty::Datatype { id: fid, .. } if fid == id) {
                                continue;
                            }
                            let proj = BoogieExpr::app(
                                dt_destructor_name(dt, &field.name),
                                vec![expr.clone()],
                            );
                            let coerced = self.coerce_to_expected_sort(proj, &field.ty, &inst_ty);
                            if let Some(fc) = self.slot_constraint_at(&coerced, &inst_ty, depth + 1)
                            {
                                let guarded = BoogieExpr::implies(
                                    BoogieExpr::app(&disc, vec![expr.clone()]),
                                    fc,
                                );
                                acc = BoogieExpr::and(acc, guarded);
                            }
                        }
                    }
                }
                acc
            }),
            Ty::Tuple(elems) if elems.is_empty() || elems.len() >= 2 => {
                let mut acc =
                    BoogieExpr::app(format!("$Is_Tuple{}", elems.len()), vec![expr.clone()]);
                if depth < 4 {
                    for (i, e_ty) in elems.iter().enumerate() {
                        let proj = BoogieExpr::app(
                            format!("_System.Tuple{}._{i}", elems.len()),
                            vec![expr.clone()],
                        );
                        if let Some(ec) = self.boxed_constraint_at(&proj, e_ty, depth + 1) {
                            acc = BoogieExpr::and(acc, ec);
                        }
                    }
                }
                Some(acc)
            }
            Ty::Set(elem) | Ty::ISet(elem) if depth < 4 => {
                let bx_name = format!("$bx_{depth}");
                let bx_v = BoogieExpr::var(&bx_name);
                self.boxed_constraint_at(&bx_v, elem, depth + 1)
                    .map(|elem_c| {
                        let mem = BoogieExpr::Select(Box::new(expr.clone()), Box::new(bx_v));
                        each_element(&(bx_name, BoogieSort::Box), &mem, &mem, elem_c)
                    })
            }
            Ty::MultiSet(elem) => {
                let mut acc =
                    is_where.then(|| BoogieExpr::app("$IsGoodMultiSet", vec![expr.clone()]));
                if depth < 4 {
                    let bx_name = format!("$bx_{depth}");
                    let bx_v = BoogieExpr::var(&bx_name);
                    if let Some(elem_c) = self.boxed_constraint_at(&bx_v, elem, depth + 1) {
                        let cnt = BoogieExpr::Select(Box::new(expr.clone()), Box::new(bx_v));
                        conjoin(
                            &mut acc,
                            BoogieExpr::forall(
                                vec![(bx_name, BoogieSort::Box)],
                                vec![vec![cnt.clone()]],
                                None,
                                BoogieExpr::implies(
                                    BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), cnt),
                                    elem_c,
                                ),
                            ),
                        );
                    }
                }
                acc
            }
            Ty::Map(k, v) | Ty::IMap(k, v) if depth < 4 => {
                let bx_name = format!("$bx_{depth}");
                let bx_v = BoogieExpr::var(&bx_name);
                let dom_mem = BoogieExpr::Select(
                    Box::new(BoogieExpr::app("Map#Domain", vec![expr.clone()])),
                    Box::new(bx_v.clone()),
                );
                let val_sel = BoogieExpr::Select(
                    Box::new(BoogieExpr::app("Map#Elements", vec![expr.clone()])),
                    Box::new(bx_v.clone()),
                );
                let kc = self.boxed_constraint_at(&bx_v, k, depth + 1);
                let vc = self.boxed_constraint_at(&val_sel, v, depth + 1);
                [kc, vc]
                    .into_iter()
                    .flatten()
                    .reduce(BoogieExpr::and)
                    .map(|c| {
                        BoogieExpr::forall(
                            vec![(bx_name, BoogieSort::Box)],
                            vec![vec![val_sel], vec![dom_mem.clone()]],
                            None,
                            BoogieExpr::implies(dom_mem, c),
                        )
                    })
            }
            Ty::Arrow { params, ret, .. } if depth < 4 => {
                self.for_each_application(expr, params, depth, |app| {
                    self.boxed_constraint_at(app, ret, depth + 1)
                })
            }
            Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. } | Ty::Object { .. } => {
                self.reference_type_constraint(expr, ty)
            }
            Ty::TypeParam { .. } => self.type_param_constraint(expr, ty, depth),
            Ty::Opaque { .. } if depth < 8 => {
                let under = self.resolve_opaque_underlying(ty);
                if matches!(under, Ty::Opaque { .. }) {
                    self.inexpressible(expr, ty)
                } else {
                    self.type_constraint_at(expr, under, depth + 1, is_where)
                }
            }
            Ty::Bool
            | Ty::Int
            | Ty::Real
            | Ty::Fp32
            | Ty::Fp64
            | Ty::Char
            | Ty::Ordinal
            | Ty::Field
            | Ty::BitVec(_) => None,
            _ => self.inexpressible(expr, ty),
        }
    }

    fn ty_is_concrete_runtime_rec(&self, ty: &Ty, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        match ty {
            Ty::TypeParam { .. } | Ty::Proxy(_) | Ty::Error => false,
            Ty::Opaque { .. } => {
                let under = self.resolve_opaque_underlying(ty);
                if matches!(under, Ty::Opaque { .. }) {
                    false
                } else {
                    self.ty_is_concrete_runtime_rec(under, depth + 1)
                }
            }
            Ty::Subset { base, args, .. } => {
                self.ty_is_concrete_runtime_rec(base, depth + 1)
                    && args
                        .iter()
                        .all(|a| self.ty_is_concrete_runtime_rec(a, depth + 1))
            }
            Ty::Newtype { base, .. } => self.ty_is_concrete_runtime_rec(base, depth + 1),
            Ty::Seq(inner)
            | Ty::Set(inner)
            | Ty::ISet(inner)
            | Ty::MultiSet(inner)
            | Ty::Ghost(inner)
            | Ty::Array { elem: inner, .. } => self.ty_is_concrete_runtime_rec(inner, depth + 1),
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.ty_is_concrete_runtime_rec(k, depth + 1)
                    && self.ty_is_concrete_runtime_rec(v, depth + 1)
            }
            Ty::Tuple(es) => es
                .iter()
                .all(|e| self.ty_is_concrete_runtime_rec(e, depth + 1)),
            Ty::Arrow { params, ret, .. } => {
                params
                    .iter()
                    .all(|p| self.ty_is_concrete_runtime_rec(p, depth + 1))
                    && self.ty_is_concrete_runtime_rec(ret, depth + 1)
            }
            Ty::Datatype { args, .. } | Ty::Class { args, .. } | Ty::Trait { args, .. } => args
                .iter()
                .all(|a| self.ty_is_concrete_runtime_rec(a, depth + 1)),
            Ty::Bool
            | Ty::Int
            | Ty::Nat
            | Ty::Real
            | Ty::Fp32
            | Ty::Fp64
            | Ty::Char
            | Ty::Ordinal
            | Ty::Field
            | Ty::BitVec(_)
            | Ty::Object { .. } => true,
        }
    }

    #[must_use]
    pub fn alloc_constraint(
        &self,
        expr: &BoogieExpr,
        ty: &Ty,
        heap: &BoogieExpr,
    ) -> Option<BoogieExpr> {
        self.alloc_constraint_at(expr, ty, heap, 0)
    }

    #[must_use]
    pub fn binder_alloc_constraint(
        &self,
        expr: &BoogieExpr,
        ty: &Ty,
        heap: &BoogieExpr,
    ) -> Option<BoogieExpr> {
        if self.is_ref_ty(ty)
            || matches!(
                ty.unwrap_subset_base(),
                Ty::Datatype { id, .. } if self.alloc_datatypes.contains(id)
            )
        {
            self.alloc_constraint(expr, ty, heap)
        } else {
            None
        }
    }

    fn alloc_constraint_at(
        &self,
        expr: &BoogieExpr,
        ty: &Ty,
        heap: &BoogieExpr,
        depth: usize,
    ) -> Option<BoogieExpr> {
        if self.is_ref_ty(ty) {
            let ref_expr = if self.sort_of_ty(ty) == BoogieSort::Box {
                self.unbox_expr(expr.clone(), ty.unwrap_newtype_and_subset_base())
            } else {
                expr.clone()
            };
            return Some(ref_is_alloc_expr(heap, ref_expr));
        }
        if depth >= 4 {
            return None;
        }
        match ty.unwrap_subset_base() {
            Ty::Set(elem) | Ty::ISet(elem) => self
                .is_ref_ty(elem)
                .then(|| BoogieExpr::app("$Alloc#SetRef", vec![heap.clone(), expr.clone()])),
            Ty::Seq(elem) => self
                .is_ref_ty(elem)
                .then(|| BoogieExpr::app("$Alloc#SeqRef", vec![heap.clone(), expr.clone()])),
            Ty::Datatype { id, args, .. } => {
                self.alloc_datatype_constraint(expr, *id, args, heap, depth)
            }
            Ty::Tuple(elems) if elems.is_empty() || elems.len() >= 2 => {
                let mut acc: Option<BoogieExpr> = None;
                for (i, e_ty) in elems.iter().enumerate() {
                    let proj = BoogieExpr::app(
                        format!("_System.Tuple{}._{i}", elems.len()),
                        vec![expr.clone()],
                    );
                    if let Some(ec) = self.alloc_constraint_at(
                        &self.unbox_expr(proj, e_ty),
                        e_ty,
                        heap,
                        depth + 1,
                    ) {
                        conjoin(&mut acc, ec);
                    }
                }
                acc
            }
            _ => None,
        }
    }

    fn alloc_datatype_constraint(
        &self,
        expr: &BoogieExpr,
        id: DefId,
        args: &[Ty],
        heap: &BoogieExpr,
        depth: usize,
    ) -> Option<BoogieExpr> {
        let dt = self.datatypes_by_id.get(&id)?;
        let mut acc = self.alloc_datatypes.contains(&id).then(|| {
            BoogieExpr::app(
                format!("$Alloc#{}", dt.boogie_name),
                vec![heap.clone(), expr.clone()],
            )
        });
        if !args.is_empty() && dt.type_params.len() == args.len() && !dt_is_self_recursive(dt) {
            let mapping = type_param_mapping(&dt.type_params, args);
            for ctor in &dt.ctors {
                let disc = format!("is#{}.{}", dt.boogie_name, ctor.name);
                for field in &ctor.params {
                    let inst_ty = field.ty.substitute_params(&mapping);
                    if inst_ty == field.ty {
                        continue;
                    }
                    if matches!(&inst_ty, Ty::Datatype { id: fid, .. } if *fid == id) {
                        continue;
                    }
                    let proj =
                        BoogieExpr::app(dt_destructor_name(dt, &field.name), vec![expr.clone()]);
                    let coerced = self.coerce_to_expected_sort(proj, &field.ty, &inst_ty);
                    if let Some(fc) = self.alloc_constraint_at(&coerced, &inst_ty, heap, depth + 1)
                    {
                        let guarded =
                            BoogieExpr::implies(BoogieExpr::app(&disc, vec![expr.clone()]), fc);
                        conjoin(&mut acc, guarded);
                    }
                }
            }
        }
        acc
    }

    pub fn ensure_tuple_arity(&mut self, arity: usize) {
        if arity == 0 || arity >= 2 {
            self.tuple_arities.insert(arity);
        }
    }

    #[must_use]
    pub fn is_no_references_ty(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Bool
            | Ty::Int
            | Ty::Nat
            | Ty::Real
            | Ty::Fp32
            | Ty::Fp64
            | Ty::Char
            | Ty::Ordinal
            | Ty::BitVec(_)
            | Ty::Field
            | Ty::Error => true,
            Ty::Subset { base, .. }
            | Ty::Newtype { base, .. }
            | Ty::Seq(base)
            | Ty::Set(base)
            | Ty::ISet(base)
            | Ty::MultiSet(base)
            | Ty::Ghost(base) => self.is_no_references_ty(base),
            Ty::Map(k, v) | Ty::IMap(k, v) => {
                self.is_no_references_ty(k) && self.is_no_references_ty(v)
            }
            Ty::Tuple(elems) => elems.iter().all(|e| self.is_no_references_ty(e)),
            Ty::TypeParam { id, .. } => self.active_type_param_tys.get(id).map_or_else(
                || self.no_ref_type_params.contains(id),
                |arg| self.is_no_references_ty(arg),
            ),
            Ty::Opaque { id, args, .. } => {
                self.no_ref_opaques.contains(id) && args.iter().all(|a| self.is_no_references_ty(a))
            }
            Ty::Datatype { id, args, .. } => {
                !self.alloc_datatypes.contains(id)
                    && args.iter().all(|a| self.is_no_references_ty(a))
            }
            Ty::Object { .. }
            | Ty::Class { .. }
            | Ty::Array { .. }
            | Ty::Trait { .. }
            | Ty::Arrow { .. }
            | Ty::Proxy(_) => false,
        }
    }

    pub fn ensure_is_alloc_box_decl(&mut self) {
        if self.is_alloc_box_emitted {
            return;
        }
        self.is_alloc_box_emitted = true;
        let fn_name = "$IsAllocBox".to_owned();
        let uses = vec![fn_name.clone()];
        self.decls.push(BoogieDecl::Function {
            name: fn_name.clone(),
            params: vec![
                ("h".to_owned(), BoogieSort::Heap),
                ("bx".to_owned(), BoogieSort::Box),
            ],
            ret: BoogieSort::Bool,
            body: None,
            uses: uses.clone(),
        });
        self.decls.push(heap_monotonic_axiom(
            &fn_name,
            "bx",
            BoogieSort::Box,
            uses.clone(),
        ));
        let h2 = BoogieExpr::var("h");
        let r = BoogieExpr::var("r");
        let boxed_r = BoogieExpr::app("Box_Ref", vec![r.clone()]);
        let alloc_r = ref_is_alloc_expr(&h2, r);
        self.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                vec![
                    ("h".to_owned(), BoogieSort::Heap),
                    ("r".to_owned(), BoogieSort::Ref),
                ],
                vec![vec![BoogieExpr::app(
                    &fn_name,
                    vec![h2.clone(), boxed_r.clone()],
                )]],
                None,
                BoogieExpr::bin(
                    BBinOp::Equiv,
                    BoogieExpr::app(&fn_name, vec![h2, boxed_r]),
                    alloc_r,
                ),
            ),
            uses,
        });
    }
}

/// What `find-dead-code` needs in addition to a normal translation.
#[derive(Debug, Clone, Default)]
pub struct ReachabilityLowering {
    /// Methods whose calls also execute the body of the method.
    pub inline: std::rc::Rc<HashSet<DefId>>,
    /// The spans of the statements after which Dafny captures the state.
    pub captured: HashSet<Span>,
    /// How often a loop head is visited. `None` abstracts a loop by its invariants.
    pub loop_unroll: Option<usize>,
}

/// Translate with captured states and call sites to inline. Normal verification never uses this,
/// so its Boogie output, its VCs and its cache keys do not depend on them.
#[must_use]
pub fn translate_for_reachability(
    program: &RewrittenProgram,
    opts: &DafnyOptions,
    lowering: ReachabilityLowering,
) -> BoogieProgram {
    let mut ctx = LowerCtx::new(program, opts);
    ctx.reachability = Some(lowering);
    finish_translation(ctx, opts)
}

#[must_use]
pub fn translate_to_boogie(program: &RewrittenProgram, opts: &DafnyOptions) -> BoogieProgram {
    finish_translation(LowerCtx::new(program, opts), opts)
}

/// The axiom of `find-dead-code --length-limit`.
#[must_use]
pub fn length_limit_axiom(limit: u32) -> BoogieDecl {
    let length = BoogieExpr::app("Seq#Length", vec![BoogieExpr::var("y")]);
    let bound = BoogieExpr::bin(
        crate::ir::ast::BBinOp::Le,
        length.clone(),
        BoogieExpr::int(i64::from(limit)),
    );
    BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("y".to_owned(), BoogieSort::Seq)],
            vec![vec![length]],
            None,
            bound,
        ),
        uses: vec!["Seq#Length".to_owned()],
    }
}

fn finish_translation(mut ctx: LowerCtx<'_>, opts: &DafnyOptions) -> BoogieProgram {
    decls::lower_all_declarations(&mut ctx);
    expr::ensure_partial_arrow_decls(&mut ctx);
    expr::ensure_nat_from_bv_decls(&mut ctx);
    ctx.declare_function_types();
    ctx.can_call.complete_type_axioms(&mut ctx.decls);
    ctx.can_call.complete_procs(&mut ctx.procs);
    for proc in &mut ctx.procs {
        intervals::assume_loop_bounds(proc, opts.disable_nonlinear_arithmetic);
        for command in &mut proc.body {
            if let BoogieCmd::AssumeWhere(expr) = command {
                let expr = std::mem::replace(expr, BoogieExpr::BoolLit(true));
                *command = BoogieCmd::Assume(expr);
            }
        }
        // Instantiate arithmetic definitions only after canCall: the alternative groupings
        // use the same operands and introduce no new source-level calls.
        if !opts.disable_nonlinear_arithmetic {
            for cmd in &mut proc.body {
                cmd.visit_mut(&mut |part| {
                    if let BoogieCmd::Assert(_, check) | BoogieCmd::Goal { whole: check, .. } = part
                    {
                        expr::instantiate_product_definitions(check);
                    }
                });
            }
        }
    }
    let prelude_text = if opts.bprint.is_some() {
        preprocess_prelude(opts.unicode_char, opts.prelude.as_deref())
    } else {
        String::new()
    };
    BoogieProgram {
        prelude_text,
        core_decl_count: ctx.core_decl_count,
        decls: ctx.decls,
        procs: ctx.procs,
        proof_deps: ctx.proof_deps,
    }
}

fn proof_obligation_success_desc(msg: &str) -> String {
    msg.strip_prefix("value does not satisfy the subset constraints of ")
        .map_or_else(
            || {
                if msg.contains("assertion could not be proved") {
                    "assertion always holds".to_owned()
                } else if msg.contains("postcondition") {
                    "postcondition always holds".to_owned()
                } else if msg.contains("precondition") {
                    "precondition always holds".to_owned()
                } else {
                    msg.replace("might not", "always")
                        .replace("could not", "always")
                        .replace("does not satisfy", "always satisfies")
                }
            },
            |rest| format!("value always satisfies the subset constraints of {rest}"),
        )
}

pub(crate) fn canonical_ty_key(ty: &Ty) -> String {
    match ty {
        Ty::Bool => "B".to_owned(),
        Ty::Int => "I".to_owned(),
        Ty::Nat => "N".to_owned(),
        Ty::Real => "R".to_owned(),
        Ty::Fp32 => "F32".to_owned(),
        Ty::Fp64 => "F64".to_owned(),
        Ty::Char => "C".to_owned(),
        Ty::Ordinal => "Ord".to_owned(),
        Ty::Field => "Fld".to_owned(),
        Ty::Error => "Err".to_owned(),
        Ty::BitVec(w) => format!("BV{w}"),
        Ty::Object { nullable } => format!("Obj({nullable})"),
        Ty::Seq(inner) => format!("Seq({})", canonical_ty_key(inner)),
        Ty::Set(inner) => format!("Set({})", canonical_ty_key(inner)),
        Ty::ISet(inner) => format!("ISet({})", canonical_ty_key(inner)),
        Ty::MultiSet(inner) => format!("MSet({})", canonical_ty_key(inner)),
        Ty::Ghost(inner) => format!("Ghost({})", canonical_ty_key(inner)),
        Ty::Map(k, v) => format!("Map({},{})", canonical_ty_key(k), canonical_ty_key(v)),
        Ty::IMap(k, v) => format!("IMap({},{})", canonical_ty_key(k), canonical_ty_key(v)),
        Ty::Array {
            dims,
            elem,
            nullable,
        } => format!("Arr({dims},{nullable},{})", canonical_ty_key(elem)),
        Ty::Tuple(es) => format!("Tup({})", canonical_ty_list_key(es)),
        Ty::Arrow { kind, params, ret } => format!(
            "Arrow({kind:?},{}->{})",
            canonical_ty_list_key(params),
            canonical_ty_key(ret)
        ),
        Ty::Datatype { id, args, .. } => {
            format!("Dt({},{})", id.0, canonical_ty_list_key(args))
        }
        Ty::Subset { id, base, args, .. } => format!(
            "Sub({},{},{})",
            id.0,
            canonical_ty_key(base),
            canonical_ty_list_key(args)
        ),
        Ty::Newtype { id, base, .. } => format!("Nt({},{})", id.0, canonical_ty_key(base)),
        Ty::Opaque { id, args, .. } => {
            format!("Op({},{})", id.0, canonical_ty_list_key(args))
        }
        Ty::Class {
            id, args, nullable, ..
        } => format!("Cls({},{nullable},{})", id.0, canonical_ty_list_key(args)),
        Ty::Trait {
            id, args, nullable, ..
        } => format!("Tr({},{nullable},{})", id.0, canonical_ty_list_key(args)),
        Ty::TypeParam { id, .. } => format!("Tp({id})"),
        Ty::Proxy(id) => format!("Px({id})"),
    }
}

pub(crate) fn canonical_ty_list_key(tys: &[Ty]) -> String {
    tys.iter()
        .map(canonical_ty_key)
        .collect::<Vec<_>>()
        .join(",")
}

fn ty_mentions_def(ty: &Ty, target: DefId) -> bool {
    match ty {
        Ty::Datatype { id, args, .. }
        | Ty::Opaque { id, args, .. }
        | Ty::Class { id, args, .. }
        | Ty::Trait { id, args, .. } => {
            *id == target || args.iter().any(|a| ty_mentions_def(a, target))
        }
        Ty::Subset { id, base, args, .. } => {
            *id == target
                || ty_mentions_def(base, target)
                || args.iter().any(|a| ty_mentions_def(a, target))
        }
        Ty::Newtype { id, base, .. } => *id == target || ty_mentions_def(base, target),
        Ty::Seq(inner)
        | Ty::Set(inner)
        | Ty::ISet(inner)
        | Ty::MultiSet(inner)
        | Ty::Ghost(inner)
        | Ty::Array { elem: inner, .. } => ty_mentions_def(inner, target),
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_mentions_def(k, target) || ty_mentions_def(v, target),
        Ty::Tuple(es) => es.iter().any(|e| ty_mentions_def(e, target)),
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(|p| ty_mentions_def(p, target)) || ty_mentions_def(ret, target)
        }
        _ => false,
    }
}

fn dt_is_self_recursive(dt: &DatatypeHir) -> bool {
    dt.ctors
        .iter()
        .any(|ctor| ctor.params.iter().any(|f| ty_mentions_def(&f.ty, dt.id)))
}

fn unwrap_ghost_ty(ty: &Ty) -> &Ty {
    let mut cur = ty;
    while let Ty::Ghost(inner) = cur {
        cur = inner;
    }
    cur
}

fn ty_is_concrete_without_opaque(ty: &Ty) -> bool {
    match ty {
        Ty::TypeParam { .. } | Ty::Error | Ty::Opaque { .. } | Ty::Proxy(_) => false,
        Ty::Datatype { args, .. } | Ty::Class { args, .. } | Ty::Trait { args, .. } => {
            args.iter().all(ty_is_concrete_without_opaque)
        }
        Ty::Subset { base, args, .. } => {
            ty_is_concrete_without_opaque(base) && args.iter().all(ty_is_concrete_without_opaque)
        }
        Ty::Newtype { base, .. }
        | Ty::Seq(base)
        | Ty::Set(base)
        | Ty::ISet(base)
        | Ty::MultiSet(base)
        | Ty::Ghost(base)
        | Ty::Array { elem: base, .. } => ty_is_concrete_without_opaque(base),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_is_concrete_without_opaque(k) && ty_is_concrete_without_opaque(v)
        }
        Ty::Tuple(elems) => elems.iter().all(ty_is_concrete_without_opaque),
        Ty::Arrow { params, ret, .. } => {
            params.iter().all(ty_is_concrete_without_opaque) && ty_is_concrete_without_opaque(ret)
        }
        _ => true,
    }
}

fn same_plain_concrete_ty(src: &Ty, dst: &Ty) -> bool {
    match (src, dst) {
        (
            Ty::Datatype {
                id: id1, args: a1, ..
            },
            Ty::Datatype {
                id: id2, args: a2, ..
            },
        ) => id1 == id2 && a1 == a2 && a1.iter().all(ty_is_concrete_without_opaque),
        (Ty::Tuple(e1), Ty::Tuple(e2)) => {
            e1.len() == e2.len() && e1 == e2 && e1.iter().all(ty_is_concrete_without_opaque)
        }
        (Ty::Seq(a), Ty::Seq(b))
        | (Ty::Set(a), Ty::Set(b))
        | (Ty::ISet(a), Ty::ISet(b))
        | (Ty::MultiSet(a), Ty::MultiSet(b)) => a == b && ty_is_concrete_without_opaque(a),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
            k1 == k2
                && v1 == v2
                && ty_is_concrete_without_opaque(k1)
                && ty_is_concrete_without_opaque(v1)
        }
        _ => false,
    }
}

/// Dafny writes the constraint of such a type into a `where` clause, and `$Is` for other types.
fn is_inline_constraint(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_newtype_and_subset_base(),
        Ty::Int | Ty::Nat | Ty::Real | Ty::BitVec(_) | Ty::Bool
    )
}

/// True for `[c] + [null]`. Under legacy `--type-system-refresh=false`, an update of this value,
/// and the same operation on maps, decide the type of the elements before the context does.
fn joins_null_display(e: &TypedExpr) -> bool {
    matches!(
        &e.kind,
        TypedExprKind::Binary { op: bayleaf_syntax::BinOp::Add, left, right }
            if left.is_null_display() != right.is_null_display()
    )
}
