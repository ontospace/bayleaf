use std::collections::{BTreeMap, HashSet};
use std::fmt::Write as _;
use std::sync::OnceLock;

use bayleaf_boogie::{BBinOp, BUnOp, BoogieDecl, BoogieExpr, BoogieSort, WIDE_NUMERAL_DIGITS};
use bayleaf_core::DafnyOptions;

use crate::prune::PrunedDecls;
use crate::smt2_fp::FloatOrder;
use crate::wp::VcPlan;

use crate::smt2_witness;

/// The control-flow function in a counterexample projection.
pub const DIAGNOSTIC_LABEL: &str = "ControlFlow";
/// Boogie assigns the last assertion label 1, then names its block,
/// then visits preceding assertions in reverse order.
pub const DIAGNOSTIC_BLOCK: i64 = 2;

const DEFAULT_ARITHMETIC: &str = "(set-option :smt.arith.solver 2)\n";

const BASE_Z3_OPTIONS: &str = "\
(set-option :print-success false)
(set-info :smt-lib-version 2.6)
(set-option :produce-models true)
(set-option :auto_config false)
(set-option :type_check true)
(set-option :smt.qi.eager_threshold 44)
(set-option :smt.delay_units true)
(set-option :model_evaluator.completion true)
(set-option :model.completion true)
(set-option :model.compact false)
(set-option :smt.case_split 3)
(set-option :smt.mbqi false)
(set-option :model.v2 true)
(set-option :pp.bv_literals false)
(set-option :smt.arith.solver 2)
";

const BASE_Z3_BATCH_OPTIONS: &str = "\
(set-option :print-success false)
(set-info :smt-lib-version 2.6)
(set-option :auto_config false)
(set-option :type_check true)
(set-option :smt.qi.eager_threshold 44)
(set-option :smt.delay_units true)
(set-option :smt.case_split 3)
(set-option :smt.mbqi false)
(set-option :pp.bv_literals false)
(set-option :smt.arith.solver 2)
";

/// The assertion about `tickleBool` comes from Boogie. Without an uninterpreted function, Z3 uses a
/// tactic for pure arithmetic that eliminates quantifiers: it proves formulas that Dafny rejects.
const CORE_SORTS_HEADER: &str = "\
(declare-sort DafnyBox 0)
(declare-sort DafnyTy 0)
(declare-sort DafnyLayer 0)
(declare-sort DafnyChar 0)
(declare-sort DafnySeq 0)
(declare-sort DafnyMap 0)
(declare-sort DafnyIMap 0)
(declare-sort DafnyDt 0)
(declare-sort DafnyHandle 0)
(declare-sort DafnyRef 0)
(declare-sort DafnyField 0)
";

/// Sets and the heap are not Z3 arrays. Like Boogie, they use uninterpreted functions so Z3's
/// array theory does not explode on frame conditions or quadratic `array-ext-ax` splits across
/// `Map#Domain` / set terms. Multisets and map elements stay arrays. Z3 selects the version of
/// `MapSelect` from the sort of the first argument.
const HEAP_THEORY: &str = "\
(declare-sort DafnyHeap 0)
(declare-sort DafnyFields 0)
(declare-fun MapSelect (DafnyHeap DafnyRef) DafnyFields)
(declare-fun MapStore (DafnyHeap DafnyRef DafnyFields) DafnyHeap)
(assert (forall ((v DafnyFields) (m DafnyHeap) (x DafnyRef)) (! (= (MapSelect (MapStore m x v) x) v) :weight 0)))
(assert (forall ((v DafnyFields) (m DafnyHeap) (x DafnyRef) (y DafnyRef)) (! (or (= x y) (= (MapSelect (MapStore m x v) y) (MapSelect m y))) :weight 0)))
(declare-fun MapSelect (DafnyFields DafnyField) DafnyBox)
(declare-fun MapStore (DafnyFields DafnyField DafnyBox) DafnyFields)
(assert (forall ((v DafnyBox) (m DafnyFields) (x DafnyField)) (! (= (MapSelect (MapStore m x v) x) v) :weight 0)))
(assert (forall ((v DafnyBox) (m DafnyFields) (x DafnyField) (y DafnyField)) (! (or (= x y) (= (MapSelect (MapStore m x v) y) (MapSelect m y))) :weight 0)))
";

/// `DafnySet` matches upstream Dafny's uninterpreted `Set` sort and `Set#IsMember`.
const SET_THEORY: &str = "\
(declare-sort DafnySet 0)
(declare-fun MapSelect (DafnySet DafnyBox) Bool)
";

/// `DafnyMultiSet` matches upstream Dafny's uninterpreted `MultiSet` sort so Z3's array theory
/// does not trigger quadratic `array-ext-ax` splits on `MultiSet#FromSeq(Seq#FromArray(...))`.
const MULTISET_THEORY: &str = "\
(declare-sort DafnyMultiSet 0)
(declare-fun MapSelect (DafnyMultiSet DafnyBox) Int)
";

/// The names of the array functions for the maps that stay arrays.
const ARRAY_MAPS: &str = "\
(define-fun MapSelect ((m (Array DafnyBox DafnyBox)) (x DafnyBox)) DafnyBox (select m x))
(define-fun MapStore ((m (Array DafnyBox DafnyBox)) (x DafnyBox) (v DafnyBox)) (Array DafnyBox DafnyBox) (store m x v))
";

/// Writes the definitions of the maps at `start` if the text after it uses them. The other queries
/// stay without them: an unused axiom or symbol changes the order of the proof search.
pub(super) fn insert_map_theories(out: &mut String, start: usize) {
    insert_theories(out, start);
    select_arithmetic_solver(out, false);
}

pub(super) fn insert_theories(out: &mut String, start: usize) {
    let uses = |name| out.get(start..).is_some_and(|text| text.contains(name));
    let (uses_heap, uses_sets, uses_multisets, uses_maps) = (
        uses("DafnyHeap"),
        uses("DafnySet"),
        uses("DafnyMultiSet"),
        uses("(Array DafnyBox "),
    );
    if uses_heap || uses_sets || uses_multisets || uses_maps {
        let mut prefix = String::with_capacity(
            usize::from(uses_heap) * HEAP_THEORY.len()
                + usize::from(uses_sets) * SET_THEORY.len()
                + usize::from(uses_multisets) * MULTISET_THEORY.len()
                + usize::from(uses_maps) * ARRAY_MAPS.len(),
        );
        if uses_heap {
            prefix.push_str(HEAP_THEORY);
        }
        if uses_sets {
            prefix.push_str(SET_THEORY);
        }
        if uses_multisets {
            prefix.push_str(MULTISET_THEORY);
        }
        if uses_maps {
            prefix.push_str(ARRAY_MAPS);
        }
        out.insert_str(start, &prefix);
    }
}

/// Solver 2 can return a false UNSAT for nonlinear integer VCs with
/// coefficients beyond the finite binary64 range. Select solver 6 well
/// before that range (including products of large operands), and for
/// fp.to_real + to_int, which can hit a solver 2 assertion. This selection
/// changes no formula. It must include local goals and shared declarations.
fn needs_robust_arithmetic(text: &str) -> bool {
    text.contains("(_ FloatingPoint") || has_wide_numeral(text)
}

pub(super) fn has_wide_numeral(text: &str) -> bool {
    text.len() >= WIDE_NUMERAL_DIGITS
        && (
            // A numeral in a quoted symbol or a long numeric suffix in a
            // member name does not change the arithmetic of the query.
            text.as_bytes()
                .split(|b| b.is_ascii_whitespace() || matches!(b, b'(' | b')'))
                .any(|token| {
                    if token.len() < WIDE_NUMERAL_DIGITS {
                        return false;
                    }
                    let token = token.strip_prefix(b"-").unwrap_or(token);
                    token.iter().all(|b| b.is_ascii_digit() || *b == b'.')
                        && token
                            .split(|b| *b == b'.')
                            .any(|n| n.len() >= WIDE_NUMERAL_DIGITS)
                })
                || text.split("(_ bv").skip(1).any(|suffix| {
                    suffix
                        .as_bytes()
                        .get(..WIDE_NUMERAL_DIGITS)
                        .is_some_and(|s| s.iter().all(u8::is_ascii_digit))
                })
        )
}

fn float_sort(sort: &BoogieSort) -> bool {
    matches!(sort, BoogieSort::Fp32 | BoogieSort::Fp64)
}

fn robust_term(term: &BoogieExpr) -> bool {
    use BoogieExpr as E;
    match term {
        E::BoolLit(_) | E::Var(_) => false,
        E::IntLit(n) | E::RealLit(n) | E::BvLit(n, _) => needs_robust_arithmetic(n),
        E::Fp32Lit(_) | E::Fp64Lit(_) => true,
        E::Unary(_, x)
        | E::BvZeroExtend(_, x)
        | E::BvExtract(_, _, x)
        | E::IntToBv(_, x)
        | E::BvToInt(x) => robust_term(x),
        E::ConstArray(a, b, x) => float_sort(a) || float_sort(b) || robust_term(x),
        E::App(_, xs) => xs.iter().any(robust_term),
        E::Binary(_, x, y) | E::Select(x, y) => robust_term(x) || robust_term(y),
        E::Ite(x, y, z) | E::Store(x, y, z) => robust_term(x) || robust_term(y) || robust_term(z),
        E::Let(defs, body) => defs.iter().any(|(_, e)| robust_term(e)) || robust_term(body),
        E::Quant {
            triggers,
            body,
            vars,
            ..
        } => {
            vars.iter().any(|(_, sort)| float_sort(sort))
                || triggers.iter().flatten().any(robust_term)
                || robust_term(body)
        }
    }
}

fn robust_decl(decl: &BoogieDecl) -> bool {
    match decl {
        BoogieDecl::Sort(_) => false,
        BoogieDecl::Const { sort, .. } => float_sort(sort),
        BoogieDecl::Function {
            params, ret, body, ..
        } => {
            float_sort(ret)
                || params.iter().any(|(_, ty)| float_sort(ty))
                || body.as_ref().is_some_and(robust_term)
        }
        BoogieDecl::Axiom { expr, .. }
        | BoogieDecl::GatedAxiom { expr, .. }
        | BoogieDecl::Definition { expr, .. } => robust_term(expr),
    }
}

/// Check the retained declarations and local terms *before* merging any
/// queries. Inspect a declaration once, without materializing SMT text.
pub(crate) fn robust_plans(plans: &[(VcPlan, PrunedDecls<'_>)], decl_count: usize) -> Vec<bool> {
    let mut seen = vec![None; decl_count];
    plans
        .iter()
        .map(|(plan, p)| {
            p.indices
                .iter()
                .zip(&p.decls)
                .any(|(&i, decl)| *seen[i].get_or_insert_with(|| robust_decl(decl)))
                || plan.dsa_vars.iter().any(|(_, sort)| float_sort(sort))
                || plan.bool_defs.iter().any(|(_, x)| robust_term(x))
                || robust_term(&plan.goal_formula)
                || plan.wp_goal.as_ref().is_some_and(robust_term)
        })
        .collect()
}

fn select_arithmetic_solver(out: &mut String, force: bool) {
    const LEGACY: &str = "(set-option :smt.arith.solver 2)";
    if force || needs_robust_arithmetic(out) {
        // The IntToBv prelude can repeat the default after solver options.
        // A trailing legacy setting must never undo the selection.
        while let Some(pos) = out.find(LEGACY) {
            out.replace_range(pos..pos + LEGACY.len(), "(set-option :smt.arith.solver 6)");
        }
    }
}

/// Boogie asserts this in each query. Without an uninterpreted function, Z3 selects a tactic that
/// eliminates quantifiers, and proves goals that Dafny does not prove.
const TICKLE_BOOL: &str = "\
(declare-fun tickleBool (Bool) Bool)
(assert (and (tickleBool true) (tickleBool false)))
";

/// Writes `TICKLE_BOOL` if `decls` do not already keep Z3 on its general solver. The other queries
/// stay as they are, because a new symbol changes the order of the proof search.
fn write_tickle_bool<'d>(out: &mut String, decls: impl Iterator<Item = &'d BoogieDecl>) {
    let (mut has_function, mut has_axiom) = (false, false);
    for decl in decls {
        has_function |= matches!(decl, BoogieDecl::Function { body: None, .. });
        has_axiom |= is_axiom(decl);
    }
    if !(has_function && has_axiom) {
        out.push_str(TICKLE_BOOL);
    }
}

const fn is_core_sort_name(name: &str) -> bool {
    matches!(
        name.as_bytes(),
        b"Box"
            | b"Ty"
            | b"LayerType"
            | b"char"
            | b"Seq"
            | b"Map"
            | b"IMap"
            | b"DatatypeType"
            | b"HandleType"
            | b"ref"
            | b"Field"
            | b"DafnyBox"
            | b"DafnyTy"
            | b"DafnyLayer"
            | b"DafnyChar"
            | b"DafnySeq"
            | b"DafnySet"
            | b"DafnyMap"
            | b"DafnyIMap"
            | b"DafnyDt"
            | b"DafnyHandle"
            | b"DafnyRef"
            | b"DafnyField"
            | b"DafnyHeap"
            | b"DafnyFields"
    )
}

/// Lazily caches rendered SMT-LIB2 lines per declaration in a [`BoogieProgram`](bayleaf_boogie::BoogieProgram).
pub struct DeclSmtCache<'a> {
    decls: &'a [BoogieDecl],
    rendered: Vec<OnceLock<String>>,
}

impl<'a> DeclSmtCache<'a> {
    #[must_use]
    pub fn new(decls: &'a [BoogieDecl]) -> Self {
        let mut rendered = Vec::with_capacity(decls.len());
        rendered.resize_with(decls.len(), OnceLock::new);
        Self { decls, rendered }
    }

    #[must_use]
    pub fn get(&self, idx: usize) -> &str {
        let Some(slot) = self.rendered.get(idx) else {
            return "";
        };
        slot.get_or_init(|| render_single_decl(&self.decls[idx]))
            .as_str()
    }

    fn entries(&self, indices: impl Iterator<Item = usize>) -> Vec<(&'a BoogieDecl, &str)> {
        indices
            .map(|idx| (&self.decls[idx], self.get(idx)))
            .collect()
    }
}

fn render_single_decl(decl: &BoogieDecl) -> String {
    let mut out = String::new();
    match decl {
        BoogieDecl::Sort(name) => {
            if !is_core_sort_name(name) {
                out.push_str("(declare-sort ");
                write_smt_sym(&mut out, name);
                out.push_str(" 0)\n");
            }
        }
        BoogieDecl::Const { name, sort, .. } => {
            out.push_str("(declare-const ");
            write_smt_sym(&mut out, name);
            out.push(' ');
            write_smt_sort(&mut out, sort);
            out.push_str(")\n");
        }
        BoogieDecl::Function {
            name,
            params,
            ret,
            body: None,
            ..
        } => {
            if name == "Real#FromInt" {
                out.push_str("(define-fun |Real#FromInt| ((x Int)) Real (to_real x))\n");
            } else if name == "Real#Floor" {
                out.push_str("(define-fun |Real#Floor| ((r Real)) Int (to_int r))\n");
            } else if let Some(def) = fp_smt_define_fun(name) {
                out.push_str(&def);
                out.push('\n');
            } else {
                out.push_str("(declare-fun ");
                write_smt_sym(&mut out, name);
                out.push_str(" (");
                for (i, (_, s)) in params.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    write_smt_sort(&mut out, s);
                }
                out.push_str(") ");
                write_smt_sort(&mut out, ret);
                out.push_str(")\n");
            }
        }
        BoogieDecl::Function {
            name,
            params,
            ret,
            body: Some(b),
            ..
        } => {
            out.push_str("(define-fun ");
            write_smt_sym(&mut out, name);
            out.push_str(" (");
            for (i, (n, s)) in params.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                out.push('(');
                write_smt_sym(&mut out, n);
                out.push(' ');
                write_smt_sort(&mut out, s);
                out.push(')');
            }
            out.push_str(") ");
            write_smt_sort(&mut out, ret);
            out.push(' ');
            write_smt_expr(&mut out, b);
            out.push_str(")\n");
        }
        BoogieDecl::Axiom { expr, .. }
        | BoogieDecl::Definition { expr, .. }
        | BoogieDecl::GatedAxiom { expr, .. } => {
            out.push_str("(assert ");
            write_smt_expr(&mut out, expr);
            out.push_str(")\n");
        }
    }
    out
}

/// A logged query that starts an incremental solver scope before loading its declarations.
pub const INCREMENTAL_SCOPE: &str = "(push 1)\n";

#[derive(Clone, Copy)]
pub(super) enum QueryMode {
    Single,
    Incremental,
    Batch,
}

fn write_header_options(out: &mut String, plan: &VcPlan, opts: &DafnyOptions) {
    write_header_options_inner(
        out,
        plan,
        opts,
        plan_uses_int_to_bv(plan),
        QueryMode::Single,
    );
}

fn write_header_options_inner(
    out: &mut String,
    plan: &VcPlan,
    opts: &DafnyOptions,
    uses_int_to_bv: bool,
    mode: QueryMode,
) {
    let for_batch = matches!(mode, QueryMode::Batch);
    let header = if for_batch {
        BASE_Z3_BATCH_OPTIONS
    } else {
        BASE_Z3_OPTIONS
    };
    // Dafny's AddImplementationWithAttributes applies its arithmetic solver
    // after the global prover options. Keep direct embedding overrides last.
    if opts.prover_arithmetic_option {
        out.push_str(header.trim_end_matches(DEFAULT_ARITHMETIC));
    } else {
        out.push_str(header);
        if let Some(n) = plan.arithmetic_solver {
            let _ = writeln!(out, "(set-option :smt.arith.solver {n})");
        }
    }
    if !for_batch && opts.needs_unsat_cores() && !plan.track_ids.is_empty() {
        out.push_str("(set-option :produce-unsat-cores true)\n");
    }
    if opts.disable_nonlinear_arithmetic {
        out.push_str("(set-option :smt.arith.nl false)\n");
    }

    if let Some(secs) = opts.effective_verification_time_limit(plan.time_limit) {
        let ms = secs.saturating_mul(1000);
        let _ = writeln!(out, "(set-option :timeout {ms})");
    }
    if let Some(rlimit) = plan.resource_limit.or(opts.resource_limit) {
        let _ = writeln!(out, "(set-option :rlimit {rlimit})");
    }
    if let Some(seed) = opts.random_seed {
        let _ = writeln!(out, "(set-option :smt.random_seed {seed})");
    }
    for bopt in &opts.boogie_options {
        if let Some(kv) = bopt
            .strip_prefix("/proverOpt:O:")
            .or_else(|| bopt.strip_prefix("-proverOpt:O:"))
        {
            if let Some((k, v)) = kv.split_once('=') {
                let _ = writeln!(out, "(set-option :{k} {v})");
            } else {
                let _ = writeln!(out, "(set-option :{kv} true)");
            }
        } else if let Some(secs_s) = bopt
            .strip_prefix("/timeLimit:")
            .or_else(|| bopt.strip_prefix("-timeLimit:"))
            && let Ok(secs) = secs_s.parse::<u64>()
        {
            let _ = writeln!(out, "(set-option :timeout {})", secs.saturating_mul(1000));
        } else if let Some(rl_s) = bopt
            .strip_prefix("/rlimit:")
            .or_else(|| bopt.strip_prefix("-rlimit:"))
            && let Ok(rl) = rl_s.parse::<u64>()
        {
            let _ = writeln!(out, "(set-option :rlimit {rl})");
        } else if let Some(seed_s) = bopt
            .strip_prefix("/randomSeed:")
            .or_else(|| bopt.strip_prefix("-randomSeed:"))
            && let Ok(seed) = seed_s.parse::<u64>()
        {
            let _ = writeln!(out, "(set-option :smt.random_seed {seed})");
        }
    }
    let mut has_arith_solver_opt = false;
    for raw_sopt in &opts.solver_options {
        let trimmed = raw_sopt.trim().trim_matches(|c| c == '"' || c == '\'');
        let sopt = trimmed.strip_prefix("O:").unwrap_or(trimmed);
        if sopt.is_empty()
            || bayleaf_core::config::is_prover_setting(trimmed)
            || sopt.contains('%')
            || sopt.contains('\'')
            || sopt.chars().any(char::is_whitespace)
        {
            continue;
        }
        if let Some((k, v)) = sopt.split_once('=') {
            if k == "smt.arith.solver" {
                has_arith_solver_opt = true;
            }
            let _ = writeln!(out, "(set-option :{k} {v})");
        } else {
            let _ = writeln!(out, "(set-option :{sopt} true)");
        }
    }
    if opts.prover_arithmetic_option {
        let n = plan.arithmetic_solver.unwrap_or(2);
        let _ = writeln!(out, "(set-option :smt.arith.solver {n})");
    } else if uses_int_to_bv && !has_arith_solver_opt && plan.arithmetic_solver.is_none() {
        out.push_str(DEFAULT_ARITHMETIC);
    }
    out.push('\n');
    if matches!(mode, QueryMode::Incremental) {
        out.push_str(INCREMENTAL_SCOPE);
    }
    out.push_str(CORE_SORTS_HEADER);
}

fn write_plan_tail(out: &mut String, plan: &VcPlan) {
    write_plan_tail_with_declared(out, plan, &HashSet::new());
}

fn write_plan_tail_with_declared(
    out: &mut String,
    plan: &VcPlan,
    already_declared: &HashSet<&str>,
) {
    for tid in &plan.track_ids {
        if !already_declared.contains(tid.as_str()) {
            out.push_str("(declare-const ");
            write_smt_sym(out, tid);
            out.push_str(" Bool)\n");
        }
    }
    for (vname, vsort) in &plan.dsa_vars {
        out.push_str("(declare-const ");
        write_smt_sym(out, vname);
        out.push(' ');
        write_smt_sort(out, vsort);
        out.push_str(")\n");
    }
    for (bname, _) in &plan.bool_defs {
        out.push_str("(declare-const ");
        write_smt_sym(out, bname);
        out.push_str(" Bool)\n");
    }
    for (bname, bdef) in &plan.bool_defs {
        out.push_str("(assert (= ");
        write_smt_sym(out, bname);
        out.push(' ');
        write_smt_expr(out, bdef);
        out.push_str("))\n");
    }
    out.push_str("(assert ");
    if let Some(goal) = smt2_witness::shared_goal(plan) {
        write_shared_goal(out, goal);
    } else {
        write_smt_expr(out, &plan.goal_formula);
    }
    out.push_str(")\n");
    for tid in &plan.track_ids {
        out.push_str("(assert (! ");
        write_smt_sym(out, tid);
        out.push_str(" :named __uc_");
        write_smt_sym(out, tid);
        out.push_str("))\n");
    }
    out.push_str("(check-sat)\n");
}

fn write_shared_goal(out: &mut String, goal: smt2_witness::SharedGoal<'_>) {
    // Every term copied below comes from the already emitted equations.
    // Pick a fresh bound name, including with respect to nullary functions.
    let mut index = "bayleaf_goal_index".to_owned();
    while out.contains(&index) {
        index.push('_');
    }
    out.push_str("(exists ((");
    write_smt_sym(out, &index);
    out.push_str(" Int)) (or");
    for name in goal.names {
        out.push(' ');
        if let Some(&(binder, body)) = goal.targets.get(name) {
            out.push_str("(and ");
            write_smt_sym(out, name);
            out.push_str(" (not (let ((");
            write_smt_sym(out, binder);
            out.push(' ');
            write_smt_sym(out, &index);
            out.push_str(")) ");
            write_smt_expr(out, body);
            out.push_str(")))");
        } else {
            write_smt_sym(out, name);
        }
    }
    out.push_str("))");
}

/// Emit every non-axiom declaration in dependency order: sorts, constants and their `distinct`
/// groups, uninterpreted functions, then defined functions (so order never breaks).
///
/// `shared` holds already-declared decls whose `unique` constants must join any `distinct` group
/// that `decls` extends.
fn write_decls_before_axioms<'d, T: AsRef<str>>(
    out: &mut String,
    decls: &[(&'d BoogieDecl, T)],
    shared: impl Iterator<Item = &'d BoogieDecl>,
) {
    let mut declared_sorts: HashSet<&str> = HashSet::new();
    for (decl, rendered) in decls {
        if let BoogieDecl::Sort(name) = decl
            && declared_sorts.insert(name.as_str())
        {
            out.push_str(rendered.as_ref());
        }
    }

    let mut distinct_by_sort: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (decl, rendered) in decls {
        if let BoogieDecl::Const {
            name, sort, unique, ..
        } = decl
        {
            out.push_str(rendered.as_ref());
            if *unique {
                let mut sname = String::new();
                write_smt_sort(&mut sname, sort);
                distinct_by_sort
                    .entry(sname)
                    .or_default()
                    .push(smt_sym(name));
            }
        }
    }
    if !distinct_by_sort.is_empty() {
        for decl in shared {
            if let BoogieDecl::Const {
                name,
                sort,
                unique: true,
                ..
            } = decl
            {
                let mut sname = String::new();
                write_smt_sort(&mut sname, sort);
                if let Some(group) = distinct_by_sort.get_mut(&sname) {
                    group.push(smt_sym(name));
                }
            }
        }
    }
    for syms in distinct_by_sort.values() {
        if syms.len() >= 2 {
            out.push_str("(assert (distinct ");
            for (i, sym) in syms.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                out.push_str(sym);
            }
            out.push_str("))\n");
        }
    }

    for (decl, rendered) in decls {
        if matches!(decl, BoogieDecl::Function { body: None, .. }) {
            out.push_str(rendered.as_ref());
        }
    }
    for (decl, rendered) in decls {
        if matches!(decl, BoogieDecl::Function { body: Some(_), .. }) {
            out.push_str(rendered.as_ref());
        }
    }
}

const fn is_axiom(decl: &BoogieDecl) -> bool {
    matches!(
        decl,
        BoogieDecl::Axiom { .. } | BoogieDecl::Definition { .. } | BoogieDecl::GatedAxiom { .. }
    )
}

fn write_decls<T: AsRef<str>>(out: &mut String, decls: &[(&BoogieDecl, T)]) {
    write_tickle_bool(out, decls.iter().map(|(decl, _)| *decl));
    write_decls_before_axioms(out, decls, std::iter::empty());
    for (decl, rendered) in decls {
        if is_axiom(decl) {
            out.push_str(rendered.as_ref());
        }
    }
}

/// Emit an axiom used by the batch members in `members`, guarding it by their selectors
/// unless it is a core axiom or shared by all `batch_len` members.
fn write_batch_axiom(
    out: &mut String,
    rendered: &str,
    members: &[usize],
    batch_len: usize,
    is_core: bool,
) {
    if batch_len == 1 || is_core || members.len() == batch_len {
        out.push_str(rendered);
    } else if let Some(inner) = rendered
        .strip_prefix("(assert ")
        .and_then(|s| s.strip_suffix(")\n"))
    {
        if members.len() == 1 {
            let _ = writeln!(out, "(assert (=> bayleaf_batch_{} {inner}))", members[0]);
        } else {
            out.push_str("(assert (=> (or");
            for &k in members {
                let _ = write!(out, " bayleaf_batch_{k}");
            }
            let _ = writeln!(out, ") {inner}))");
        }
    } else {
        out.push_str(rendered);
    }
}

/// Declare one selector per batch member and require exactly one of them.
fn write_batch_selectors(out: &mut String, batch_len: usize) {
    if batch_len <= 1 {
        return;
    }
    for k in 0..batch_len {
        let _ = writeln!(out, "(declare-const bayleaf_batch_{k} Bool)");
    }
    out.push_str("(assert (or");
    for k in 0..batch_len {
        let _ = write!(out, " bayleaf_batch_{k}");
    }
    out.push_str("))\n");
    for i in 0..batch_len {
        for j in (i + 1)..batch_len {
            let _ = writeln!(
                out,
                "(assert (not (and bayleaf_batch_{i} bayleaf_batch_{j})))"
            );
        }
    }
}

/// Emit each member's prefixed variables and definitions, then the selector-guarded goals.
fn write_batch_plans(out: &mut String, items: &[(&VcPlan, &PrunedDecls<'_>)]) {
    let mut prefixes = Vec::with_capacity(items.len());
    let mut local_sets = Vec::with_capacity(items.len());
    for (k, (plan, _)) in items.iter().enumerate() {
        let prefix = format!("b{k}_");
        let use_wp = plan.wp_goal.is_some() && plan.track_ids.is_empty();
        let mut locals: HashSet<&str> = HashSet::with_capacity(
            plan.dsa_vars.len() + if use_wp { 0 } else { plan.bool_defs.len() },
        );
        for (vname, _) in &plan.dsa_vars {
            locals.insert(vname.as_str());
        }
        for (vname, vsort) in &plan.dsa_vars {
            out.push_str("(declare-const ");
            write_smt_sym_prefixed(out, &prefix, vname);
            out.push(' ');
            write_smt_sort(out, vsort);
            out.push_str(")\n");
        }
        if !use_wp {
            for (bname, _) in &plan.bool_defs {
                locals.insert(bname.as_str());
            }
            for (bname, _) in &plan.bool_defs {
                out.push_str("(declare-const ");
                write_smt_sym_prefixed(out, &prefix, bname);
                out.push_str(" Bool)\n");
            }
            let mut shadowed = Vec::new();
            for (bname, bdef) in &plan.bool_defs {
                out.push_str("(assert (= ");
                write_smt_sym_prefixed(out, &prefix, bname);
                out.push(' ');
                write_smt_expr_prefixed(out, bdef, &prefix, &locals, &mut shadowed);
                out.push_str("))\n");
            }
        }
        prefixes.push(prefix);
        local_sets.push(locals);
    }

    let mut shadowed = Vec::new();
    if items.len() == 1 {
        let plan = items[0].0;
        let goal = plan
            .wp_goal
            .as_ref()
            .filter(|_| plan.track_ids.is_empty())
            .unwrap_or(&plan.goal_formula);
        out.push_str("(assert ");
        write_smt_expr_prefixed(out, goal, &prefixes[0], &local_sets[0], &mut shadowed);
        out.push_str(")\n(check-sat)\n");
    } else {
        for (k, (plan, _)) in items.iter().enumerate() {
            let goal = plan
                .wp_goal
                .as_ref()
                .filter(|_| plan.track_ids.is_empty())
                .unwrap_or(&plan.goal_formula);
            let _ = write!(out, "(assert (=> bayleaf_batch_{k} ");
            write_smt_expr_prefixed(out, goal, &prefixes[k], &local_sets[k], &mut shadowed);
            out.push_str("))\n");
        }
        out.push_str("(check-sat)\n");
    }
}

/// Emit a reusable SMT-LIB2 preamble for the declarations shared across a file's VCs.
///
/// Omits `:timeout` and `:rlimit` so callers apply per-check limits before pushing frames.
#[must_use]
pub fn emit_shared_preamble(
    shared_indices: &[usize],
    cache: &DeclSmtCache<'_>,
    opts: &DafnyOptions,
    force_robust_solver: bool,
) -> String {
    let mut out = String::with_capacity(65_536);
    out.push_str(BASE_Z3_BATCH_OPTIONS);
    if opts.disable_nonlinear_arithmetic {
        out.push_str("(set-option :smt.arith.nl false)\n");
    }
    out.push('\n');
    out.push_str(CORE_SORTS_HEADER);
    out.push_str(HEAP_THEORY);
    out.push_str(SET_THEORY);
    out.push_str(MULTISET_THEORY);
    out.push_str(ARRAY_MAPS);

    write_decls(&mut out, &cache.entries(shared_indices.iter().copied()));
    select_arithmetic_solver(&mut out, force_robust_solver);
    out
}

fn write_delta_decls<S: std::hash::BuildHasher>(
    out: &mut String,
    items: &[(&VcPlan, &PrunedDecls<'_>)],
    shared_set: &HashSet<usize, S>,
    shared_indices: &[usize],
    cache: &DeclSmtCache<'_>,
    core_decl_count: usize,
) {
    let mut decl_members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (k, (_, pruned)) in items.iter().enumerate() {
        for &idx in &pruned.indices {
            if !shared_set.contains(&idx) {
                decl_members.entry(idx).or_default().push(k);
            }
        }
    }

    write_decls_before_axioms(
        out,
        &cache.entries(decl_members.keys().copied()),
        shared_indices.iter().map(|&idx| &cache.decls[idx]),
    );
    for (&idx, members) in &decl_members {
        if is_axiom(&cache.decls[idx]) {
            write_batch_axiom(
                out,
                cache.get(idx),
                members,
                items.len(),
                idx < core_decl_count,
            );
        }
    }
}

/// Emit a batched SMT-LIB2 delta containing only declarations absent from `shared_indices`.
#[must_use]
pub fn emit_batched_smt2_delta<S: std::hash::BuildHasher>(
    items: &[(&VcPlan, &PrunedDecls<'_>)],
    shared_set: &HashSet<usize, S>,
    shared_indices: &[usize],
    cache: &DeclSmtCache<'_>,
    core_decl_count: usize,
) -> String {
    debug_assert!(!items.is_empty());
    let mut out = String::with_capacity(8_192);
    write_batch_selectors(&mut out, items.len());
    write_delta_decls(
        &mut out,
        items,
        shared_set,
        shared_indices,
        cache,
        core_decl_count,
    );
    write_batch_plans(&mut out, items);
    out
}

/// Emit a single-VC SMT-LIB2 delta containing only declarations absent from `shared_indices`.
#[must_use]
pub fn emit_vc_delta_smt2<S: std::hash::BuildHasher>(
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
    shared_set: &HashSet<usize, S>,
    shared_indices: &[usize],
    cache: &DeclSmtCache<'_>,
) -> String {
    let mut out = String::with_capacity(8_192);
    let delta_indices: Vec<usize> = pruned
        .indices
        .iter()
        .copied()
        .filter(|idx| !shared_set.contains(idx))
        .collect();
    write_decls_before_axioms(
        &mut out,
        &cache.entries(delta_indices.iter().copied()),
        shared_indices.iter().map(|&idx| &cache.decls[idx]),
    );
    for idx in delta_indices {
        if is_axiom(&cache.decls[idx]) {
            write_batch_axiom(&mut out, cache.get(idx), &[0], 1, false);
        }
    }
    write_plan_tail(&mut out, plan);
    out
}

/// Emit the polarity-pure backward WP SMT-LIB2 script for `plan`, when available.
///
/// The script is `unsat` iff every assertion in `plan` holds; it omits `bool_defs` and
/// `bayleaf_fail_*` bi-implications, keeping quantifier polarities pure for Z3.
#[must_use]
pub fn emit_wp_smt2_cached(
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
    cache: &DeclSmtCache<'_>,
    opts: &DafnyOptions,
) -> Option<String> {
    if !plan.track_ids.is_empty() {
        return None;
    }
    let wp_goal = plan.wp_goal.as_ref()?;
    let prefix = query_prefix(plan, pruned, cache, opts, QueryMode::Single);
    Some(finish_wp(prefix, wp_goal))
}

/// Project only the comparison theory of the same backward WP. The complete
/// VC and every counterexample query always use the original declarations.
pub(super) fn fp_order_wp(
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
    cache: &DeclSmtCache<'_>,
    opts: &DafnyOptions,
) -> Option<String> {
    if !plan.track_ids.is_empty()
        || plan.resource_limit.is_some()
        || !pruned.decls.iter().any(|decl| FloatOrder::needed(decl))
    {
        return None;
    }
    let goal = plan.wp_goal.as_ref()?;
    let mut projection = FloatOrder::default();
    let decls: Vec<_> = pruned
        .indices
        .iter()
        .zip(&pruned.decls)
        .map(|(&idx, &decl)| (decl, projection.render(decl, cache.get(idx))))
        .collect();
    // The prelude can have existential witnesses for sets and maps even
    // when the program has none. Select the solver mode from the typed VC.
    let mode = if crate::wp::plan_has_exists(plan) {
        QueryMode::Single
    } else {
        QueryMode::Incremental
    };
    Some(finish_wp(prefix_with_decls(plan, &decls, opts, mode), goal))
}

fn finish_wp((mut out, start): (String, usize), wp_goal: &BoogieExpr) -> String {
    out.push_str("(assert ");
    write_smt_expr(&mut out, wp_goal);
    out.push_str(")\n(check-sat)\n");
    insert_map_theories(&mut out, start);
    out
}

pub(super) fn query_prefix(
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
    cache: &DeclSmtCache<'_>,
    opts: &DafnyOptions,
    mode: QueryMode,
) -> (String, usize) {
    let decls: Vec<_> = pruned
        .indices
        .iter()
        .zip(&pruned.decls)
        .map(|(&idx, &decl)| (decl, cache.get(idx)))
        .collect();
    prefix_with_decls(plan, &decls, opts, mode)
}

fn prefix_with_decls<T: AsRef<str>>(
    plan: &VcPlan,
    decls: &[(&BoogieDecl, T)],
    opts: &DafnyOptions,
    mode: QueryMode,
) -> (String, usize) {
    let mut out = String::with_capacity(32_768);
    write_header_options_inner(&mut out, plan, opts, plan_uses_int_to_bv(plan), mode);
    let start = out.len();
    write_decls(&mut out, decls);
    for (vname, vsort) in &plan.dsa_vars {
        out.push_str("(declare-const ");
        write_smt_sym(&mut out, vname);
        out.push(' ');
        write_smt_sort(&mut out, vsort);
        out.push_str(")\n");
    }
    (out, start)
}

#[must_use]
pub fn emit_smt2_cached(
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
    cache: &DeclSmtCache<'_>,
    opts: &DafnyOptions,
) -> String {
    let mut out = String::with_capacity(32_768);
    write_header_options(&mut out, plan, opts);
    let start = out.len();
    let decls: Vec<_> = pruned
        .indices
        .iter()
        .zip(&pruned.decls)
        .map(|(&idx, &decl)| (decl, cache.get(idx)))
        .collect();
    if opts.needs_unsat_cores() && !plan.track_ids.is_empty() {
        let mut declared_tids: HashSet<&str> = HashSet::new();
        write_tickle_bool(&mut out, decls.iter().map(|(decl, _)| *decl));
        write_decls_before_axioms(&mut out, &decls, std::iter::empty());
        for (decl, rendered) in &decls {
            if let BoogieDecl::Definition {
                expr,
                track_id: Some(tid),
                ..
            } = decl
            {
                if declared_tids.insert(tid.as_str()) {
                    out.push_str("(declare-const ");
                    write_smt_sym(&mut out, tid);
                    out.push_str(" Bool)\n");
                }
                out.push_str("(assert (=> ");
                write_smt_sym(&mut out, tid);
                out.push(' ');
                write_smt_expr(&mut out, expr);
                out.push_str("))\n");
            } else if is_axiom(decl) {
                out.push_str(rendered);
            }
        }
        write_plan_tail_with_declared(&mut out, plan, &declared_tids);
    } else {
        write_decls(&mut out, &decls);
        write_plan_tail(&mut out, plan);
    }
    insert_map_theories(&mut out, start);
    out
}

/// Emit a single batched SMT-LIB2 query with selector booleans guarding non-shared user axioms.
///
/// Sound for `UNSAT`: if this query is `UNSAT`, every VC in `items` is guaranteed `UNSAT` under
/// its own pruned axioms (a user axiom from member `j` never leaks into member `i`).
#[must_use]
pub fn emit_batched_smt2(
    items: &[(&VcPlan, &PrunedDecls<'_>)],
    cache: &DeclSmtCache<'_>,
    core_decl_count: usize,
    opts: &DafnyOptions,
) -> String {
    debug_assert!(!items.is_empty());
    let mut out = String::with_capacity(65_536);
    let any_int_to_bv = items.iter().any(|(p, _)| plan_uses_int_to_bv(p));
    write_header_options_inner(&mut out, items[0].0, opts, any_int_to_bv, QueryMode::Batch);
    let start = out.len();

    let mut decl_members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (k, (_, pruned)) in items.iter().enumerate() {
        for &idx in &pruned.indices {
            decl_members.entry(idx).or_default().push(k);
        }
    }

    write_tickle_bool(&mut out, decl_members.keys().map(|&idx| &cache.decls[idx]));
    write_batch_selectors(&mut out, items.len());
    write_decls_before_axioms(
        &mut out,
        &cache.entries(decl_members.keys().copied()),
        std::iter::empty(),
    );
    for (&idx, members) in &decl_members {
        if is_axiom(&cache.decls[idx]) {
            write_batch_axiom(
                &mut out,
                cache.get(idx),
                members,
                items.len(),
                idx < core_decl_count,
            );
        }
    }
    write_batch_plans(&mut out, items);
    insert_map_theories(&mut out, start);
    out
}

#[must_use]
pub fn emit_smt2(plan: &VcPlan, pruned: &PrunedDecls<'_>, opts: &DafnyOptions) -> String {
    let mut out = String::with_capacity(16_384);
    write_header_options(&mut out, plan, opts);
    let start = out.len();
    let decls: Vec<_> = pruned
        .decls
        .iter()
        .map(|&decl| (decl, render_single_decl(decl)))
        .collect();
    write_decls(&mut out, &decls);
    write_plan_tail(&mut out, plan);
    insert_map_theories(&mut out, start);
    out
}

#[must_use]
pub fn smt_sym(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 4);
    write_smt_sym(&mut out, raw);
    out
}

pub fn write_smt_sym(out: &mut String, raw: &str) {
    let bare_ok = !raw.is_empty()
        && !raw.bytes().next().is_some_and(|b| b.is_ascii_digit())
        && raw
            .bytes()
            .all(|b| matches!(b, b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_'))
        && !is_smt2_reserved(raw);
    if bare_ok {
        out.push_str(raw);
    } else {
        out.push('|');
        for ch in raw.chars() {
            match ch {
                '$' => out.push_str("$$"),
                '|' => out.push_str("$7c"),
                '\\' => out.push_str("$5c"),
                _ => out.push(ch),
            }
        }
        out.push('|');
    }
}

fn write_smt_sym_prefixed(out: &mut String, prefix: &str, raw: &str) {
    let bare_ok = !prefix.is_empty()
        && !prefix.bytes().next().is_some_and(|b| b.is_ascii_digit())
        && prefix
            .bytes()
            .chain(raw.bytes())
            .all(|b| matches!(b, b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_'));
    if bare_ok {
        out.push_str(prefix);
        out.push_str(raw);
    } else {
        out.push('|');
        for ch in prefix.chars().chain(raw.chars()) {
            match ch {
                '$' => out.push_str("$$"),
                '|' => out.push_str("$7c"),
                '\\' => out.push_str("$5c"),
                _ => out.push(ch),
            }
        }
        out.push('|');
    }
}

fn is_smt2_reserved(s: &str) -> bool {
    matches!(
        s,
        "_" | "!"
            | "par"
            | "match"
            | "true"
            | "false"
            | "not"
            | "and"
            | "or"
            | "xor"
            | "ite"
            | "let"
            | "forall"
            | "exists"
            | "as"
            | "div"
            | "mod"
            | "abs"
            | "distinct"
            | "Bool"
            | "Int"
            | "Real"
            | "Array"
            | "BitVec"
            | "to_real"
            | "to_int"
            | "is_int"
            | "select"
            | "MapSelect"
            | "store"
            | "MapStore"
            | "const"
            | "bvadd"
            | "bvsub"
            | "bvmul"
            | "bvudiv"
            | "bvurem"
            | "bvand"
            | "bvor"
            | "bvxor"
            | "bvshl"
            | "bvlshr"
            | "bvult"
            | "bvule"
            | "bvugt"
            | "bvuge"
            | "bvnot"
            | "bvneg"
            | "bv2nat"
            | "int2bv"
            | "extract"
            | "zero_extend"
            | "sign_extend"
            | "assert"
            | "check-sat"
            | "declare-fun"
            | "declare-const"
            | "declare-sort"
            | "define-fun"
            | "set-option"
            | "set-info"
            | "set-logic"
            | "push"
            | "pop"
            | "reset"
            | "exit"
            | "echo"
            | "get-value"
            | "get-model"
            | "get-info"
            | "get-assignment"
            | "get-assertions"
            | "get-proof"
            | "get-unsat-core"
    )
}

fn write_smt_sort(out: &mut String, sort: &BoogieSort) {
    match sort {
        BoogieSort::Bool => out.push_str("Bool"),
        BoogieSort::Int => out.push_str("Int"),
        BoogieSort::Char => out.push_str("DafnyChar"),
        BoogieSort::Real => out.push_str("Real"),
        BoogieSort::Fp32 => out.push_str("(_ FloatingPoint 8 24)"),
        BoogieSort::Fp64 => out.push_str("(_ FloatingPoint 11 53)"),
        BoogieSort::BitVec(w) => {
            let _ = write!(out, "(_ BitVec {w})");
        }
        BoogieSort::Box => out.push_str("DafnyBox"),
        BoogieSort::LayerType => out.push_str("DafnyLayer"),
        BoogieSort::Seq => out.push_str("DafnySeq"),
        BoogieSort::Set => out.push_str("DafnySet"),
        BoogieSort::MultiSet => out.push_str("DafnyMultiSet"),
        BoogieSort::Map => out.push_str("DafnyMap"),
        BoogieSort::Datatype => out.push_str("DafnyDt"),
        BoogieSort::Handle => out.push_str("DafnyHandle"),
        BoogieSort::Ref => out.push_str("DafnyRef"),
        BoogieSort::Field => out.push_str("DafnyField"),
        BoogieSort::Heap => out.push_str("DafnyHeap"),
        BoogieSort::Named(s) => {
            if s == "(Array Box Box)" {
                out.push_str("(Array DafnyBox DafnyBox)");
            } else if s.starts_with('(') {
                out.push_str(s);
            } else {
                write_smt_sym(out, s);
            }
        }
    }
}

pub(super) fn write_smt_expr(out: &mut String, expr: &BoogieExpr) {
    write_smt_expr_prefixed(out, expr, "", &HashSet::new(), &mut Vec::new());
}

/// Z3 expands SMT lets before validating a pattern. A syntactically simple
/// variable in the pattern can therefore stand for a forbidden expression.
struct SmtBinding<'a> {
    name: &'a str,
    canonical_index: Option<usize>,
    forbidden_in_pattern: bool,
}

// All source and lowered symbols pass through write_smt_sym, which doubles
// dollars. A single dollar followed by a letter cannot collide with one.
fn write_quantifier_binder(out: &mut String, index: usize) {
    let _ = write!(out, "|$bayleaf_bound_{index}|");
}

fn is_valid_smt_pattern(expr: &BoogieExpr, scope: &[SmtBinding<'_>]) -> bool {
    match expr {
        BoogieExpr::App(_, args) => {
            !args.is_empty() && !args.iter().any(|e| has_forbidden_pattern_node(e, scope))
        }
        BoogieExpr::Select(a, i) => {
            !has_forbidden_pattern_node(a, scope) && !has_forbidden_pattern_node(i, scope)
        }
        _ => false,
    }
}

fn has_forbidden_pattern_node(expr: &BoogieExpr, scope: &[SmtBinding<'_>]) -> bool {
    match expr {
        BoogieExpr::Quant { .. } | BoogieExpr::Let(_, _) | BoogieExpr::Ite(_, _, _) => true,
        BoogieExpr::Unary(op, e) => {
            matches!(op, BUnOp::Not) || has_forbidden_pattern_node(e, scope)
        }
        BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => has_forbidden_pattern_node(e, scope),
        BoogieExpr::Binary(op, l, r) => {
            matches!(
                op,
                BBinOp::And
                    | BBinOp::Or
                    | BBinOp::Implies
                    | BBinOp::Equiv
                    | BBinOp::Eq
                    | BBinOp::Neq
                    | BBinOp::Lt
                    | BBinOp::Le
                    | BBinOp::Gt
                    | BBinOp::Ge
                    | BBinOp::BvULt
                    | BBinOp::BvULe
                    | BBinOp::BvUGt
                    | BBinOp::BvUGe
            ) || has_forbidden_pattern_node(l, scope)
                || has_forbidden_pattern_node(r, scope)
        }
        BoogieExpr::App(_, args) => args.iter().any(|e| has_forbidden_pattern_node(e, scope)),
        BoogieExpr::Select(a, i) => {
            has_forbidden_pattern_node(a, scope) || has_forbidden_pattern_node(i, scope)
        }
        BoogieExpr::Store(a, i, v) => {
            has_forbidden_pattern_node(a, scope)
                || has_forbidden_pattern_node(i, scope)
                || has_forbidden_pattern_node(v, scope)
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(_, _) => false,
        BoogieExpr::Var(name) => scope
            .iter()
            .rev()
            .find(|bound| bound.name == name)
            .is_some_and(|bound| bound.forbidden_in_pattern),
    }
}

fn plan_uses_int_to_bv(plan: &VcPlan) -> bool {
    expr_uses_int_to_bv(&plan.goal_formula)
        || plan
            .bool_defs
            .iter()
            .any(|(_, def)| expr_uses_int_to_bv(def))
}

fn expr_uses_int_to_bv(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::IntToBv(_, _) => true,
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::ConstArray(_, _, e) => expr_uses_int_to_bv(e),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            expr_uses_int_to_bv(l) || expr_uses_int_to_bv(r)
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            expr_uses_int_to_bv(c) || expr_uses_int_to_bv(t) || expr_uses_int_to_bv(e)
        }
        BoogieExpr::App(_, args) => args.iter().any(expr_uses_int_to_bv),
        BoogieExpr::Let(binds, body) => {
            binds.iter().any(|(_, v)| expr_uses_int_to_bv(v)) || expr_uses_int_to_bv(body)
        }
        BoogieExpr::Quant { triggers, body, .. } => {
            expr_uses_int_to_bv(body) || triggers.iter().flatten().any(expr_uses_int_to_bv)
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(_, _)
        | BoogieExpr::Var(_) => false,
    }
}

#[allow(clippy::too_many_lines)]
fn write_smt_expr_prefixed<'a>(
    out: &mut String,
    expr: &'a BoogieExpr,
    prefix: &str,
    locals: &HashSet<&str>,
    shadowed: &mut Vec<SmtBinding<'a>>,
) {
    match expr {
        BoogieExpr::BoolLit(b) => out.push_str(if *b { "true" } else { "false" }),
        BoogieExpr::IntLit(s) | BoogieExpr::RealLit(s) => out.push_str(s),
        BoogieExpr::Fp32Lit(bits) => {
            let sign = (bits >> 31) & 1;
            let exp = (bits >> 23) & 0xFF;
            let sig = bits & 0x7F_FFFF;
            let _ = write!(out, "(fp #b{sign} #b{exp:08b} #b{sig:023b})");
        }
        BoogieExpr::Fp64Lit(bits) => {
            let sign = (bits >> 63) & 1;
            let exp = (bits >> 52) & 0x7FF;
            let sig = bits & 0x000F_FFFF_FFFF_FFFF;
            let _ = write!(out, "(fp #b{sign} #b{exp:011b} #b{sig:052b})");
        }
        BoogieExpr::BvLit(val, w) => {
            let _ = write!(out, "(_ bv{val} {w})");
        }
        BoogieExpr::BvZeroExtend(k, inner) => {
            let _ = write!(out, "((_ zero_extend {k}) ");
            write_smt_expr_prefixed(out, inner, prefix, locals, shadowed);
            out.push(')');
        }
        BoogieExpr::BvExtract(hi, lo, inner) => {
            let _ = write!(out, "((_ extract {hi} {lo}) ");
            write_smt_expr_prefixed(out, inner, prefix, locals, shadowed);
            out.push(')');
        }
        BoogieExpr::BvToInt(inner) => {
            out.push_str("(bv2nat ");
            write_smt_expr_prefixed(out, inner, prefix, locals, shadowed);
            out.push(')');
        }
        BoogieExpr::IntToBv(w, inner) => {
            let _ = write!(out, "((_ int2bv {w}) ");
            write_smt_expr_prefixed(out, inner, prefix, locals, shadowed);
            out.push(')');
        }
        BoogieExpr::Var(name) => match shadowed.iter().rev().find(|bound| bound.name == name) {
            Some(SmtBinding {
                canonical_index: Some(index),
                ..
            }) => write_quantifier_binder(out, *index),
            None if locals.contains(name.as_str()) => write_smt_sym_prefixed(out, prefix, name),
            _ => write_smt_sym(out, name),
        },
        BoogieExpr::App(name, args) => {
            if args.is_empty() {
                write_smt_sym(out, name);
            } else {
                out.push('(');
                write_smt_sym(out, name);
                for a in args {
                    out.push(' ');
                    write_smt_expr_prefixed(out, a, prefix, locals, shadowed);
                }
                out.push(')');
            }
        }
        BoogieExpr::Unary(op, inner) => {
            out.push_str(match op {
                BUnOp::Not => "(not ",
                BUnOp::Neg => "(- ",
                BUnOp::BvNot => "(bvnot ",
                BUnOp::BvNeg => "(bvneg ",
            });
            write_smt_expr_prefixed(out, inner, prefix, locals, shadowed);
            out.push(')');
        }
        // The goal of a long method is a chain with thousands of operands.
        BoogieExpr::Binary(BBinOp::Or, ..) => {
            let mut operands = Vec::new();
            let mut first = expr;
            while let BoogieExpr::Binary(BBinOp::Or, l, r) = first {
                out.push_str("(or ");
                operands.push(r);
                first = l;
            }
            write_smt_expr_prefixed(out, first, prefix, locals, shadowed);
            for operand in operands.into_iter().rev() {
                out.push(' ');
                write_smt_expr_prefixed(out, operand, prefix, locals, shadowed);
                out.push(')');
            }
        }
        BoogieExpr::Binary(op, l, r) => {
            let sym = match op {
                BBinOp::Equiv | BBinOp::Eq => "=",
                BBinOp::Implies => "=>",
                BBinOp::And => "and",
                BBinOp::Or => "or",
                BBinOp::Neq => "distinct",
                BBinOp::Lt => "<",
                BBinOp::Le => "<=",
                BBinOp::Gt => ">",
                BBinOp::Ge => ">=",
                BBinOp::Add => "+",
                BBinOp::Sub => "-",
                BBinOp::Mul => "*",
                BBinOp::Div => "div",
                BBinOp::RealDiv => "/",
                BBinOp::Mod => "mod",
                BBinOp::BvAdd => "bvadd",
                BBinOp::BvSub => "bvsub",
                BBinOp::BvMul => "bvmul",
                BBinOp::BvUDiv => "bvudiv",
                BBinOp::BvURem => "bvurem",
                BBinOp::BvAnd => "bvand",
                BBinOp::BvOr => "bvor",
                BBinOp::BvXor => "bvxor",
                BBinOp::BvShl => "bvshl",
                BBinOp::BvLShr => "bvlshr",
                BBinOp::BvULt => "bvult",
                BBinOp::BvULe => "bvule",
                BBinOp::BvUGt => "bvugt",
                BBinOp::BvUGe => "bvuge",
            };
            out.push('(');
            out.push_str(sym);
            out.push(' ');
            write_smt_expr_prefixed(out, l, prefix, locals, shadowed);
            out.push(' ');
            write_smt_expr_prefixed(out, r, prefix, locals, shadowed);
            out.push(')');
        }
        BoogieExpr::Ite(c, t, e) => {
            out.push_str("(ite ");
            write_smt_expr_prefixed(out, c, prefix, locals, shadowed);
            out.push(' ');
            write_smt_expr_prefixed(out, t, prefix, locals, shadowed);
            out.push(' ');
            write_smt_expr_prefixed(out, e, prefix, locals, shadowed);
            out.push(')');
        }
        BoogieExpr::Select(arr, idx) => {
            out.push_str("(MapSelect ");
            write_smt_expr_prefixed(out, arr, prefix, locals, shadowed);
            out.push(' ');
            write_smt_expr_prefixed(out, idx, prefix, locals, shadowed);
            out.push(')');
        }
        BoogieExpr::Store(arr, idx, val) => {
            out.push_str("(MapStore ");
            write_smt_expr_prefixed(out, arr, prefix, locals, shadowed);
            out.push(' ');
            write_smt_expr_prefixed(out, idx, prefix, locals, shadowed);
            out.push(' ');
            write_smt_expr_prefixed(out, val, prefix, locals, shadowed);
            out.push(')');
        }
        BoogieExpr::ConstArray(idx_sort, val_sort, val) => {
            out.push_str("((as const (Array ");
            write_smt_sort(out, idx_sort);
            out.push(' ');
            write_smt_sort(out, val_sort);
            out.push_str(")) ");
            write_smt_expr_prefixed(out, val, prefix, locals, shadowed);
            out.push(')');
        }
        BoogieExpr::Let(binds, body) => {
            out.push_str("(let (");
            for (i, (n, v)) in binds.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                out.push('(');
                write_smt_sym(out, n);
                out.push(' ');
                write_smt_expr_prefixed(out, v, prefix, locals, shadowed);
                out.push(')');
            }
            out.push_str(") ");
            let prev = shadowed.len();
            // The bindings of one SMT let are simultaneous. Resolve every
            // right-hand side in the outer scope, even if a name is reused.
            for (name, value) in binds {
                let forbidden_in_pattern = has_forbidden_pattern_node(value, &shadowed[..prev]);
                shadowed.push(SmtBinding {
                    name,
                    canonical_index: None,
                    forbidden_in_pattern,
                });
            }
            write_smt_expr_prefixed(out, body, prefix, locals, shadowed);
            shadowed.truncate(prev);
            out.push(')');
        }
        BoogieExpr::Quant {
            is_forall,
            vars,
            triggers,
            weight,
            body,
        } => {
            if vars.is_empty() {
                write_smt_expr_prefixed(out, body, prefix, locals, shadowed);
                return;
            }
            out.push_str(if *is_forall { "(forall (" } else { "(exists (" });
            // Z3's quantifier simplification is sensitive to binder names.
            // Use the same names for alpha-equivalent assertions and assumptions.
            let prev = shadowed.len();
            for (i, (name, sort)) in vars.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                out.push('(');
                write_quantifier_binder(out, prev + i);
                out.push(' ');
                write_smt_sort(out, sort);
                out.push(')');
                shadowed.push(SmtBinding {
                    name,
                    canonical_index: Some(prev + i),
                    forbidden_in_pattern: false,
                });
            }
            out.push_str(") ");
            let valid_triggers: Vec<&[BoogieExpr]> = triggers
                .iter()
                .filter_map(|tg| {
                    if !tg.is_empty() && tg.iter().all(|term| is_valid_smt_pattern(term, shadowed))
                    {
                        Some(tg.as_slice())
                    } else {
                        None
                    }
                })
                .collect();
            if !valid_triggers.is_empty() || weight.is_some() {
                out.push_str("(! ");
                write_smt_expr_prefixed(out, body, prefix, locals, shadowed);
                if let Some(w) = weight {
                    let _ = write!(out, " :weight {w}");
                }
                for tg in valid_triggers {
                    out.push_str(" :pattern (");
                    for (i, t) in tg.iter().enumerate() {
                        if i > 0 {
                            out.push(' ');
                        }
                        write_smt_expr_prefixed(out, t, prefix, locals, shadowed);
                    }
                    out.push(')');
                }
                out.push(')');
            } else {
                write_smt_expr_prefixed(out, body, prefix, locals, shadowed);
            }
            shadowed.truncate(prev);
            out.push(')');
        }
    }
}

fn fp_smt_define_fun(name: &str) -> Option<String> {
    match name {
        "real_to_fp32_RNE" => {
            return Some(
                "(define-fun |real_to_fp32_RNE| ((r Real)) (_ FloatingPoint 8 24) ((_ to_fp 8 24) RNE r))".to_owned(),
            );
        }
        "real_to_fp64_RNE" => {
            return Some(
                "(define-fun |real_to_fp64_RNE| ((r Real)) (_ FloatingPoint 11 53) ((_ to_fp 11 53) RNE r))".to_owned(),
            );
        }
        "fp32_to_fp64" => {
            return Some(
                "(define-fun |fp32_to_fp64| ((x (_ FloatingPoint 8 24))) (_ FloatingPoint 11 53) ((_ to_fp 11 53) RNE x))".to_owned(),
            );
        }
        "fp64_to_fp32_RNE" => {
            return Some(
                "(define-fun |fp64_to_fp32_RNE| ((x (_ FloatingPoint 11 53))) (_ FloatingPoint 8 24) ((_ to_fp 8 24) RNE x))".to_owned(),
            );
        }
        _ => {}
    }
    let (eb, sb, op) = name
        .strip_prefix("fp32_")
        .map(|rest| (8, 24, rest))
        .or_else(|| name.strip_prefix("fp64_").map(|rest| (11, 53, rest)))?;
    let sort = format!("(_ FloatingPoint {eb} {sb})");
    let body = match op {
        "is_nan" => format!("((x {sort})) Bool (fp.isNaN x)"),
        "is_infinite" => format!("((x {sort})) Bool (fp.isInfinite x)"),
        "is_zero" => format!("((x {sort})) Bool (fp.isZero x)"),
        "is_normal" => format!("((x {sort})) Bool (fp.isNormal x)"),
        "is_subnormal" => format!("((x {sort})) Bool (fp.isSubnormal x)"),
        "is_positive" => format!("((x {sort})) Bool (fp.isPositive x)"),
        "is_negative" => format!("((x {sort})) Bool (fp.isNegative x)"),
        "is_finite" => {
            format!("((x {sort})) Bool (and (not (fp.isNaN x)) (not (fp.isInfinite x)))")
        }
        "equal" => format!("((x {sort}) (y {sort})) Bool (fp.eq x y)"),
        "lt" => format!("((x {sort}) (y {sort})) Bool (fp.lt x y)"),
        "gt" => format!("((x {sort}) (y {sort})) Bool (fp.gt x y)"),
        // Share each strict comparison with its opposite branch. Its
        // complement is non-strict only when both inputs are ordered.
        "le" | "ge" => {
            let strict = if op == "le" { "fp.gt" } else { "fp.lt" };
            format!(
                "((x {sort}) (y {sort})) Bool (and (not (fp.isNaN x)) (not (fp.isNaN y)) (not ({strict} x y)))"
            )
        }
        "add" => format!("((x {sort}) (y {sort})) {sort} (fp.add RNE x y)"),
        "sub" => format!("((x {sort}) (y {sort})) {sort} (fp.sub RNE x y)"),
        "mul" => format!("((x {sort}) (y {sort})) {sort} (fp.mul RNE x y)"),
        "div" => format!("((x {sort}) (y {sort})) {sort} (fp.div RNE x y)"),
        "min" => format!("((x {sort}) (y {sort})) {sort} (fp.min x y)"),
        "max" => format!("((x {sort}) (y {sort})) {sort} (fp.max x y)"),
        "neg" => format!("((x {sort})) {sort} (fp.neg x)"),
        "abs" => format!("((x {sort})) {sort} (fp.abs x)"),
        "sqrt" => format!("((x {sort})) {sort} (fp.sqrt RNE x)"),
        "floor" => format!("((x {sort})) {sort} (fp.roundToIntegral RTN x)"),
        "ceiling" => format!("((x {sort})) {sort} (fp.roundToIntegral RTP x)"),
        "round" => format!("((x {sort})) {sort} (fp.roundToIntegral RNE x)"),
        "truncate" => format!("((x {sort})) {sort} (fp.roundToIntegral RTZ x)"),
        "to_real" => format!("((x {sort})) Real (fp.to_real x)"),
        "to_int" => {
            format!("((x {sort})) Int (to_int (fp.to_real (fp.roundToIntegral RTZ x)))")
        }
        _ => return None,
    };
    Some(format!("(define-fun |{name}| {body})"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quantifier_binders_use_their_lexical_position() {
        let quantified = |outer: &str, inner: &str| {
            BoogieExpr::forall(
                vec![(outer.to_owned(), BoogieSort::Int)],
                vec![vec![BoogieExpr::app("F", vec![BoogieExpr::var(outer)])]],
                None,
                BoogieExpr::Quant {
                    is_forall: false,
                    vars: vec![(inner.to_owned(), BoogieSort::Int)],
                    triggers: Vec::new(),
                    weight: None,
                    body: Box::new(BoogieExpr::app(
                        "G",
                        vec![
                            BoogieExpr::var(outer),
                            BoogieExpr::var(inner),
                            BoogieExpr::var("$bayleaf_bound_0"),
                        ],
                    )),
                },
            )
        };
        let mut from = String::new();
        write_smt_expr(&mut from, &quantified("k", "n"));
        let mut to = String::new();
        write_smt_expr(&mut to, &quantified("i", "x"));
        assert_eq!(from, to);
        assert!(to.contains("(G |$bayleaf_bound_0| |$bayleaf_bound_1| |$$bayleaf_bound_0|)"));
        assert!(to.contains(":pattern ((F |$bayleaf_bound_0|))"));
    }

    #[test]
    fn trigger_expansion_respects_simultaneous_let_bindings_and_quantifier_shadowing() {
        let bad = BoogieExpr::Ite(
            Box::new(BoogieExpr::var("guard")),
            Box::new(BoogieExpr::int(1)),
            Box::new(BoogieExpr::int(2)),
        );
        let x = BoogieExpr::var("x");
        let term =
            |name: &str, arg: &str| BoogieExpr::app(name, vec![x.clone(), BoogieExpr::var(arg)]);
        let quant = BoogieExpr::forall(
            vec![("x".to_owned(), BoogieSort::Int)],
            vec![
                vec![term("Sibling", "x"), term("Captured", "prior")],
                vec![term("Valid", "n")],
                vec![term("Shadowed", "x")],
            ],
            Some(3),
            BoogieExpr::and(term("Valid", "n"), term("Captured", "prior")),
        );
        let inner = BoogieExpr::Let(
            vec![
                ("n".to_owned(), BoogieExpr::int(0)),
                ("prior".to_owned(), BoogieExpr::var("n")),
            ],
            Box::new(quant),
        );
        let expr = BoogieExpr::Let(
            vec![("n".to_owned(), bad.clone()), ("x".to_owned(), bad)],
            Box::new(inner),
        );
        let mut script = String::new();
        write_smt_expr(&mut script, &expr);
        assert!(
            script
                .contains("(and (Valid |$bayleaf_bound_4| n) (Captured |$bayleaf_bound_4| prior))")
        );
        assert!(script.contains(":weight 3"));
        assert!(script.contains(":pattern ((Valid |$bayleaf_bound_4| n))"));
        assert!(script.contains(":pattern ((Shadowed |$bayleaf_bound_4| |$bayleaf_bound_4|))"));
        assert!(!script.contains("Sibling"));
        assert_eq!(script.matches(":pattern").count(), 2);
    }

    #[test]
    fn emit_batched_smt2_prefixes_locals_and_preserves_globals_and_binders() {
        let decls = vec![BoogieDecl::Const {
            name: "g_const".to_owned(),
            sort: BoogieSort::Int,
            unique: false,
            uses: vec!["g_const".to_owned()],
        }];
        let cache = DeclSmtCache::new(&decls);
        let plan0 = VcPlan {
            dsa_vars: vec![("x__0".to_owned(), BoogieSort::Int)],
            bool_defs: vec![(
                "bayleaf_fail_0".to_owned(),
                BoogieExpr::bin(
                    BBinOp::Eq,
                    BoogieExpr::var("x__0"),
                    BoogieExpr::var("g_const"),
                ),
            )],
            assertions: Vec::new(),
            parts: None,
            goal_formula: BoogieExpr::forall(
                vec![("x__0".to_owned(), BoogieSort::Int)],
                Vec::new(),
                None,
                BoogieExpr::bin(BBinOp::Eq, BoogieExpr::var("x__0"), BoogieExpr::var("x__0")),
            ),
            wp_goal: None,
            arithmetic_solver: None,
            resource_limit: None,
            time_limit: None,
            revealed: None,
            track_ids: Vec::new(),
            visible_fn_dep_ids: Vec::new(),
        };
        let plan1 = VcPlan {
            dsa_vars: vec![("x__0".to_owned(), BoogieSort::Int)],
            bool_defs: vec![(
                "bayleaf_fail_0".to_owned(),
                BoogieExpr::bin(BBinOp::Lt, BoogieExpr::var("x__0"), BoogieExpr::int(0)),
            )],
            assertions: Vec::new(),
            parts: None,
            goal_formula: BoogieExpr::var("bayleaf_fail_0"),
            wp_goal: None,
            arithmetic_solver: None,
            resource_limit: None,
            time_limit: None,
            revealed: None,
            track_ids: Vec::new(),
            visible_fn_dep_ids: Vec::new(),
        };
        let pruned0 = PrunedDecls {
            decls: vec![&decls[0]],
            indices: vec![0],
        };
        let pruned1 = PrunedDecls {
            decls: vec![&decls[0]],
            indices: vec![0],
        };
        let opts = DafnyOptions::default();
        let out = emit_batched_smt2(&[(&plan0, &pruned0), (&plan1, &pruned1)], &cache, 0, &opts);
        assert!(out.contains("(declare-const bayleaf_batch_0 Bool)"));
        assert!(out.contains("(declare-const bayleaf_batch_1 Bool)"));
        assert!(out.contains("(assert (or bayleaf_batch_0 bayleaf_batch_1))"));
        assert!(out.contains("(assert (not (and bayleaf_batch_0 bayleaf_batch_1)))"));
        assert!(out.contains("(declare-const b0_x__0 Int)"));
        assert!(out.contains("(declare-const b1_x__0 Int)"));
        assert!(out.contains("(declare-const b0_bayleaf_fail_0 Bool)"));
        assert!(out.contains("(declare-const b1_bayleaf_fail_0 Bool)"));
        assert!(out.contains("(assert (= b0_bayleaf_fail_0 (= b0_x__0 g_const)))"));
        assert!(out.contains(
            "(forall ((|$bayleaf_bound_0| Int)) (= |$bayleaf_bound_0| |$bayleaf_bound_0|))"
        ));
        assert!(out.contains("(assert (=> bayleaf_batch_1 b1_bayleaf_fail_0))"));
        assert_eq!(out.matches("(declare-const g_const Int)").count(), 1);
    }

    #[test]
    fn emit_batched_smt2_guards_non_shared_user_axioms() {
        let decls = vec![
            BoogieDecl::Axiom {
                expr: BoogieExpr::BoolLit(true),
                uses: vec!["core_tag".to_owned()],
            },
            BoogieDecl::Axiom {
                expr: BoogieExpr::BoolLit(false),
                uses: vec!["bad_ensures".to_owned()],
            },
        ];
        let cache = DeclSmtCache::new(&decls);
        let plan0 = VcPlan {
            dsa_vars: Vec::new(),
            bool_defs: Vec::new(),
            assertions: Vec::new(),
            parts: None,
            goal_formula: BoogieExpr::BoolLit(true),
            wp_goal: None,
            arithmetic_solver: None,
            resource_limit: None,
            time_limit: None,
            revealed: None,
            track_ids: Vec::new(),
            visible_fn_dep_ids: Vec::new(),
        };
        let plan1 = VcPlan {
            dsa_vars: Vec::new(),
            bool_defs: Vec::new(),
            assertions: Vec::new(),
            parts: None,
            goal_formula: BoogieExpr::BoolLit(true),
            wp_goal: None,
            arithmetic_solver: None,
            resource_limit: None,
            time_limit: None,
            revealed: None,
            track_ids: Vec::new(),
            visible_fn_dep_ids: Vec::new(),
        };
        let pruned0 = PrunedDecls {
            decls: vec![&decls[0]],
            indices: vec![0],
        };
        let pruned1 = PrunedDecls {
            decls: vec![&decls[0], &decls[1]],
            indices: vec![0, 1],
        };
        let opts = DafnyOptions::default();
        let out = emit_batched_smt2(&[(&plan0, &pruned0), (&plan1, &pruned1)], &cache, 1, &opts);
        assert!(out.contains("(assert true)\n"));
        assert!(out.contains("(assert (=> bayleaf_batch_1 false))\n"));
        assert!(!out.contains("(assert false)\n"));
    }

    #[test]
    fn wide_declarations_and_local_goals_select_solver_six() {
        let n = "9".repeat(330);
        let mut query = format!(
            "(set-option :smt.arith.solver 2)\\n(set-option :smt.arith.solver 2)\\n(assert (= x {n}))"
        );
        select_arithmetic_solver(&mut query, false);
        assert_eq!(query.matches(":smt.arith.solver 6").count(), 2);
        assert!(robust_term(&BoogieExpr::IntLit(n)));
        assert!(!robust_term(&BoogieExpr::int(42)));
    }

    #[test]
    fn a_numeric_suffix_is_not_a_wide_literal() {
        let digits = "2".repeat(140);
        let mut script = format!(
            "(set-option :smt.arith.solver 2)\n(declare-const x{digits} Int)\n(assert (> x{digits} 10))\n"
        );
        select_arithmetic_solver(&mut script, false);
        assert!(script.contains(":smt.arith.solver 2)"));
        assert!(needs_robust_arithmetic(&format!("(- {digits})")));
        assert!(needs_robust_arithmetic(&format!("0.{digits}")));
        assert!(needs_robust_arithmetic(&format!("(_ bv{digits} 512)")));
        assert!(!needs_robust_arithmetic(&format!("|{digits}|")));
        let constant = BoogieDecl::Definition {
            name: "Large".to_owned(),
            expr: BoogieExpr::IntLit(digits),
            uses: Vec::new(),
            track_id: None,
        };
        assert!(robust_decl(&constant));
    }

    #[test]
    fn select_arithmetic_solver_single_and_shared_preamble() {
        let mut non_fp = "(set-option :smt.arith.solver 2)\n(declare-const x Int)\n".to_owned();
        select_arithmetic_solver(&mut non_fp, false);
        assert!(non_fp.contains("(set-option :smt.arith.solver 2)"));

        let mut fp =
            "(set-option :smt.arith.solver 2)\n(declare-const x (_ FloatingPoint 11 53))\n"
                .to_owned();
        select_arithmetic_solver(&mut fp, false);
        assert!(fp.contains("(set-option :smt.arith.solver 6)"));

        let decls = vec![BoogieDecl::Const {
            name: "g".to_owned(),
            sort: BoogieSort::Int,
            unique: false,
            uses: vec!["g".to_owned()],
        }];
        let cache = DeclSmtCache::new(&decls);
        let opts = DafnyOptions::default();
        let pre_no_fp = emit_shared_preamble(&[0], &cache, &opts, false);
        assert!(pre_no_fp.contains("(set-option :smt.arith.solver 2)"));
        let pre_delta_fp = emit_shared_preamble(&[0], &cache, &opts, true);
        assert!(pre_delta_fp.contains("(set-option :smt.arith.solver 6)"));

        for prefix in ["fp32", "fp64"] {
            for op in [
                "is_nan",
                "is_infinite",
                "is_zero",
                "is_normal",
                "is_subnormal",
                "is_positive",
                "is_negative",
                "is_finite",
                "equal",
                "lt",
                "le",
                "gt",
                "ge",
                "add",
                "sub",
                "mul",
                "div",
                "min",
                "max",
                "neg",
                "abs",
                "sqrt",
                "floor",
                "ceiling",
                "round",
                "truncate",
                "to_real",
                "to_int",
            ] {
                let name = format!("{prefix}_{op}");
                let def = fp_smt_define_fun(&name).expect("fp define-fun");
                let mut depth = 0_i32;
                for ch in def.chars() {
                    if ch == '(' {
                        depth += 1;
                    } else if ch == ')' {
                        depth -= 1;
                        assert!(depth >= 0, "unbalanced ) in {def}");
                    }
                }
                assert_eq!(depth, 0, "unbalanced parens in {def}");
            }
        }
    }
}
