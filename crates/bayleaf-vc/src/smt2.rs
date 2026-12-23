use std::collections::{BTreeMap, HashSet};
use std::fmt::Write as _;
use std::sync::OnceLock;

use bayleaf_boogie::{BBinOp, BUnOp, BoogieDecl, BoogieExpr, BoogieSort};
use bayleaf_core::DafnyOptions;

use crate::prune::PrunedDecls;
use crate::wp::VcPlan;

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
            | b"DafnyMap"
            | b"DafnyIMap"
            | b"DafnyDt"
            | b"DafnyHandle"
            | b"DafnyRef"
            | b"DafnyField"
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
        BoogieDecl::Axiom { expr, .. } | BoogieDecl::GatedAxiom { expr, .. } => {
            out.push_str("(assert ");
            write_smt_expr(&mut out, expr);
            out.push_str(")\n");
        }
    }
    out
}

fn write_header_options(out: &mut String, plan: &VcPlan, opts: &DafnyOptions) {
    write_header_options_inner(out, plan, opts, plan_uses_int_to_bv(plan), false);
}

fn write_header_options_inner(
    out: &mut String,
    plan: &VcPlan,
    opts: &DafnyOptions,
    uses_int_to_bv: bool,
    for_batch: bool,
) {
    out.push_str(if for_batch {
        BASE_Z3_BATCH_OPTIONS
    } else {
        BASE_Z3_OPTIONS
    });
    if opts.disable_nonlinear_arithmetic {
        out.push_str("(set-option :smt.arith.nl false)\n");
    }

    if let Some(secs) = plan.time_limit.or(opts.verification_time_limit) {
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
            || sopt.starts_with("PROVER_PATH=")
            || sopt.contains('%')
            || sopt.contains('\'')
            || sopt.chars().any(char::is_whitespace)
        {
            continue;
        }
        if let Some((k, v)) = sopt.split_once('=') {
            if matches!(k, "smt.arith.solver" | "arith.solver") {
                has_arith_solver_opt = true;
            }
            let _ = writeln!(out, "(set-option :{k} {v})");
        } else {
            let _ = writeln!(out, "(set-option :{sopt} true)");
        }
    }
    if uses_int_to_bv && !has_arith_solver_opt {
        out.push_str("(set-option :smt.arith.solver 2)\n");
    }
    out.push('\n');
    out.push_str(CORE_SORTS_HEADER);
}

fn write_plan_tail(out: &mut String, plan: &VcPlan) {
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
    write_smt_expr(out, &plan.goal_formula);
    out.push_str(")\n(check-sat)\n");
}

fn write_distinct_groups(out: &mut String, distinct_by_sort: &BTreeMap<String, Vec<String>>) {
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
}

/// Emit a reusable SMT-LIB2 preamble for the declarations shared across a file's VCs.
///
/// Omits `:timeout` and `:rlimit` so callers apply per-check limits before pushing frames.
#[must_use]
pub fn emit_shared_preamble(
    shared_indices: &[usize],
    cache: &DeclSmtCache<'_>,
    opts: &DafnyOptions,
) -> String {
    let mut out = String::with_capacity(65_536);
    out.push_str(BASE_Z3_BATCH_OPTIONS);
    if opts.disable_nonlinear_arithmetic {
        out.push_str("(set-option :smt.arith.nl false)\n");
    }
    out.push('\n');
    out.push_str(CORE_SORTS_HEADER);

    let mut declared_sorts: HashSet<&str> = HashSet::new();
    for &idx in shared_indices {
        if let BoogieDecl::Sort(name) = &cache.decls[idx]
            && !is_core_sort_name(name)
            && declared_sorts.insert(name.as_str())
        {
            out.push_str(cache.get(idx));
        }
    }

    let mut distinct_by_sort: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for &idx in shared_indices {
        if let BoogieDecl::Const {
            name, sort, unique, ..
        } = &cache.decls[idx]
        {
            out.push_str(cache.get(idx));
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
    write_distinct_groups(&mut out, &distinct_by_sort);

    for &idx in shared_indices {
        if matches!(cache.decls[idx], BoogieDecl::Function { body: None, .. }) {
            out.push_str(cache.get(idx));
        }
    }
    for &idx in shared_indices {
        if matches!(cache.decls[idx], BoogieDecl::Function { body: Some(_), .. }) {
            out.push_str(cache.get(idx));
        }
    }
    for &idx in shared_indices {
        if matches!(
            cache.decls[idx],
            BoogieDecl::Axiom { .. } | BoogieDecl::GatedAxiom { .. }
        ) {
            out.push_str(cache.get(idx));
        }
    }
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
    let delta_indices: Vec<usize> = decl_members.keys().copied().collect();

    let mut declared_sorts: HashSet<&str> = HashSet::new();
    for &idx in &delta_indices {
        if let BoogieDecl::Sort(name) = &cache.decls[idx]
            && !is_core_sort_name(name)
            && declared_sorts.insert(name.as_str())
        {
            out.push_str(cache.get(idx));
        }
    }

    let mut delta_unique_sorts: HashSet<String> = HashSet::new();
    let mut distinct_by_sort: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for &idx in &delta_indices {
        if let BoogieDecl::Const {
            name, sort, unique, ..
        } = &cache.decls[idx]
        {
            out.push_str(cache.get(idx));
            if *unique {
                let mut sname = String::new();
                write_smt_sort(&mut sname, sort);
                delta_unique_sorts.insert(sname.clone());
                distinct_by_sort
                    .entry(sname)
                    .or_default()
                    .push(smt_sym(name));
            }
        }
    }
    if !delta_unique_sorts.is_empty() {
        for &idx in shared_indices {
            if let BoogieDecl::Const {
                name,
                sort,
                unique: true,
                ..
            } = &cache.decls[idx]
            {
                let mut sname = String::new();
                write_smt_sort(&mut sname, sort);
                if delta_unique_sorts.contains(&sname) {
                    distinct_by_sort
                        .entry(sname)
                        .or_default()
                        .push(smt_sym(name));
                }
            }
        }
        write_distinct_groups(out, &distinct_by_sort);
    }

    for &idx in &delta_indices {
        if matches!(cache.decls[idx], BoogieDecl::Function { body: None, .. }) {
            out.push_str(cache.get(idx));
        }
    }
    for &idx in &delta_indices {
        if matches!(cache.decls[idx], BoogieDecl::Function { body: Some(_), .. }) {
            out.push_str(cache.get(idx));
        }
    }
    for &idx in &delta_indices {
        if matches!(
            cache.decls[idx],
            BoogieDecl::Axiom { .. } | BoogieDecl::GatedAxiom { .. }
        ) {
            let rendered = cache.get(idx);
            let members = decl_members.get(&idx).map_or(&[][..], Vec::as_slice);
            if items.len() == 1 || idx < core_decl_count || members.len() == items.len() {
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
    if items.len() > 1 {
        for k in 0..items.len() {
            let _ = writeln!(out, "(declare-const bayleaf_batch_{k} Bool)");
        }
        out.push_str("(assert (or");
        for k in 0..items.len() {
            let _ = write!(out, " bayleaf_batch_{k}");
        }
        out.push_str("))\n");
        for i in 0..items.len() {
            for j in (i + 1)..items.len() {
                let _ = writeln!(
                    out,
                    "(assert (not (and bayleaf_batch_{i} bayleaf_batch_{j})))"
                );
            }
        }
    }

    write_delta_decls(
        &mut out,
        items,
        shared_set,
        shared_indices,
        cache,
        core_decl_count,
    );

    let mut prefixes = Vec::with_capacity(items.len());
    let mut local_sets = Vec::with_capacity(items.len());
    for (k, (plan, _)) in items.iter().enumerate() {
        let prefix = format!("b{k}_");
        let mut locals: HashSet<&str> =
            HashSet::with_capacity(plan.dsa_vars.len() + plan.bool_defs.len());
        for (vname, _) in &plan.dsa_vars {
            locals.insert(vname.as_str());
        }
        for (bname, _) in &plan.bool_defs {
            locals.insert(bname.as_str());
        }
        for (vname, vsort) in &plan.dsa_vars {
            out.push_str("(declare-const ");
            write_smt_sym_prefixed(&mut out, &prefix, vname);
            out.push(' ');
            write_smt_sort(&mut out, vsort);
            out.push_str(")\n");
        }
        for (bname, _) in &plan.bool_defs {
            out.push_str("(declare-const ");
            write_smt_sym_prefixed(&mut out, &prefix, bname);
            out.push_str(" Bool)\n");
        }
        let mut shadowed = Vec::new();
        for (bname, bdef) in &plan.bool_defs {
            out.push_str("(assert (= ");
            write_smt_sym_prefixed(&mut out, &prefix, bname);
            out.push(' ');
            write_smt_expr_prefixed(&mut out, bdef, &prefix, &locals, &mut shadowed);
            out.push_str("))\n");
        }
        prefixes.push(prefix);
        local_sets.push(locals);
    }

    let mut shadowed = Vec::new();
    if items.len() == 1 {
        out.push_str("(assert ");
        write_smt_expr_prefixed(
            &mut out,
            &items[0].0.goal_formula,
            &prefixes[0],
            &local_sets[0],
            &mut shadowed,
        );
        out.push_str(")\n(check-sat)\n");
    } else {
        for (k, (plan, _)) in items.iter().enumerate() {
            let _ = write!(out, "(assert (=> bayleaf_batch_{k} ");
            write_smt_expr_prefixed(
                &mut out,
                &plan.goal_formula,
                &prefixes[k],
                &local_sets[k],
                &mut shadowed,
            );
            out.push_str("))\n");
        }
        out.push_str("(check-sat)\n");
    }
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
    let items = [(plan, pruned)];
    write_delta_decls(&mut out, &items, shared_set, shared_indices, cache, 0);
    write_plan_tail(&mut out, plan);
    out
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

    let mut declared_sorts: HashSet<&str> = HashSet::new();
    for (&idx, &decl) in pruned.indices.iter().zip(&pruned.decls) {
        if let BoogieDecl::Sort(name) = decl
            && !is_core_sort_name(name)
            && declared_sorts.insert(name.as_str())
        {
            out.push_str(cache.get(idx));
        }
    }

    // 1. Declare uninterpreted Consts + distinct groups.
    let mut distinct_by_sort: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (&idx, &decl) in pruned.indices.iter().zip(&pruned.decls) {
        if let BoogieDecl::Const {
            name, sort, unique, ..
        } = decl
        {
            out.push_str(cache.get(idx));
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

    // 2. Declare uninterpreted Functions (before defined functions so order never breaks).
    for (&idx, &decl) in pruned.indices.iter().zip(&pruned.decls) {
        if matches!(decl, BoogieDecl::Function { body: None, .. }) {
            out.push_str(cache.get(idx));
        }
    }

    // 3. Emit defined Functions (define-fun).
    for (&idx, &decl) in pruned.indices.iter().zip(&pruned.decls) {
        if matches!(decl, BoogieDecl::Function { body: Some(_), .. }) {
            out.push_str(cache.get(idx));
        }
    }

    // 4. Emit Axioms.
    for (&idx, &decl) in pruned.indices.iter().zip(&pruned.decls) {
        if matches!(
            decl,
            BoogieDecl::Axiom { .. } | BoogieDecl::GatedAxiom { .. }
        ) {
            out.push_str(cache.get(idx));
        }
    }

    // 5. Declare DSA variables, bool defs, and goal.
    write_plan_tail(&mut out, plan);
    out
}

/// Emit a single batched SMT-LIB2 query with selector booleans guarding non-shared user axioms.
///
/// Sound for `UNSAT`: if this query is `UNSAT`, every VC in `items` is guaranteed `UNSAT` under
/// its own pruned axioms (a user axiom from member `j` never leaks into member `i`).
#[must_use]
#[allow(clippy::too_many_lines)]
pub fn emit_batched_smt2(
    items: &[(&VcPlan, &PrunedDecls<'_>)],
    cache: &DeclSmtCache<'_>,
    core_decl_count: usize,
    opts: &DafnyOptions,
) -> String {
    debug_assert!(!items.is_empty());
    let mut out = String::with_capacity(65_536);
    let any_int_to_bv = items.iter().any(|(p, _)| plan_uses_int_to_bv(p));
    write_header_options_inner(&mut out, items[0].0, opts, any_int_to_bv, true);

    let mut decl_members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (k, (_, pruned)) in items.iter().enumerate() {
        for &idx in &pruned.indices {
            decl_members.entry(idx).or_default().push(k);
        }
    }
    let union_indices: Vec<usize> = decl_members.keys().copied().collect();

    if items.len() > 1 {
        for k in 0..items.len() {
            let _ = writeln!(out, "(declare-const bayleaf_batch_{k} Bool)");
        }
        out.push_str("(assert (or");
        for k in 0..items.len() {
            let _ = write!(out, " bayleaf_batch_{k}");
        }
        out.push_str("))\n");
        for i in 0..items.len() {
            for j in (i + 1)..items.len() {
                let _ = writeln!(
                    out,
                    "(assert (not (and bayleaf_batch_{i} bayleaf_batch_{j})))"
                );
            }
        }
    }

    let mut declared_sorts: HashSet<&str> = HashSet::new();
    for &idx in &union_indices {
        let decl = &cache.decls[idx];
        if let BoogieDecl::Sort(name) = decl
            && !is_core_sort_name(name)
            && declared_sorts.insert(name.as_str())
        {
            out.push_str(cache.get(idx));
        }
    }

    let mut distinct_by_sort: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for &idx in &union_indices {
        let decl = &cache.decls[idx];
        if let BoogieDecl::Const {
            name, sort, unique, ..
        } = decl
        {
            out.push_str(cache.get(idx));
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

    for &idx in &union_indices {
        if matches!(cache.decls[idx], BoogieDecl::Function { body: None, .. }) {
            out.push_str(cache.get(idx));
        }
    }
    for &idx in &union_indices {
        if matches!(cache.decls[idx], BoogieDecl::Function { body: Some(_), .. }) {
            out.push_str(cache.get(idx));
        }
    }
    for &idx in &union_indices {
        if matches!(
            cache.decls[idx],
            BoogieDecl::Axiom { .. } | BoogieDecl::GatedAxiom { .. }
        ) {
            let rendered = cache.get(idx);
            let members = decl_members.get(&idx).map_or(&[][..], Vec::as_slice);
            if items.len() == 1 || idx < core_decl_count || members.len() == items.len() {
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
    }

    let mut prefixes = Vec::with_capacity(items.len());
    let mut local_sets = Vec::with_capacity(items.len());
    for (k, (plan, _)) in items.iter().enumerate() {
        let prefix = format!("b{k}_");
        let mut locals: HashSet<&str> =
            HashSet::with_capacity(plan.dsa_vars.len() + plan.bool_defs.len());
        for (vname, _) in &plan.dsa_vars {
            locals.insert(vname.as_str());
        }
        for (bname, _) in &plan.bool_defs {
            locals.insert(bname.as_str());
        }
        for (vname, vsort) in &plan.dsa_vars {
            out.push_str("(declare-const ");
            write_smt_sym_prefixed(&mut out, &prefix, vname);
            out.push(' ');
            write_smt_sort(&mut out, vsort);
            out.push_str(")\n");
        }
        for (bname, _) in &plan.bool_defs {
            out.push_str("(declare-const ");
            write_smt_sym_prefixed(&mut out, &prefix, bname);
            out.push_str(" Bool)\n");
        }
        let mut shadowed = Vec::new();
        for (bname, bdef) in &plan.bool_defs {
            out.push_str("(assert (= ");
            write_smt_sym_prefixed(&mut out, &prefix, bname);
            out.push(' ');
            write_smt_expr_prefixed(&mut out, bdef, &prefix, &locals, &mut shadowed);
            out.push_str("))\n");
        }
        prefixes.push(prefix);
        local_sets.push(locals);
    }

    let mut shadowed = Vec::new();
    if items.len() == 1 {
        out.push_str("(assert ");
        write_smt_expr_prefixed(
            &mut out,
            &items[0].0.goal_formula,
            &prefixes[0],
            &local_sets[0],
            &mut shadowed,
        );
        out.push_str(")\n(check-sat)\n");
    } else {
        for (k, (plan, _)) in items.iter().enumerate() {
            let _ = write!(out, "(assert (=> bayleaf_batch_{k} ");
            write_smt_expr_prefixed(
                &mut out,
                &plan.goal_formula,
                &prefixes[k],
                &local_sets[k],
                &mut shadowed,
            );
            out.push_str("))\n");
        }
        out.push_str("(check-sat)\n");
    }
    out
}

#[must_use]
pub fn emit_smt2(plan: &VcPlan, pruned: &PrunedDecls<'_>, opts: &DafnyOptions) -> String {
    let mut out = String::with_capacity(16_384);
    write_header_options(&mut out, plan, opts);

    let mut declared_sorts: HashSet<&str> = HashSet::new();
    for decl in &pruned.decls {
        if let BoogieDecl::Sort(name) = decl
            && !is_core_sort_name(name)
            && declared_sorts.insert(name.as_str())
        {
            out.push_str(&render_single_decl(decl));
        }
    }

    let mut distinct_by_sort: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for decl in &pruned.decls {
        if let BoogieDecl::Const {
            name, sort, unique, ..
        } = decl
        {
            out.push_str(&render_single_decl(decl));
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

    for decl in &pruned.decls {
        if matches!(decl, BoogieDecl::Function { body: None, .. }) {
            out.push_str(&render_single_decl(decl));
        }
    }
    for decl in &pruned.decls {
        if matches!(decl, BoogieDecl::Function { body: Some(_), .. }) {
            out.push_str(&render_single_decl(decl));
        }
    }
    for decl in &pruned.decls {
        if matches!(
            decl,
            BoogieDecl::Axiom { .. } | BoogieDecl::GatedAxiom { .. }
        ) {
            out.push_str(&render_single_decl(decl));
        }
    }

    write_plan_tail(&mut out, plan);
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
            | "store"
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
        BoogieSort::BitVec(w) => {
            let _ = write!(out, "(_ BitVec {w})");
        }
        BoogieSort::Box => out.push_str("DafnyBox"),
        BoogieSort::LayerType => out.push_str("DafnyLayer"),
        BoogieSort::Seq => out.push_str("DafnySeq"),
        BoogieSort::Set => out.push_str("(Array DafnyBox Bool)"),
        BoogieSort::MultiSet => out.push_str("(Array DafnyBox Int)"),
        BoogieSort::Map => out.push_str("DafnyMap"),
        BoogieSort::Datatype => out.push_str("DafnyDt"),
        BoogieSort::Handle => out.push_str("DafnyHandle"),
        BoogieSort::Ref => out.push_str("DafnyRef"),
        BoogieSort::Field => out.push_str("DafnyField"),
        BoogieSort::Heap => out.push_str("(Array DafnyRef (Array DafnyField DafnyBox))"),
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

#[allow(clippy::too_many_lines)]
fn write_smt_expr(out: &mut String, expr: &BoogieExpr) {
    match expr {
        BoogieExpr::BoolLit(b) => out.push_str(if *b { "true" } else { "false" }),
        BoogieExpr::IntLit(s) | BoogieExpr::RealLit(s) => out.push_str(s),
        BoogieExpr::BvLit(val, w) => {
            let _ = write!(out, "(_ bv{val} {w})");
        }
        BoogieExpr::BvZeroExtend(k, inner) => {
            let _ = write!(out, "((_ zero_extend {k}) ");
            write_smt_expr(out, inner);
            out.push(')');
        }
        BoogieExpr::BvExtract(hi, lo, inner) => {
            let _ = write!(out, "((_ extract {hi} {lo}) ");
            write_smt_expr(out, inner);
            out.push(')');
        }
        BoogieExpr::BvToInt(inner) => {
            out.push_str("(bv2nat ");
            write_smt_expr(out, inner);
            out.push(')');
        }
        BoogieExpr::IntToBv(w, inner) => {
            let _ = write!(out, "((_ int2bv {w}) ");
            write_smt_expr(out, inner);
            out.push(')');
        }
        BoogieExpr::Var(name) => write_smt_sym(out, name),
        BoogieExpr::App(name, args) => {
            if args.is_empty() {
                write_smt_sym(out, name);
            } else {
                out.push('(');
                write_smt_sym(out, name);
                for a in args {
                    out.push(' ');
                    write_smt_expr(out, a);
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
            write_smt_expr(out, inner);
            out.push(')');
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
            write_smt_expr(out, l);
            out.push(' ');
            write_smt_expr(out, r);
            out.push(')');
        }
        BoogieExpr::Ite(c, t, e) => {
            out.push_str("(ite ");
            write_smt_expr(out, c);
            out.push(' ');
            write_smt_expr(out, t);
            out.push(' ');
            write_smt_expr(out, e);
            out.push(')');
        }
        BoogieExpr::Select(arr, idx) => {
            out.push_str("(select ");
            write_smt_expr(out, arr);
            out.push(' ');
            write_smt_expr(out, idx);
            out.push(')');
        }
        BoogieExpr::Store(arr, idx, val) => {
            out.push_str("(store ");
            write_smt_expr(out, arr);
            out.push(' ');
            write_smt_expr(out, idx);
            out.push(' ');
            write_smt_expr(out, val);
            out.push(')');
        }
        BoogieExpr::ConstArray(idx_sort, val_sort, val) => {
            out.push_str("((as const (Array ");
            write_smt_sort(out, idx_sort);
            out.push(' ');
            write_smt_sort(out, val_sort);
            out.push_str(")) ");
            write_smt_expr(out, val);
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
                write_smt_expr(out, v);
                out.push(')');
            }
            out.push_str(") ");
            write_smt_expr(out, body);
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
                write_smt_expr(out, body);
                return;
            }
            out.push_str(if *is_forall { "(forall (" } else { "(exists (" });
            for (i, (n, s)) in vars.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                out.push('(');
                write_smt_sym(out, n);
                out.push(' ');
                write_smt_sort(out, s);
                out.push(')');
            }
            out.push_str(") ");
            let valid_triggers: Vec<&[BoogieExpr]> = triggers
                .iter()
                .filter_map(|tg| {
                    if !tg.is_empty() && tg.iter().all(is_valid_smt_pattern) {
                        Some(tg.as_slice())
                    } else {
                        None
                    }
                })
                .collect();
            if !valid_triggers.is_empty() || weight.is_some() {
                out.push_str("(! ");
                write_smt_expr(out, body);
                if let Some(w) = weight {
                    let _ = write!(out, " :weight {w}");
                }
                for tg in valid_triggers {
                    out.push_str(" :pattern (");
                    for (i, t) in tg.iter().enumerate() {
                        if i > 0 {
                            out.push(' ');
                        }
                        write_smt_expr(out, t);
                    }
                    out.push(')');
                }
                out.push(')');
            } else {
                write_smt_expr(out, body);
            }
            out.push(')');
        }
    }
}

fn is_valid_smt_pattern(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::App(_, args) => {
            !args.is_empty() && !args.iter().any(has_forbidden_pattern_node)
        }
        BoogieExpr::Select(a, i) => {
            !has_forbidden_pattern_node(a) && !has_forbidden_pattern_node(i)
        }
        _ => false,
    }
}

fn has_forbidden_pattern_node(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::Quant { .. } | BoogieExpr::Let(_, _) | BoogieExpr::Ite(_, _, _) => true,
        BoogieExpr::Unary(op, e) => matches!(op, BUnOp::Not) || has_forbidden_pattern_node(e),
        BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => has_forbidden_pattern_node(e),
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
            ) || has_forbidden_pattern_node(l)
                || has_forbidden_pattern_node(r)
        }
        BoogieExpr::App(_, args) => args.iter().any(has_forbidden_pattern_node),
        BoogieExpr::Select(a, i) => has_forbidden_pattern_node(a) || has_forbidden_pattern_node(i),
        BoogieExpr::Store(a, i, v) => {
            has_forbidden_pattern_node(a)
                || has_forbidden_pattern_node(i)
                || has_forbidden_pattern_node(v)
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _)
        | BoogieExpr::Var(_) => false,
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
    shadowed: &mut Vec<&'a str>,
) {
    match expr {
        BoogieExpr::BoolLit(b) => out.push_str(if *b { "true" } else { "false" }),
        BoogieExpr::IntLit(s) | BoogieExpr::RealLit(s) => out.push_str(s),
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
        BoogieExpr::Var(name) => {
            if locals.contains(name.as_str()) && !shadowed.contains(&name.as_str()) {
                write_smt_sym_prefixed(out, prefix, name);
            } else {
                write_smt_sym(out, name);
            }
        }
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
            out.push_str("(select ");
            write_smt_expr_prefixed(out, arr, prefix, locals, shadowed);
            out.push(' ');
            write_smt_expr_prefixed(out, idx, prefix, locals, shadowed);
            out.push(')');
        }
        BoogieExpr::Store(arr, idx, val) => {
            out.push_str("(store ");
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
            for (n, _) in binds {
                shadowed.push(n.as_str());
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
            for (i, (n, s)) in vars.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                out.push('(');
                write_smt_sym(out, n);
                out.push(' ');
                write_smt_sort(out, s);
                out.push(')');
            }
            out.push_str(") ");
            let prev = shadowed.len();
            for (n, _) in vars {
                shadowed.push(n.as_str());
            }
            let valid_triggers: Vec<&[BoogieExpr]> = triggers
                .iter()
                .filter_map(|tg| {
                    if !tg.is_empty() && tg.iter().all(is_valid_smt_pattern) {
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

#[cfg(test)]
mod tests {
    use super::*;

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
            goal_formula: BoogieExpr::forall(
                vec![("x__0".to_owned(), BoogieSort::Int)],
                Vec::new(),
                None,
                BoogieExpr::bin(BBinOp::Eq, BoogieExpr::var("x__0"), BoogieExpr::var("x__0")),
            ),
            resource_limit: None,
            time_limit: None,
        };
        let plan1 = VcPlan {
            dsa_vars: vec![("x__0".to_owned(), BoogieSort::Int)],
            bool_defs: vec![(
                "bayleaf_fail_0".to_owned(),
                BoogieExpr::bin(BBinOp::Lt, BoogieExpr::var("x__0"), BoogieExpr::int(0)),
            )],
            assertions: Vec::new(),
            goal_formula: BoogieExpr::var("bayleaf_fail_0"),
            resource_limit: None,
            time_limit: None,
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
        assert!(out.contains("(forall ((x__0 Int)) (= x__0 x__0))"));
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
            goal_formula: BoogieExpr::BoolLit(true),
            resource_limit: None,
            time_limit: None,
        };
        let plan1 = VcPlan {
            dsa_vars: Vec::new(),
            bool_defs: Vec::new(),
            assertions: Vec::new(),
            goal_formula: BoogieExpr::BoolLit(true),
            resource_limit: None,
            time_limit: None,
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
}
