//! Raw SMT-LIB2 evaluation backed by Bayleaf's statically linked Z3.
//!
//! Uses standard Z3 settings (`auto_config = true`, model generation enabled)
//! rather than Dafny's tactic overrides so `QF_S`, `QF_LIA`, `QF_LRA`,
//! `QF_LIRA`, `QF_NRA`, and `ALL` queries behave like `z3 -in`.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::time::{Duration, Instant};

use z3::ast::{Ast, Dynamic};
use z3::{Config, FuncDecl, FuncInterp, Interp, Model, Params, SatResult, Solver};

use crate::SolverVerdict;
use crate::cancel::{current_token, interruptible_until, is_cancelled, with_inherited_token};

#[path = "raw_projection.rs"]
mod projection;
#[path = "raw_string.rs"]
mod string;

/// Optional CLI overrides for [`eval_raw_smt2`].
///
/// Any field set to `Some(_)` overrides the corresponding `(set-option ...)`
/// directive inside the SMT-LIB2 input.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RawSmtOptions {
    pub timeout_ms: Option<u64>,
    pub rlimit: Option<u64>,
    pub seed: Option<u64>,
}

/// Output produced by [`eval_raw_smt2`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RawSmtOutput {
    pub verdict: SolverVerdict,
    pub stdout: String,
    pub model: Option<String>,
    pub reason_unknown: Option<String>,
}

#[derive(Debug, Default)]
struct ParsedRawSmt {
    logic: Option<String>,
    timeout_ms: Option<u64>,
    rlimit: Option<u64>,
    seed: Option<u64>,
    want_model: bool,
    saw_check_sat: bool,
    fragment: projection::Fragment,
    body: String,
}

fn incomplete(reason: &str) -> RawSmtOutput {
    RawSmtOutput {
        verdict: SolverVerdict::Unknown,
        stdout: "unknown\n".to_owned(),
        model: None,
        reason_unknown: Some(reason.to_owned()),
    }
}

/// Evaluate a raw SMT-LIB2 query using Bayleaf's bundled in-process Z3.
/// A cancelled query returns `unknown` without a model, even if the answer was ready.
///
/// # Errors
/// Returns an SMT-LIB2 error message if the input has malformed syntax,
/// invalid parameters, or Z3 fails to parse/load the assertions.
pub fn eval_raw_smt2(input: &str, opts: &RawSmtOptions) -> Result<RawSmtOutput, String> {
    if is_cancelled() {
        return Ok(incomplete("cancelled"));
    }
    let parsed = parse_raw_smt2(input)?;
    let timeout_ms = opts
        .timeout_ms
        .or(parsed.timeout_ms)
        .map(|ms| u32::try_from(ms).unwrap_or(u32::MAX));
    let rlimit = opts.rlimit.or(parsed.rlimit);
    let seed = opts.seed.or(parsed.seed);
    let logic = parsed.logic;
    let body = parsed.body;
    let want_model = parsed.want_model;
    let saw_check_sat = parsed.saw_check_sat;
    let fragment = parsed.fragment;

    let mut cfg = Config::new();
    cfg.set_model_generation(true);
    cfg.set_bool_param_value("auto_config", true);
    cfg.set_bool_param_value("type_check", true);

    let solve = move || {
        if is_cancelled() {
            return Ok(incomplete("cancelled"));
        }
        let solver = match logic.as_deref() {
            Some(l) if !l.eq_ignore_ascii_case("ALL") => {
                Solver::new_for_logic(l).unwrap_or_default()
            }
            _ => Solver::new(),
        };

        let mut params = Params::new();
        // Dafny contexts install process-wide defaults before their first
        // check. A raw query must not inherit that model completion mode:
        // it exposes define-fun macros as model declarations, duplicating
        // shared subtrees and even making model replay ill-formed.
        params.set_bool("model.completion", false);
        params.set_bool("model.compact", true);
        params.set_u32("smt.arith.solver", 6);
        params.set_u32("smt.case_split", 1);
        params.set_bool("smt.mbqi", true);
        params.set_bool("smt.delay_units", false);
        params.set_f64("smt.qi.eager_threshold", 10.0);
        if let Some(ms) = timeout_ms {
            params.set_u32("timeout", ms);
        }
        if let Some(rl) = rlimit {
            params.set_u32("rlimit", u32::try_from(rl).unwrap_or(u32::MAX));
        }
        if let Some(s) = seed {
            params.set_u32("random_seed", u32::try_from(s).unwrap_or(u32::MAX));
        }
        if let Err(err) = solver.set_params(&params) {
            return Err(format!(
                "(error \"{}\")",
                escape_smt_string(&err.to_string())
            ));
        }

        if body.trim().is_empty() && !saw_check_sat {
            return Ok(RawSmtOutput {
                verdict: SolverVerdict::Sat,
                stdout: String::new(),
                model: None,
                reason_unknown: None,
            });
        }

        if let Err(err) = solver.load_smtlib2(body) {
            return Err(format!(
                "(error \"{}\")",
                escape_smt_string(&err.to_string())
            ));
        }

        let reconstruction = fragment.lower(&solver, logic.as_deref());
        Ok(check_raw(&solver, timeout_ms, want_model, &reconstruction))
    };

    // The Z3 context runs on its own thread. Restore the caller's token there
    // and cover cancellation racing the return of a model or an error.
    let token = current_token();
    let result = z3::with_z3_config(&cfg, move || with_inherited_token(token.as_ref(), solve));
    if is_cancelled() {
        Ok(incomplete("cancelled"))
    } else {
        result
    }
}

fn check_raw(
    solver: &Solver,
    timeout_ms: Option<u32>,
    want_model: bool,
    reconstruction: &projection::Reconstruction,
) -> RawSmtOutput {
    // The solver timeout is cooperative. Repeat interrupts when Z3 misses
    // the first one during setup or moves on to another internal check.
    let deadline = timeout_ms
        .filter(|&ms| ms > 0)
        .map(|ms| Instant::now() + Duration::from_millis(u64::from(ms)));
    let result = interruptible_until(deadline, || {
        if is_cancelled() {
            SatResult::Unknown
        } else {
            solver.check()
        }
    });
    if is_cancelled() {
        return incomplete("cancelled");
    }
    match result {
        SatResult::Unsat => RawSmtOutput {
            verdict: SolverVerdict::Unsat,
            stdout: "unsat\n".to_owned(),
            model: None,
            reason_unknown: None,
        },
        SatResult::Sat => {
            let model = if want_model {
                solver.get_model().map(|m| {
                    reconstruction.restore(&m);
                    format_smt2_model(&m)
                })
            } else {
                None
            };
            let mut stdout = String::from("sat\n");
            if let Some(ref rendered) = model {
                stdout.push_str(rendered);
            }
            RawSmtOutput {
                verdict: SolverVerdict::Sat,
                stdout,
                model,
                reason_unknown: None,
            }
        }
        // Z3 may call a deadline interrupt "canceled". A completed SAT or
        // UNSAT answer remains valid even if joining the watcher took time.
        SatResult::Unknown if deadline.is_some_and(|end| Instant::now() >= end) => {
            incomplete("timeout")
        }
        SatResult::Unknown => RawSmtOutput {
            verdict: SolverVerdict::Unknown,
            stdout: "unknown\n".to_owned(),
            model: None,
            reason_unknown: solver.get_reason_unknown(),
        },
    }
}

fn escape_smt_string(s: &str) -> String {
    s.replace('"', "\"\"")
}

#[allow(clippy::too_many_lines)]
fn parse_raw_smt2(input: &str) -> Result<ParsedRawSmt, String> {
    let mut out = ParsedRawSmt {
        body: String::with_capacity(input.len()),
        ..ParsedRawSmt::default()
    };

    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut pos = 0_usize;

    while pos < len {
        let Some(&b) = bytes.get(pos) else {
            break;
        };
        if b == b';' {
            let start = pos;
            while pos < len && bytes.get(pos) != Some(&b'\n') {
                pos += 1;
            }
            if pos < len {
                pos += 1;
            }
            if let Some(chunk) = input.get(start..pos) {
                out.body.push_str(chunk);
            }
            continue;
        }
        if b.is_ascii_whitespace() {
            let start = pos;
            while pos < len && bytes.get(pos).is_some_and(u8::is_ascii_whitespace) {
                pos += 1;
            }
            if let Some(chunk) = input.get(start..pos) {
                out.body.push_str(chunk);
            }
            continue;
        }
        if b != b'(' {
            let start = pos;
            while pos < len {
                let Some(&c) = bytes.get(pos) else {
                    break;
                };
                if c.is_ascii_whitespace() || c == b';' || c == b'(' || c == b')' {
                    break;
                }
                pos += 1;
            }
            if pos == start {
                pos += 1;
            }
            if let Some(chunk) = input.get(start..pos) {
                out.body.push_str(chunk);
            }
            continue;
        }

        let start = pos;
        let end = scan_sexp(bytes, start)
            .ok_or_else(|| "(error \"unterminated s-expression\")".to_owned())?;
        let sexp = input
            .get(start..end)
            .ok_or_else(|| "(error \"invalid UTF-8 boundary\")".to_owned())?;
        pos = end;

        let tokens = top_level_tokens(sexp);
        let head = tokens.first().copied();
        match head {
            Some("set-logic") => {
                if let Some(&logic) = tokens.get(1) {
                    out.logic = Some(logic.to_owned());
                }
            }
            Some("set-option") => {
                if let (Some(&key), Some(&val)) = (tokens.get(1), tokens.get(2)) {
                    match key {
                        ":timeout" => {
                            if let Ok(ms) = val.parse::<u64>() {
                                out.timeout_ms = Some(ms);
                            }
                        }
                        ":rlimit" => {
                            if let Ok(rl) = val.parse::<u64>() {
                                out.rlimit = Some(rl);
                            }
                        }
                        ":random-seed" => {
                            if let Ok(seed) = val.parse::<u64>() {
                                out.seed = Some(seed);
                            }
                        }
                        _ => {}
                    }
                }
            }
            Some("check-sat") => {
                out.saw_check_sat = true;
            }
            Some("get-model") => {
                out.want_model = true;
            }
            Some("exit") => {
                break;
            }
            _ => {
                out.fragment.observe(&tokens, sexp);
                out.body.push_str(sexp);
            }
        }
    }

    Ok(out)
}

/// Scan a balanced S-expression starting at `start` (which must be `b'('`).
/// Respects `;` line comments, `"..."` SMT-LIB2 strings (`""` escape), and `|...|` quoted symbols.
fn scan_sexp(bytes: &[u8], start: usize) -> Option<usize> {
    let len = bytes.len();
    let mut pos = start;
    let mut depth = 0_usize;

    while pos < len {
        let &b = bytes.get(pos)?;
        match b {
            b';' => {
                while pos < len && bytes.get(pos) != Some(&b'\n') {
                    pos += 1;
                }
                if pos < len {
                    pos += 1;
                }
            }
            b'"' => {
                pos += 1;
                let mut closed = false;
                while pos < len {
                    if bytes.get(pos) == Some(&b'"') {
                        if bytes.get(pos + 1) == Some(&b'"') {
                            pos += 2;
                            continue;
                        }
                        pos += 1;
                        closed = true;
                        break;
                    }
                    pos += 1;
                }
                if !closed {
                    return None;
                }
            }
            b'|' => {
                pos += 1;
                let mut closed = false;
                while pos < len {
                    if bytes.get(pos) == Some(&b'|') {
                        pos += 1;
                        closed = true;
                        break;
                    }
                    pos += 1;
                }
                if !closed {
                    return None;
                }
            }
            b'(' => {
                depth += 1;
                pos += 1;
            }
            b')' => {
                depth = depth.saturating_sub(1);
                pos += 1;
                if depth == 0 {
                    return Some(pos);
                }
            }
            _ => {
                pos += 1;
            }
        }
    }
    None
}

/// Extract top-level atom tokens inside an outer `(...)` S-expression.
fn top_level_tokens(sexp: &str) -> Vec<&str> {
    let inner = sexp
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(sexp);
    let bytes = inner.as_bytes();
    let len = bytes.len();
    let mut pos = 0_usize;
    let mut out = Vec::new();

    while pos < len {
        let Some(&b) = bytes.get(pos) else {
            break;
        };
        if b.is_ascii_whitespace() {
            pos += 1;
            continue;
        }
        if b == b';' {
            while pos < len && bytes.get(pos) != Some(&b'\n') {
                pos += 1;
            }
            continue;
        }
        if b == b'(' {
            let Some(end) = scan_sexp(bytes, pos) else {
                break;
            };
            if let Some(tok) = inner.get(pos..end) {
                out.push(tok);
            }
            pos = end;
            continue;
        }
        if b == b'"' {
            let start = pos;
            pos += 1;
            while pos < len {
                if bytes.get(pos) == Some(&b'"') {
                    if bytes.get(pos + 1) == Some(&b'"') {
                        pos += 2;
                        continue;
                    }
                    pos += 1;
                    break;
                }
                pos += 1;
            }
            if let Some(tok) = inner.get(start..pos) {
                out.push(tok);
            }
            continue;
        }
        if b == b'|' {
            let start = pos;
            pos += 1;
            while pos < len && bytes.get(pos) != Some(&b'|') {
                pos += 1;
            }
            if pos < len {
                pos += 1;
            }
            if let Some(tok) = inner.get(start..pos) {
                out.push(tok);
            }
            continue;
        }
        let start = pos;
        while pos < len {
            let Some(&c) = bytes.get(pos) else {
                break;
            };
            if c.is_ascii_whitespace() || c == b';' || c == b'(' || c == b')' {
                break;
            }
            pos += 1;
        }
        if let Some(tok) = inner.get(start..pos)
            && !tok.is_empty()
        {
            out.push(tok);
        }
    }
    out
}

fn is_simple_symbol(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if first.is_ascii_digit() {
        return false;
    }
    let is_sym_char = |c: char| {
        c.is_ascii_alphanumeric()
            || matches!(
                c,
                '~' | '!'
                    | '@'
                    | '$'
                    | '%'
                    | '^'
                    | '&'
                    | '*'
                    | '_'
                    | '-'
                    | '+'
                    | '='
                    | '<'
                    | '>'
                    | '.'
                    | '?'
                    | '/'
            )
    };
    is_sym_char(first) && chars.all(is_sym_char)
}

fn quote_symbol(name: &str) -> String {
    if is_simple_symbol(name) {
        name.to_owned()
    } else {
        format!("|{name}|")
    }
}

fn parse_func_decl_signature(decl: &FuncDecl) -> Option<(Vec<String>, String)> {
    let rendered = decl.to_string();
    let tokens = top_level_tokens(rendered.trim());
    // (declare-fun <name> (<domains...>) <range>)
    let domains_sexp = tokens.get(2)?;
    let range = tokens.get(3)?;
    let domains = top_level_tokens(domains_sexp)
        .into_iter()
        .map(str::to_owned)
        .collect();
    Some((domains, (*range).to_owned()))
}

/// Give large application DAGs shared SMT-LIB syntax. The native expression
/// printer can expand these as trees, outside the solver's timeout. Keep its
/// syntax for ordinary values and for subexpressions under binders.
fn format_model_term(value: &Dynamic) -> String {
    const INLINE_LIMIT: usize = 4096;

    let mut counts = HashMap::new();
    let mut postorder = Vec::new();
    let mut pending = vec![(value.clone(), None::<Vec<Dynamic>>)];
    while let Some((node, children)) = pending.pop() {
        // Moving a subexpression out of a binder can change its scope.
        if !node.is_app() {
            return value.to_string();
        }
        if counts.contains_key(&node.get_z3_ast()) {
            continue;
        }
        if let Some(children) = children {
            let count = children
                .iter()
                .map(|child: &Dynamic| counts.get(&child.get_z3_ast()).copied().unwrap_or(1))
                .fold(1_usize, |sum, child| {
                    sum.saturating_add(child).min(INLINE_LIMIT)
                });
            counts.insert(node.get_z3_ast(), count);
            postorder.push((node, children));
        } else if node.num_children() > 0 {
            let children = node.children();
            pending.push((node, Some(children.clone())));
            pending.extend(children.into_iter().rev().map(|child| (child, None)));
        } else {
            counts.insert(node.get_z3_ast(), 1);
            postorder.push((node, Vec::new()));
        }
    }

    if counts.get(&value.get_z3_ast()).copied().unwrap_or(1) < INLINE_LIMIT {
        return value.to_string();
    }

    let mut names: HashSet<_> = postorder
        .iter()
        .filter_map(|(node, _)| node.safe_decl().ok().map(|decl| decl.name()))
        .collect();
    let mut aliases = HashMap::new();
    let mut out = String::new();
    for (node, children) in &postorder {
        if children.is_empty() {
            continue;
        }
        let args: Vec<&dyn Ast> = children
            .iter()
            .map(|child| aliases.get(&child.get_z3_ast()).unwrap_or(child) as &dyn Ast)
            .collect();
        let shell = node.decl().apply(&args);
        if node.get_z3_ast() == value.get_z3_ast() {
            let _ = write!(out, "{shell}");
            break;
        }
        let alias = loop {
            let fresh = Dynamic::fresh_const("bayleaf_model", &node.get_sort());
            if names.insert(fresh.decl().name()) {
                break fresh;
            }
        };
        let _ = write!(out, "(let (({alias} {shell})) ");
        aliases.insert(node.get_z3_ast(), alias);
    }
    out.extend(std::iter::repeat_n(')', aliases.len()));
    out
}

fn format_func_interp(name: &str, decl: &FuncDecl, fi: &FuncInterp) -> Option<String> {
    let (domains, range) = parse_func_decl_signature(decl)?;
    let mut out = String::new();
    let _ = write!(out, "  (define-fun {name} (");
    for (idx, sort) in domains.iter().enumerate() {
        if idx > 0 {
            out.push(' ');
        }
        let _ = write!(out, "(x!{idx} {sort})");
    }
    let _ = writeln!(out, ") {range}");

    let else_val = fi
        .get_else()
        .map_or_else(|| "false".to_owned(), |value| format_model_term(&value));
    let entries = fi.get_entries();
    let mut body = else_val;
    for entry in entries.iter().rev() {
        let args = entry.get_args();
        let val = format_model_term(&entry.get_value());
        let cond = if args.len() == 1 {
            format!("(= x!0 {})", format_model_term(&args[0]))
        } else {
            let mut parts = Vec::with_capacity(args.len());
            for (idx, arg) in args.iter().enumerate() {
                parts.push(format!("(= x!{idx} {})", format_model_term(arg)));
            }
            format!("(and {})", parts.join(" "))
        };
        body = format!("(ite {cond} {val} {body})");
    }
    let _ = writeln!(out, "    {body})");
    Some(out)
}

fn format_smt2_model(model: &Model) -> String {
    let mut out = String::from("(\n");
    let mut wrote_any = false;
    for decl in model {
        let sym = quote_symbol(&decl.name());
        match model.get_interp(&decl) {
            Some(Interp::Const(val)) => {
                wrote_any = true;
                let _ = writeln!(
                    out,
                    "  (define-fun {sym} () {} {})",
                    val.get_sort(),
                    format_model_term(&val)
                );
            }
            Some(Interp::Func(fi)) => {
                if let Some(rendered) = format_func_interp(&sym, &decl, &fi) {
                    wrote_any = true;
                    out.push_str(&rendered);
                }
            }
            None => {}
        }
    }
    if !wrote_any {
        let raw = model.to_string();
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            for line in trimmed.lines() {
                let _ = writeln!(out, "  {line}");
            }
        }
    }
    out.push_str(")\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn solves_qf_lia_sat_with_model_and_unsat() {
        let sat_q = "(set-logic QF_LIA)\n\
                     (declare-const x Int)\n\
                     (declare-const y Int)\n\
                     (assert (= (+ x y) 10))\n\
                     (assert (> x 6))\n\
                     (check-sat)\n\
                     (get-model)\n";
        let sat = eval_raw_smt2(sat_q, &RawSmtOptions::default()).expect("sat query");
        assert_eq!(sat.verdict, SolverVerdict::Sat);
        assert!(sat.stdout.starts_with("sat\n(\n"), "stdout={}", sat.stdout);
        assert!(
            sat.stdout.contains("(define-fun x () Int "),
            "stdout={}",
            sat.stdout
        );
        assert!(
            sat.stdout.contains("(define-fun y () Int "),
            "stdout={}",
            sat.stdout
        );
        assert!(sat.model.is_some());

        let unsat_q = "(set-logic QF_LIA)\n\
                       (declare-const x Int)\n\
                       (assert (> x 5))\n\
                       (assert (< x 5))\n\
                       (check-sat)\n\
                       (get-model)\n";
        let unsat = eval_raw_smt2(unsat_q, &RawSmtOptions::default()).expect("unsat query");
        assert_eq!(unsat.verdict, SolverVerdict::Unsat);
        assert_eq!(unsat.stdout, "unsat\n");
        assert!(unsat.model.is_none());
    }

    #[test]
    fn renders_a_shared_model_term_without_expanding_its_tree() {
        crate::inproc::with_dafny_z3_context(|| {
            let _ = z3::Solver::new();
        });
        let mut definitions = "(declare-datatype Tree ((leaf) (pair (left Tree) (right Tree))))\n\
                               (define-fun t0 () Tree leaf)\n"
            .to_owned();
        for i in 1..=18 {
            let previous = i - 1;
            writeln!(
                definitions,
                "(define-fun t{i} () Tree (pair t{previous} t{previous}))"
            )
            .expect("generate a shared tree");
        }
        let sat_query = format!(
            "{definitions}(declare-const answer Tree)\n\
             (assert (= answer t18))\n(check-sat)\n(get-model)\n"
        );
        let options = RawSmtOptions {
            timeout_ms: Some(1500),
            ..RawSmtOptions::default()
        };
        let result = eval_raw_smt2(&sat_query, &options).expect("shared tree is satisfiable");
        assert_eq!(result.verdict, SolverVerdict::Sat);
        let model = result.model.expect("model with a shared tree");
        assert!(model.contains("(let (("), "{model}");
        assert_eq!(model.matches("(define-fun ").count(), 1);
        assert!(
            model.len() < 4096,
            "unexpected model length {}",
            model.len()
        );

        let binding = model
            .strip_prefix("(\n")
            .and_then(|body| body.strip_suffix(")\n"))
            .expect("model envelope");
        let replay = format!("{definitions}{binding}(assert (not (= answer t18)))\n(check-sat)\n");
        let replayed = eval_raw_smt2(&replay, &options).expect("rendered SMT-LIB model parses");
        assert_eq!(replayed.verdict, SolverVerdict::Unsat);
    }

    #[test]
    fn renders_a_deep_application_dag_with_linear_output() {
        let tree = z3::DatatypeBuilder::new("PrintTree")
            .variant("leaf", vec![])
            .variant(
                "pair",
                vec![
                    ("left", z3::DatatypeAccessor::Datatype("PrintTree".into())),
                    ("right", z3::DatatypeAccessor::Datatype("PrintTree".into())),
                ],
            )
            .finish()
            .expect("recursive tree datatype");
        let leaf = tree.variants[0].constructor.apply(&[]);
        let pair = &tree.variants[1].constructor;
        let value = (0..64).fold(leaf, |child, _| pair.apply(&[&child, &child]));
        let rendered = format_model_term(&value);
        assert_eq!(rendered.matches("(let ((").count(), 63);
        assert!(
            rendered.len() < 8192,
            "unexpected expression length {}",
            rendered.len()
        );
    }

    #[test]
    fn retains_the_ordinary_model_output() {
        let query = "(declare-const x Int)\n(assert (= x 7))\n(check-sat)\n(get-model)\n";
        let out = eval_raw_smt2(query, &RawSmtOptions::default()).expect("integer model");
        assert_eq!(out.stdout, "sat\n(\n  (define-fun x () Int 7)\n)\n");
    }

    #[test]
    fn solves_qf_lra_and_qf_nra() {
        let lra = "(set-logic QF_LRA)\n\
                   (declare-const r Real)\n\
                   (assert (> r 0.5))\n\
                   (assert (< r 1.5))\n\
                   (check-sat)\n";
        let out = eval_raw_smt2(lra, &RawSmtOptions::default()).expect("qf_lra");
        assert_eq!(out.verdict, SolverVerdict::Sat);
        assert_eq!(out.stdout, "sat\n");

        let nra = "(set-logic QF_NRA)\n\
                   (declare-const x Real)\n\
                   (assert (= (* x x) 2.0))\n\
                   (assert (> x 0.0))\n\
                   (check-sat)\n";
        let out = eval_raw_smt2(nra, &RawSmtOptions::default()).expect("qf_nra");
        assert_eq!(out.verdict, SolverVerdict::Sat);
    }

    #[test]
    fn solves_qf_s_ssrf_style_query_with_model() {
        let query = "(set-logic QF_S)\n\
                     (declare-const url String)\n\
                     (assert (str.prefixof \"http://\" url))\n\
                     (assert (str.contains url \"169.254.169.254\"))\n\
                     (assert (str.in_re url (re.++ (str.to_re \"http://\") (re.* re.allchar) (str.to_re \"/latest/meta-data\"))))\n\
                     (check-sat)\n\
                     (get-model)\n";
        let out = eval_raw_smt2(query, &RawSmtOptions::default()).expect("qf_s");
        assert_eq!(out.verdict, SolverVerdict::Sat);
        let model = out.model.expect("expected model");
        assert!(
            model.contains("(define-fun url () String "),
            "model={model}"
        );
        assert!(model.contains("169.254.169.254"), "model={model}");
    }

    #[test]
    fn preserves_comments_and_strings_containing_check_sat() {
        let query = "; (check-sat) in comment must not trigger stripping\n\
                     ; (set-logic QF_BV) in comment must be ignored\n\
                     (set-logic QF_S)\n\
                     (declare-const s String)\n\
                     (assert (= s \"literal (check-sat) and \"\"(exit)\"\"\"))\n\
                     (assert (str.contains s \"(check-sat)\"))\n\
                     (check-sat)\n\
                     (get-model)\n";
        let out = eval_raw_smt2(query, &RawSmtOptions::default()).expect("comments/strings");
        assert_eq!(out.verdict, SolverVerdict::Sat);
        let model = out.model.expect("expected model");
        assert!(model.contains("(check-sat)"), "model={model}");
    }

    #[test]
    fn respects_rlimit_and_timeout_overrides() {
        let query = "(set-logic QF_S)\n\
                     (set-option :rlimit 1000000)\n\
                     (declare-const a String)\n\
                     (declare-const b String)\n\
                     (assert (= (str.++ a b) (str.++ b a)))\n\
                     (assert (= (str.len a) 17))\n\
                     (check-sat)\n";
        let out = eval_raw_smt2(
            query,
            &RawSmtOptions {
                timeout_ms: Some(2000),
                rlimit: Some(5000),
                seed: Some(7),
            },
        )
        .expect("override query");
        assert!(
            matches!(out.verdict, SolverVerdict::Sat | SolverVerdict::Unknown),
            "unexpected verdict: {:?}",
            out.verdict
        );
    }

    #[test]
    fn works_after_dafny_z3_context_sets_global_defaults() {
        crate::inproc::with_dafny_z3_context(|| {
            let _ = z3::Solver::new();
        });
        let query = "(set-logic QF_S)\n\
                     (declare-const u String)\n\
                     (assert (str.prefixof \"https://\" u))\n\
                     (assert (str.suffixof \".example\" u))\n\
                     (check-sat)\n\
                     (get-model)\n";
        let out = eval_raw_smt2(query, &RawSmtOptions::default()).expect("after dafny defaults");
        assert_eq!(out.verdict, SolverVerdict::Sat);
        assert!(out.model.is_some());
    }
}
