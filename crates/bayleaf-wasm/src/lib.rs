//! Single-threaded, in-memory WebAssembly entry point for `bayleaf`.
//!
//! Designed for Cloudflare Workers (`workerd`) and browser environments with
//! zero filesystem, OS thread, or subprocess access.

use std::path::PathBuf;

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{
    DafnyOptions, Diagnostic, LogAssertionDetail, LogCounterexample, LogMemberOutcome,
    LogMemberResult, LogSpan, Severity, SourceMap, Span, format_json_log, json_string,
};
use bayleaf_resolve::resolve_units;
use bayleaf_rewrite::rewrite_program;
use bayleaf_syntax::{LoadedUnit, lex, parse};
use bayleaf_vc::{
    VcBatch, VerificationCondition, generate_vcs, prepare_vcs_batched, prepare_vcs_batched_filtered,
};
use wasm_bindgen::prelude::*;

/// Return the Bayleaf crate version.
#[wasm_bindgen]
#[must_use]
pub fn version() -> String {
    env!("CARGO_PKG_VERSION").to_owned()
}

fn default_opts(timeout_secs: u32) -> DafnyOptions {
    DafnyOptions {
        no_cache: true,
        verification_time_limit: (timeout_secs > 0).then(|| u64::from(timeout_secs)),
        ..DafnyOptions::default()
    }
}

fn json_array(items: impl Iterator<Item = String>) -> String {
    format!("[{}]", items.collect::<Vec<_>>().join(","))
}

fn span_to_json(sources: &SourceMap, span: Span) -> String {
    sources.get(span.file).map_or_else(
        || "null".to_owned(),
        |f| {
            let lc = f.line_col(span.start);
            format!(
                "{{\"file\":{},\"line\":{},\"column\":{}}}",
                json_string(&f.display_path(false)),
                lc.line,
                lc.col_one_based
            )
        },
    )
}

fn diagnostics_to_json(sources: &SourceMap, diags: &[Diagnostic]) -> String {
    json_array(diags.iter().map(|d| {
        let sp = span_to_json(sources, d.span);
        let sev = match d.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Info => "info",
        };
        format!(
            "{{\"severity\":\"{sev}\",\"message\":{},\"span\":{sp}}}",
            json_string(&d.message)
        )
    }))
}

fn parse_error_json(sources: &SourceMap, diags: &[Diagnostic], include_batches: bool) -> String {
    let batches = if include_batches {
        ",\"batches\":[]"
    } else {
        ""
    };
    format!(
        "{{\"ok\":false,\"diagnostics\":{},\"vcs\":[]{batches}}}",
        diagnostics_to_json(sources, diags)
    )
}

fn parse_and_resolve(
    source: &str,
    filename: &str,
    opts: &DafnyOptions,
    include_batches: bool,
) -> Result<(SourceMap, bayleaf_resolve::ResolvedProgram), String> {
    let mut sources = SourceMap::new();
    let file_id = sources.add_file(filename, true, source.to_owned());
    let (tokens, lex_diags) = lex(file_id, source, opts.unicode_char);
    let (program, parse_diags) = parse(&tokens, opts);
    let mut diags = lex_diags;
    diags.extend(parse_diags);
    if !diags.is_empty() {
        return Err(parse_error_json(&sources, &diags, include_batches));
    }
    let unit = LoadedUnit {
        file_id,
        path: PathBuf::from(filename),
        is_root: true,
        is_library: false,
        program,
    };
    match resolve_units(&[unit], opts) {
        Ok(resolved) => Ok((sources, resolved)),
        Err(res_diags) => Err(parse_error_json(&sources, &res_diags, include_batches)),
    }
}

/// Parse and resolve an in-memory Dafny source string.
///
/// Returns JSON: `{"ok":bool,"diagnostics":[{"severity":"error"|"warning"|"info","message":string,"span":object|null}]}`.
#[wasm_bindgen]
#[must_use]
pub fn resolve_dafny(source: &str, filename: &str) -> String {
    let opts = default_opts(0);
    match parse_and_resolve(source, filename, &opts, false) {
        Ok((sources, resolved)) => {
            let ok = resolved.warnings.is_empty() || opts.allow_warnings;
            format!(
                "{{\"ok\":{ok},\"diagnostics\":{}}}",
                diagnostics_to_json(&sources, &resolved.warnings)
            )
        }
        Err(err_json) => err_json,
    }
}

/// `proved_flags` selects session mode: shared-preamble deltas plus per-VC fast-path results.
fn vcs_to_json(
    sources: &SourceMap,
    vcs: &[VerificationCondition],
    proved_flags: Option<&[bool]>,
) -> String {
    json_array(vcs.iter().enumerate().map(|(i, vc)| {
        let sp = span_to_json(sources, vc.span);
        let smt2_body = if proved_flags.is_some() && vc.uses_shared {
            &vc.smt2_delta
        } else {
            &vc.smt2
        };
        let session_fields = proved_flags.map_or_else(String::new, |flags| {
            let proved = flags.get(i).copied().unwrap_or(false);
            format!(
                "\"uses_shared\":{},\"proved_by_fast_path\":{proved},",
                vc.uses_shared
            )
        });
        let flag_names = json_array(vc.flag_names.iter().map(|f| json_string(f)));
        let assertions = json_array(vc.assertions.iter().map(|a| {
            let asp = span_to_json(sources, a.span);
            let rsp = a
                .related
                .map_or_else(|| "null".to_owned(), |r| span_to_json(sources, r));
            let rmsg = a
                .related_message
                .as_deref()
                .map_or_else(|| "null".to_owned(), json_string);
            format!(
                "{{\"id\":{},\"span\":{asp},\"message\":{},\"related\":{rsp},\"related_message\":{rmsg}}}",
                a.id,
                json_string(&a.message)
            )
        }));
        format!(
            "{{\"index\":{i},\"name\":{},\"member\":{},\"kind\":{},\"span\":{sp},{session_fields}\"smt2\":{},\"flag_names\":{flag_names},\"assertions\":{assertions}}}",
            json_string(&vc.name),
            json_string(&vc.member_name),
            json_string(vc.kind),
            json_string(smt2_body)
        )
    }))
}

fn batches_to_json(batches: &[VcBatch], session_mode: bool) -> String {
    json_array(batches.iter().map(|batch| {
        let vc_indices = json_array(batch.vc_indices.iter().map(ToString::to_string));
        let body = if session_mode && batch.uses_shared {
            &batch.smt2_delta
        } else {
            &batch.smt2
        };
        let session_fields = if session_mode {
            format!("\"uses_shared\":{},", batch.uses_shared)
        } else {
            String::new()
        };
        format!(
            "{{\"vc_indices\":{vc_indices},{session_fields}\"smt2\":{}}}",
            json_string(body)
        )
    }))
}

/// Compile an in-memory Dafny source string all the way to SMT-LIB2 VCs.
///
/// Returns JSON: `{"ok":bool,"diagnostics":[...],"vcs":[...]}`.
#[wasm_bindgen]
#[must_use]
pub fn compile_to_vcs(source: &str, filename: &str, timeout_secs: u32) -> String {
    let opts = default_opts(timeout_secs);
    let (sources, resolved) = match parse_and_resolve(source, filename, &opts, false) {
        Ok(pair) => pair,
        Err(err_json) => return err_json,
    };
    let rewritten = rewrite_program(&resolved, &opts);
    let boogie = translate_to_boogie(&rewritten, &opts);
    let vcs = generate_vcs(&boogie, &opts, &sources);
    let ok = resolved.warnings.is_empty() || opts.allow_warnings;
    format!(
        "{{\"ok\":{ok},\"diagnostics\":{},\"vcs\":{}}}",
        diagnostics_to_json(&sources, &resolved.warnings),
        vcs_to_json(&sources, &vcs, None)
    )
}

/// Compile an in-memory Dafny source string into disjunctive SMT-LIB2 batches plus
/// materialized per-VC fallback SMT-LIB2 queries.
///
/// Returns JSON: `{"ok":bool,"diagnostics":[...],"vcs":[...],"batches":[{"vc_indices":[...],"smt2":"..."}]}`.
#[wasm_bindgen]
#[must_use]
pub fn compile_to_vcs_batched(source: &str, filename: &str, timeout_secs: u32) -> String {
    let opts = default_opts(timeout_secs);
    let (sources, resolved) = match parse_and_resolve(source, filename, &opts, true) {
        Ok(pair) => pair,
        Err(err_json) => return err_json,
    };
    let rewritten = rewrite_program(&resolved, &opts);
    let boogie = translate_to_boogie(&rewritten, &opts);
    let mut prepared = prepare_vcs_batched(&boogie, &opts, &sources);
    for i in 0..prepared.vcs.len() {
        prepared.materialize_vc_smt2(i, &opts);
    }
    let ok = resolved.warnings.is_empty() || opts.allow_warnings;
    format!(
        "{{\"ok\":{ok},\"diagnostics\":{},\"vcs\":{},\"batches\":{}}}",
        diagnostics_to_json(&sources, &resolved.warnings),
        vcs_to_json(&sources, &prepared.vcs, None),
        batches_to_json(&prepared.batches, false)
    )
}

/// Compile an in-memory Dafny source string into a shared preamble plus compact
/// per-VC and per-batch SMT-LIB2 deltas for persistent solver sessions.
#[wasm_bindgen]
#[must_use]
pub fn compile_to_vcs_session(source: &str, filename: &str, timeout_secs: u32) -> String {
    compile_to_vcs_session_filtered(source, filename, timeout_secs, "")
}

/// Compile an in-memory Dafny source into a shared preamble and deltas, filtered by prefix.
///
/// Filters procedures by comma-separated `member_name` prefixes (empty string includes all).
#[wasm_bindgen]
#[must_use]
pub fn compile_to_vcs_session_filtered(
    source: &str,
    filename: &str,
    timeout_secs: u32,
    member_prefixes_csv: &str,
) -> String {
    let opts = default_opts(timeout_secs);
    let (sources, resolved) = match parse_and_resolve(source, filename, &opts, true) {
        Ok(pair) => pair,
        Err(err_json) => {
            return err_json.replacen(
                "{\"ok\":false,",
                "{\"ok\":false,\"shared_preamble\":\"\",",
                1,
            );
        }
    };
    let prefixes: Vec<&str> = member_prefixes_csv
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    let rewritten = rewrite_program(&resolved, &opts);
    let boogie = translate_to_boogie(&rewritten, &opts);
    let mut prepared = prepare_vcs_batched_filtered(&boogie, &opts, &sources, &prefixes);
    let proved_flags: Vec<bool> = (0..prepared.vcs.len())
        .map(|i| {
            prepared.plan_and_pruned(i).is_some_and(|(plan, pruned)| {
                bayleaf_prover::try_prove_unsat(prepared.boogie_decls(), plan, pruned).is_some()
            })
        })
        .collect();
    for i in 0..prepared.vcs.len() {
        prepared.materialize_vc_delta(i, &opts);
    }
    let ok = resolved.warnings.is_empty() || opts.allow_warnings;
    format!(
        "{{\"ok\":{ok},\"diagnostics\":{},\"shared_preamble\":{},\"vcs\":{},\"batches\":{}}}",
        diagnostics_to_json(&sources, &resolved.warnings),
        json_string(&prepared.shared_preamble),
        vcs_to_json(&sources, &prepared.vcs, Some(&proved_flags)),
        batches_to_json(&prepared.batches, true)
    )
}

/// Build a `format_json_log` report from pre-compiled VC metadata and solver verdicts.
///
/// Each line in `verdicts_tsv` has up to 9 tab-separated fields:
/// `member\tkind\toutcome\tduration_micros\tresource_count\tassertion_msg\tcounterexample_raw\tline\tcolumn`.
/// The trailing `line` and `column` fields are optional and default to 1.
/// Passing empty `verdicts_tsv` returns an empty version-1 report.
#[wasm_bindgen]
#[must_use]
pub fn finalize_report(compiled_file: &str, verdicts_tsv: &str) -> String {
    let mut members = Vec::new();
    for line in verdicts_tsv.lines().filter(|l| !l.trim().is_empty()) {
        let cols: Vec<&str> = line.split('\t').collect();
        let col = |i: usize| cols.get(i).copied();
        let name = col(0).unwrap_or("unknown").to_owned();
        let kind = col(1).unwrap_or("correctness").to_owned();
        let outcome = match col(2).unwrap_or("Inconclusive") {
            "Correct" | "Unsat" => LogMemberOutcome::Correct,
            "Errors" | "Sat" => LogMemberOutcome::Errors,
            "TimedOut" => LogMemberOutcome::TimedOut,
            "OutOfResource" => LogMemberOutcome::OutOfResource,
            _ => LogMemberOutcome::Inconclusive,
        };
        let duration_micros = col(3).and_then(|s| s.parse().ok()).unwrap_or(0);
        let resource_count = col(4).and_then(|s| s.parse().ok()).unwrap_or(0);
        let msg = col(5).unwrap_or("").to_owned();
        let ce_raw = col(6).unwrap_or("").replace("\\n", "\n");
        let line_no = col(7).and_then(|s| s.parse().ok()).unwrap_or(1);
        let col_no = col(8).and_then(|s| s.parse().ok()).unwrap_or(1);
        let span = Some(LogSpan {
            file: compiled_file.to_owned(),
            line: line_no,
            column: col_no,
        });
        let assertion_details = if msg.is_empty() {
            Vec::new()
        } else {
            vec![LogAssertionDetail {
                file: compiled_file.to_owned(),
                line: line_no,
                column: col_no,
                message: msg,
                failed: outcome == LogMemberOutcome::Errors,
                related: None,
                related_message: None,
            }]
        };
        let counterexample = (outcome == LogMemberOutcome::Errors && !ce_raw.trim().is_empty())
            .then(|| LogCounterexample::from_raw(ce_raw));
        members.push(LogMemberResult {
            name,
            kind,
            outcome,
            duration_micros,
            resource_count,
            assertions: Vec::new(),
            span,
            assertion_details,
            counterexample,
        });
    }
    format_json_log(&members)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolves_and_compiles_in_memory_dafny_to_vcs() {
        let src = "\
method Inc(x: int) returns (y: int)
  requires x >= 0
  ensures y > x
{
  y := x + 1;
}
";
        let resolved = resolve_dafny(src, "model.dfy");
        assert!(resolved.contains("\"ok\":true"), "resolved={resolved}");

        let compiled = compile_to_vcs(src, "model.dfy", 10);
        assert!(compiled.contains("\"ok\":true"), "compiled={compiled}");
        assert!(compiled.contains("\"smt2\":"), "compiled={compiled}");
        assert!(compiled.contains("Inc"), "compiled={compiled}");
    }

    #[test]
    fn reports_parse_error_and_finalizes_json_report() {
        let bad = resolve_dafny("method Broken( { }", "bad.dfy");
        assert!(bad.contains("\"ok\":false"), "bad={bad}");

        let tsv = "Bad\tcorrectness\tErrors\t1200\t42\tassertion could not be proved\tCounterexample:\\nx = 0\t4\t3\n";
        let rep = finalize_report("model.dfy", tsv);
        assert!(rep.contains("\"version\":1"), "rep={rep}");
        assert!(rep.contains("\"outcome\":\"Errors\""), "rep={rep}");
        assert!(rep.contains("\"name\":\"x\",\"value\":\"0\""), "rep={rep}");
    }

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn enforces_dafny_411_parity_rules_in_wasm() {
        let uscore = resolve_dafny("method M() { var _x := 1; }", "u.dfy");
        assert!(uscore.contains("\"ok\":false"), "uscore={uscore}");
        assert!(
            uscore.contains("cannot declare identifier beginning with underscore"),
            "uscore={uscore}"
        );

        let ctor_param = resolve_dafny("datatype D = A(_x: int)", "c.dfy");
        assert!(
            ctor_param.contains("\"ok\":true"),
            "ctor_param={ctor_param}"
        );

        let kw = resolve_dafny("method M() { var assigned := 1; }", "k.dfy");
        assert!(kw.contains("\"ok\":false"), "kw={kw}");

        let kw_expr = resolve_dafny("method M(a: array<int>) { assert assigned(a); }", "ke.dfy");
        assert!(kw_expr.contains("\"ok\":true"), "kw_expr={kw_expr}");

        let bare_assume = resolve_dafny("method M() { assume true; }", "a.dfy");
        assert!(
            bare_assume.contains("\"ok\":false"),
            "bare_assume={bare_assume}"
        );
        assert!(
            bare_assume.contains("\"severity\":\"warning\""),
            "bare_assume={bare_assume}"
        );
        assert!(
            bare_assume.contains("assume statement has no {:axiom} annotation"),
            "bare_assume={bare_assume}"
        );

        let axiom_assume = resolve_dafny("method M() { assume {:axiom} true; }", "ax.dfy");
        assert!(
            axiom_assume.contains("\"ok\":true"),
            "axiom_assume={axiom_assume}"
        );

        let pure_fn = compile_to_vcs(
            "function Add(a: int, b: int): int requires a >= 0 { a + b }",
            "pf.dfy",
            10,
        );
        assert!(pure_fn.contains("\"ok\":true"), "pure_fn={pure_fn}");
        assert!(
            !pure_fn.contains("CheckWellformed"),
            "pure_fn emitted spurious WF VC: {pure_fn}"
        );

        let bad_upd = resolve_dafny(
            "datatype D = D(x: int)\nmethod M(d: D) { var d2 := d.(y := 1); }",
            "upd.dfy",
        );
        assert!(bad_upd.contains("\"ok\":false"), "bad_upd={bad_upd}");
        assert!(
            bad_upd.contains("member 'y' does not exist in datatype 'D'"),
            "bad_upd={bad_upd}"
        );

        let bad_ord = resolve_dafny(r#"method M() { var b := "a" >= "b"; }"#, "ord.dfy");
        assert!(bad_ord.contains("\"ok\":false"), "bad_ord={bad_ord}");
        assert!(bad_ord.contains("arguments to >="), "bad_ord={bad_ord}");

        let bad_card = resolve_dafny("method M(x: int) { var n := |x|; }", "card.dfy");
        assert!(bad_card.contains("\"ok\":false"), "bad_card={bad_card}");
        assert!(
            bad_card.contains("size operator expects a collection argument"),
            "bad_card={bad_card}"
        );
    }

    #[test]
    fn compiles_batched_vcs_with_materialized_fallbacks() {
        let src = "\
method M1(x: int) returns (y: int) ensures y == x + 1 { y := x + 1; }
method M2(x: int) returns (y: int) ensures y == x + 2 { y := x + 2; }
method M3(x: int) returns (y: int) ensures y == x + 3 { y := x + 3; }
method M4(x: int) returns (y: int) ensures y == x + 4 { y := x + 4; }
";
        let out = compile_to_vcs_batched(src, "batch.dfy", 10);
        assert!(out.contains("\"ok\":true"), "out={out}");
        assert!(out.contains("\"batches\":[{\"vc_indices\":["), "out={out}");
        assert!(
            !out.contains("\"smt2\":\"\""),
            "empty fallback smt2 in out={out}"
        );

        let bad = compile_to_vcs_batched("method Broken( { }", "bad.dfy", 10);
        assert!(bad.contains("\"ok\":false"), "bad={bad}");
        assert!(bad.contains("\"batches\":[]"), "bad={bad}");

        let dt_src = "\
datatype Rec = Rec(a: int, b: string)
datatype World = World(items: map<int, Rec>)
predicate Pre_ok(w: World, k: int) { k in w.items }
method Check_A(w: World, k: int) returns (w2: World) requires k in w.items ensures k in w2.items { w2 := w; }
method Check_B(w: World, k: int) returns (w2: World) requires k in w.items ensures k in w2.items { w2 := w; }
method Check_C(w: World, k: int) returns (w2: World) requires k in w.items ensures k in w2.items { w2 := w; }
method Pre_skip(w: World, k: int) returns (b: bool) { b := k in w.items; }
";
        let dt_batched = compile_to_vcs_batched(dt_src, "dt.dfy", 10);
        let sess = compile_to_vcs_session(dt_src, "dt.dfy", 10);
        assert!(sess.contains("\"ok\":true"), "sess={sess}");
        assert!(sess.contains("\"uses_shared\":true"), "sess={sess}");
        assert!(
            sess.len() < dt_batched.len(),
            "session JSON ({}) should be smaller than batched JSON ({})",
            sess.len(),
            dt_batched.len()
        );
        let filtered = compile_to_vcs_session_filtered(dt_src, "dt.dfy", 10, "Check_,Vacuity_");
        assert!(filtered.contains("\"ok\":true"), "filtered={filtered}");
        assert!(
            filtered.contains("\"member\":\"Check_A\""),
            "filtered={filtered}"
        );
        assert!(
            !filtered.contains("\"member\":\"Pre_skip\""),
            "filtered should exclude Pre_skip: {filtered}"
        );
        let sess_bad = compile_to_vcs_session("method Broken( { }", "bad.dfy", 10);
        assert!(sess_bad.contains("\"ok\":false"), "sess_bad={sess_bad}");
        assert!(
            sess_bad.contains("\"shared_preamble\":\"\""),
            "sess_bad={sess_bad}"
        );

        let provable = "\
method Simple(x: int) returns (y: int)
  requires x >= 0
  ensures y >= 1
{
  y := x + 1;
}
";
        let sp = compile_to_vcs_session(provable, "sp.dfy", 10);
        assert!(sp.contains("\"ok\":true"), "sp={sp}");
        assert!(
            sp.contains("\"proved_by_fast_path\":true"),
            "expected fast path proof on Simple: sp={sp}"
        );

        let invalid = "\
method Bad(x: int) returns (y: int)
  requires x >= 0
  ensures y > 10
{
  y := x;
}
";
        let si = compile_to_vcs_session(invalid, "si.dfy", 10);
        assert!(si.contains("\"ok\":true"), "si={si}");
        assert!(
            si.contains("\"proved_by_fast_path\":false"),
            "invalid method must not be proved by fast path: si={si}"
        );
    }
}
