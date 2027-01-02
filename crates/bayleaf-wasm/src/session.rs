//! JSON output of verification conditions with bounded memory.
//!
//! The scripts of a large program can need more memory than a 32-bit module has, and an allocation
//! that fails is a trap that the caller cannot handle. So each script is made, written and dropped
//! before the next one, the output buffer grows with checked reservations, and a failure is an
//! error value.

use bayleaf_boogie::{BoogieProgram, translate_to_boogie};
use bayleaf_core::{DafnyOptions, Diagnostic, SourceMap, Span, json_string};
use bayleaf_resolve::ResolvedProgram;
use bayleaf_rewrite::rewrite_program;
use bayleaf_vc::{PreparedVerification, prepare_vcs_for_session};

use crate::{
    count_cert_steps, diagnostics_to_json, diagnostics_to_rich_json, json_array, span_to_json,
    span_to_range_json,
};

/// The longest string that V8 (Node, Chrome, Cloudflare Workers) can make.
pub const MAX_JS_STRING: usize = 0x1fff_ffe8;

/// A part of a session ends at the first item that reaches this size.
pub const PART_BYTES: usize = 16 << 20;

/// Free memory that must be available before each procedure and each script, for each source byte.
/// It follows the source size, because the memory of a module never becomes smaller.
const HEADROOM_PER_SOURCE_BYTE: usize = 24;
const MAX_HEADROOM: usize = 128 << 20;

/// The scripts in the output.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scripts {
    /// One standalone script for each condition.
    Standalone,
    /// Standalone scripts, and standalone batches.
    Batched,
    /// A shared preamble, and deltas for conditions and batches.
    Session,
}

#[derive(Debug, Clone, Copy)]
pub struct Shape {
    pub scripts: Scripts,
    /// Whether spans have an end and diagnostics have related spans.
    pub rich: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OutputError {
    TooLarge(usize),
    OutOfMemory,
    MissingScript,
}

impl OutputError {
    fn message(self) -> String {
        match self {
            Self::TooLarge(limit) => format!(
                "the verification conditions need more than {limit} bytes of output, which does not fit in one string; get them in parts with compile_to_vcs_session_parts, or select fewer members with a prefix filter"
            ),
            Self::MissingScript => {
                "internal error: a verification condition or a batch has no script".to_owned()
            }
            Self::OutOfMemory => "out of memory while the verification conditions were made; get them in parts with compile_to_vcs_session_parts, or select fewer members with a prefix filter".to_owned(),
        }
    }
}

/// Why the output in parts stopped before its end.
enum Stop<E> {
    Output(OutputError),
    Sink(E),
}

impl<E> From<OutputError> for Stop<E> {
    fn from(err: OutputError) -> Self {
        Self::Output(err)
    }
}

/// Whether an allocation of `bytes` succeeds now.
fn can_allocate(bytes: usize) -> bool {
    let mut probe: Vec<u8> = Vec::new();
    let ok = probe.try_reserve_exact(bytes).is_ok();
    // Without this, the compiler can remove the unused allocation.
    std::hint::black_box(&probe);
    ok
}

/// An output string that reports a failed allocation or a size above `limit` as an error.
struct Output {
    text: String,
    limit: usize,
}

impl Output {
    const fn new(limit: usize) -> Self {
        Self {
            text: String::new(),
            limit,
        }
    }

    fn push(&mut self, s: &str) -> Result<(), OutputError> {
        let len = self.text.len();
        let needed = len
            .checked_add(s.len())
            .filter(|&n| n <= self.limit)
            .ok_or(OutputError::TooLarge(self.limit))?;
        let capacity = self.text.capacity();
        if needed > capacity {
            let doubled = capacity.saturating_mul(2).min(self.limit).max(needed);
            if self.text.try_reserve_exact(doubled - len).is_err() {
                self.text
                    .try_reserve_exact(s.len())
                    .map_err(|_| OutputError::OutOfMemory)?;
            }
        }
        self.text.push_str(s);
        Ok(())
    }

    fn push_json_string(&mut self, s: &str) -> Result<(), OutputError> {
        use std::fmt::Write as _;
        // Reserve conservatively for quotes + input length; grow via push() if escapes expand it.
        let mut esc_len = 2_usize;
        for b in s.bytes() {
            esc_len = esc_len
                .checked_add(match b {
                    b'"' | b'\\' | 0x08 | 0x0C | b'\n' | b'\r' | b'\t' => 2,
                    0..=0x1F => 6,
                    _ => 1,
                })
                .ok_or(OutputError::TooLarge(self.limit))?;
        }
        let len = self.text.len();
        let needed = len
            .checked_add(esc_len)
            .filter(|&n| n <= self.limit)
            .ok_or(OutputError::TooLarge(self.limit))?;
        let capacity = self.text.capacity();
        if needed > capacity {
            let doubled = capacity.saturating_mul(2).min(self.limit).max(needed);
            if self.text.try_reserve_exact(doubled - len).is_err() {
                self.text
                    .try_reserve_exact(esc_len)
                    .map_err(|_| OutputError::OutOfMemory)?;
            }
        }
        self.text.push('"');
        let bytes = s.as_bytes();
        let mut start = 0_usize;
        for (i, &b) in bytes.iter().enumerate() {
            let esc = match b {
                b'"' => Some("\\\""),
                b'\\' => Some("\\\\"),
                0x08 => Some("\\b"),
                0x0C => Some("\\f"),
                b'\n' => Some("\\n"),
                b'\r' => Some("\\r"),
                b'\t' => Some("\\t"),
                0..=0x1F => {
                    if i > start
                        && let Some(chunk) = s.get(start..i)
                    {
                        self.text.push_str(chunk);
                    }
                    let _ = write!(self.text, "\\u{b:04x}");
                    start = i + 1;
                    continue;
                }
                _ => None,
            };
            if let Some(rep) = esc {
                if i > start
                    && let Some(chunk) = s.get(start..i)
                {
                    self.text.push_str(chunk);
                }
                self.text.push_str(rep);
                start = i + 1;
            }
        }
        if start < bytes.len()
            && let Some(tail) = s.get(start..)
        {
            self.text.push_str(tail);
        }
        self.text.push('"');
        Ok(())
    }
}

/// A program that is ready for the generation of conditions.
pub struct Lowered<'o> {
    sources: SourceMap,
    warnings: Vec<Diagnostic>,
    boogie: BoogieProgram,
    opts: &'o DafnyOptions,
    shape: Shape,
}

impl<'o> Lowered<'o> {
    /// Lower `resolved` to Boogie, and drop each earlier form of the program.
    pub fn new(
        sources: SourceMap,
        mut resolved: ResolvedProgram,
        opts: &'o DafnyOptions,
        shape: Shape,
    ) -> Self {
        let rewritten = rewrite_program(&resolved, opts);
        let warnings = std::mem::take(&mut resolved.warnings);
        drop(resolved);
        let boogie = translate_to_boogie(&rewritten, opts);
        Self {
            sources,
            warnings,
            boogie,
            opts,
            shape,
        }
    }

    /// The complete result as one JSON object of at most `limit` bytes, or an error object with
    /// the same fields.
    pub fn into_json(mut self, prefixes: &[&str], limit: usize) -> String {
        let (writer, boogie) = self.split();
        let result = writer
            .prepare(boogie, prefixes)
            .and_then(|mut prepared| writer.write_all(&mut prepared, limit));
        result.unwrap_or_else(|err| {
            let vcs = match writer.shape.scripts {
                Scripts::Standalone => "\"vcs\":[]",
                Scripts::Batched => "\"vcs\":[],\"batches\":[]",
                Scripts::Session => "\"shared_preamble\":\"\",\"vcs\":[],\"batches\":[]",
            };
            format!(
                "{{\"ok\":false,\"diagnostics\":{},{vcs}}}",
                writer.error_diagnostics(err)
            )
        })
    }

    /// Give the result to `emit` as JSON objects of about `part_bytes` bytes, and return a JSON
    /// object with the final status. Stops with the error of `emit` if it fails.
    pub fn into_parts<E>(
        mut self,
        prefixes: &[&str],
        part_bytes: usize,
        emit: &mut dyn FnMut(&str) -> Result<(), E>,
    ) -> Result<String, E> {
        let (writer, boogie) = self.split();
        let result = writer
            .prepare(boogie, prefixes)
            .map_err(Stop::from)
            .and_then(|mut prepared| writer.write_parts(&mut prepared, part_bytes, emit));
        match result {
            Ok(()) => Ok(format!("{{{},\"complete\":true}}", writer.status())),
            Err(Stop::Output(err)) => Ok(format!(
                "{{\"ok\":false,\"diagnostics\":{},\"complete\":false}}",
                writer.error_diagnostics(err)
            )),
            Err(Stop::Sink(err)) => Err(err),
        }
    }

    fn split(&mut self) -> (Writer<'_>, &mut BoogieProgram) {
        let source_bytes: usize = self.sources.files().iter().map(|f| f.text.len()).sum();
        let writer = Writer {
            headroom: source_bytes
                .saturating_mul(HEADROOM_PER_SOURCE_BYTE)
                .min(MAX_HEADROOM),
            sources: &self.sources,
            warnings: &self.warnings,
            opts: self.opts,
            shape: self.shape,
        };
        (writer, &mut self.boogie)
    }
}

struct Writer<'s> {
    headroom: usize,
    sources: &'s SourceMap,
    warnings: &'s [Diagnostic],
    opts: &'s DafnyOptions,
    shape: Shape,
}

impl Writer<'_> {
    fn prepare<'b>(
        &self,
        boogie: &'b mut BoogieProgram,
        prefixes: &[&str],
    ) -> Result<PreparedVerification<'b>, OutputError> {
        let has_memory = || can_allocate(self.headroom);
        prepare_vcs_for_session(boogie, self.opts, self.sources, prefixes, &has_memory)
            .ok_or(OutputError::OutOfMemory)
    }

    fn diagnostics(&self, diags: &[Diagnostic]) -> String {
        if self.shape.rich {
            diagnostics_to_rich_json(self.sources, diags)
        } else {
            diagnostics_to_json(self.sources, diags)
        }
    }

    fn error_diagnostics(&self, err: OutputError) -> String {
        let related = if self.shape.rich {
            ",\"related\":[]"
        } else {
            ""
        };
        format!(
            "[{{\"severity\":\"error\",\"message\":{},\"span\":null{related}}}]",
            json_string(&err.message())
        )
    }

    fn span(&self, span: Span) -> String {
        if self.shape.rich {
            span_to_range_json(self.sources, span)
        } else {
            span_to_json(self.sources, span)
        }
    }

    /// The first two fields of a result.
    fn status(&self) -> String {
        let ok = self.warnings.is_empty() || self.opts.allow_warnings;
        format!(
            "\"ok\":{ok},\"diagnostics\":{}",
            self.diagnostics(self.warnings)
        )
    }

    fn write_all(
        &self,
        prepared: &mut PreparedVerification<'_>,
        limit: usize,
    ) -> Result<String, OutputError> {
        let mut out = Output::new(limit);
        out.push("{")?;
        out.push(&self.status())?;
        if self.shape.scripts == Scripts::Session {
            out.push(",\"shared_preamble\":")?;
            out.push_json_string(&prepared.shared_preamble)?;
        }
        out.push(",\"vcs\":[")?;
        for i in 0..prepared.vcs.len() {
            if i > 0 {
                out.push(",")?;
            }
            self.write_vc(&mut out, prepared, i)?;
        }
        out.push("]")?;
        if self.shape.scripts != Scripts::Standalone {
            out.push(",\"batches\":[")?;
            for i in 0..prepared.batches.len() {
                if i > 0 {
                    out.push(",")?;
                }
                self.write_batch(&mut out, prepared, i)?;
            }
            out.push("]")?;
        }
        out.push("}")?;
        Ok(out.text)
    }

    fn write_parts<E>(
        &self,
        prepared: &mut PreparedVerification<'_>,
        part_bytes: usize,
        emit: &mut dyn FnMut(&str) -> Result<(), E>,
    ) -> Result<(), Stop<E>> {
        let (vc_count, batch_count) = (prepared.vcs.len(), prepared.batches.len());
        let mut out = Output::new(MAX_JS_STRING);
        out.push("{")?;
        out.push(&self.status())?;
        out.push(",\"shared_preamble\":")?;
        out.push_json_string(&prepared.shared_preamble)?;
        out.push(&format!(
            ",\"vc_count\":{vc_count},\"batch_count\":{batch_count}}}"
        ))?;
        emit(&out.text).map_err(Stop::Sink)?;

        let (mut vc, mut batch) = (0, 0);
        while vc < vc_count || batch < batch_count {
            out.text.clear();
            // The first item goes into the part at any size.
            let first_vc = vc;
            out.push("{\"vcs\":[")?;
            while vc < vc_count && (vc == first_vc || out.text.len() < part_bytes) {
                if vc > first_vc {
                    out.push(",")?;
                }
                self.write_vc(&mut out, prepared, vc)?;
                vc += 1;
            }
            out.push("],\"batches\":[")?;
            let first_batch = batch;
            let has_vcs = vc > first_vc;
            while vc == vc_count
                && batch < batch_count
                && ((!has_vcs && batch == first_batch) || out.text.len() < part_bytes)
            {
                if batch > first_batch {
                    out.push(",")?;
                }
                self.write_batch(&mut out, prepared, batch)?;
                batch += 1;
            }
            out.push("]}")?;
            emit(&out.text).map_err(Stop::Sink)?;
        }
        Ok(())
    }

    fn write_vc(
        &self,
        out: &mut Output,
        prepared: &mut PreparedVerification<'_>,
        i: usize,
    ) -> Result<(), OutputError> {
        if !can_allocate(self.headroom) {
            return Err(OutputError::OutOfMemory);
        }
        let script = if self.shape.scripts == Scripts::Session {
            let mut proved_all = false;
            let mut fast_path_steps = 0_usize;
            let mut narrow_mask: Option<Vec<bool>> = None;
            if let Some((plan, pruned)) = prepared.plan_and_pruned(i) {
                let decls = prepared.boogie_decls();
                if let Some(cert) = bayleaf_prover::try_prove_unsat(decls, plan, pruned) {
                    proved_all = true;
                    fast_path_steps = count_cert_steps(&cert);
                } else if plan.assertions.len() > 1 && plan.resource_limit.is_none() {
                    let (mask, steps) =
                        bayleaf_prover::prove_assertions_with_steps(decls, plan, pruned);
                    if !mask.is_empty()
                        && mask.len() == plan.assertions.len()
                        && mask.iter().all(|&p| p)
                    {
                        proved_all = true;
                        fast_path_steps = steps;
                    } else if mask.iter().any(|&p| p) {
                        narrow_mask = Some(mask);
                    }
                }
            }
            if let Some(mask) = narrow_mask {
                prepared.narrow_proved_assertions(i, &mask);
            }
            let vc = &prepared.vcs[i];
            out.push(&format!(
                "{{\"index\":{i},\"name\":{},\"member\":{},\"kind\":{},\"span\":{},",
                json_string(&vc.name),
                json_string(&vc.member_name),
                json_string(vc.kind),
                self.span(vc.span)
            ))?;
            out.push(&format!(
                "\"uses_shared\":{},\"proved_by_fast_path\":{},",
                vc.uses_shared, proved_all
            ))?;
            if self.shape.rich {
                out.push(&format!("\"fast_path_steps\":{fast_path_steps},"))?;
            }
            if proved_all {
                Some(String::new())
            } else {
                prepared.session_vc_smt2(i, self.opts)
            }
        } else {
            let vc = &prepared.vcs[i];
            out.push(&format!(
                "{{\"index\":{i},\"name\":{},\"member\":{},\"kind\":{},\"span\":{},",
                json_string(&vc.name),
                json_string(&vc.member_name),
                json_string(vc.kind),
                self.span(vc.span)
            ))?;
            prepared.vc_smt2(i, self.opts)
        };
        let vc = &prepared.vcs[i];
        out.push("\"smt2\":")?;
        out.push_json_string(&script.ok_or(OutputError::MissingScript)?)?;
        let flag_names = json_array(vc.flag_names.iter().map(|f| json_string(f)));
        let assertions = json_array(vc.assertions.iter().map(|a| {
            let null = || "null".to_owned();
            format!(
                "{{\"id\":{},\"span\":{},\"message\":{},\"related\":{},\"related_message\":{}}}",
                a.id,
                self.span(a.span),
                json_string(a.diagnostic_message()),
                a.related.map_or_else(null, |r| self.span(r)),
                a.related_message.as_deref().map_or_else(null, json_string)
            )
        }));
        out.push(&format!(
            ",\"flag_names\":{flag_names},\"assertions\":{assertions}}}"
        ))
    }

    fn write_batch(
        &self,
        out: &mut Output,
        prepared: &PreparedVerification<'_>,
        i: usize,
    ) -> Result<(), OutputError> {
        if !can_allocate(self.headroom) {
            return Err(OutputError::OutOfMemory);
        }
        let batch = &prepared.batches[i];
        let vc_indices = json_array(batch.vc_indices.iter().map(ToString::to_string));
        out.push(&format!("{{\"vc_indices\":{vc_indices},"))?;
        let session = self.shape.scripts == Scripts::Session;
        if session {
            out.push(&format!("\"uses_shared\":{},", batch.uses_shared))?;
        }
        let script = prepared.session_batch_smt2(batch, session && batch.uses_shared, self.opts);
        out.push("\"smt2\":")?;
        out.push_json_string(&script.ok_or(OutputError::MissingScript)?)?;
        out.push("}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{default_opts, parse_and_resolve};
    use bayleaf_core::{JsonVal, parse_json};
    use bayleaf_vc::prepare_vcs_batched_filtered;
    use std::convert::Infallible;
    use std::fmt::Write as _;

    const SESSION: Shape = Shape {
        scripts: Scripts::Session,
        rich: false,
    };

    /// `count` lemmas that all use `count` functions, so the scripts grow with the square of `count`.
    fn generated_program(count: usize) -> String {
        let mut src = String::from("datatype State = State(items: map<int, int>, n: int)\n");
        for i in 0..count {
            let _ = writeln!(
                src,
                "predicate P{i}(s: State) {{ s.n >= {i} && {i} in s.items }}"
            );
        }
        let all: Vec<String> = (0..count).map(|i| format!("P{i}(s)")).collect();
        let _ = writeln!(src, "predicate Inv(s: State) {{ {} }}", all.join(" && "));
        for i in 0..count {
            let _ = writeln!(
                src,
                "lemma Check_{i}(s: State) requires Inv(s) ensures P{i}(s) {{ assert s.n >= {i}; }}"
            );
        }
        for (name, exists) in [
            ("Check_small", ""),
            ("Vacuity_a", "exists s: State :: P0(s)"),
        ] {
            let ensures = if exists.is_empty() { "true" } else { exists };
            let _ = writeln!(src, "lemma {name}() ensures {ensures} {{ }}");
        }
        src
    }

    fn lowered<'o>(src: &str, opts: &'o DafnyOptions, shape: Shape) -> Lowered<'o> {
        let (sources, resolved) = parse_and_resolve(src, "in.dfy", opts, true).expect("resolves");
        Lowered::new(sources, resolved, opts, shape)
    }

    fn strings<'j>(result: &'j JsonVal, list: &str) -> Vec<&'j str> {
        let items = result.get(list).and_then(JsonVal::as_array).expect("list");
        items
            .iter()
            .map(|item| item.get("smt2").and_then(JsonVal::as_str).expect("smt2"))
            .collect()
    }

    /// The scripts made one at a time are the scripts that the eager preparation keeps, and the
    /// session keeps none.
    #[test]
    fn session_scripts_equal_the_eager_scripts_and_are_not_kept() {
        let opts = default_opts(10);
        let src = generated_program(12);
        for prefixes in [
            &[][..],
            &["Check_", "Vacuity_"],
            &["Check_1"],
            &["Vacuity_"],
            &["-"],
        ] {
            let mut eager_program = lowered(&src, &opts, SESSION);
            for cmd in eager_program
                .boogie
                .procs
                .iter_mut()
                .flat_map(|p| &mut p.body)
            {
                cmd.split_goals();
            }
            let mut program = lowered(&src, &opts, SESSION);
            let sources = &eager_program.sources;
            let mut eager =
                prepare_vcs_batched_filtered(&eager_program.boogie, &opts, sources, prefixes);
            let session = prepare_vcs_for_session(
                &mut program.boogie,
                &opts,
                &program.sources,
                prefixes,
                &|| true,
            )
            .expect("has memory");
            assert_eq!(session.shared_preamble, eager.shared_preamble);
            assert_eq!(session.vcs.len(), eager.vcs.len());
            assert_eq!(session.batches.len(), eager.batches.len());
            for i in 0..eager.vcs.len() {
                assert!(session.vcs[i].smt2.is_empty() && session.vcs[i].smt2_delta.is_empty());
                eager.materialize_vc_delta(i, &opts);
                eager.materialize_vc_smt2(i, &opts);
                let vc = &eager.vcs[i];
                let expected = if vc.uses_shared {
                    &vc.smt2_delta
                } else {
                    &vc.smt2
                };
                assert_eq!(session.vcs[i].name, vc.name);
                assert_eq!(session.vcs[i].uses_shared, vc.uses_shared);
                assert_eq!(session.session_vc_smt2(i, &opts).as_ref(), Some(expected));
                assert_eq!(session.vc_smt2(i, &opts).as_ref(), Some(&vc.smt2));
            }
            for (batch, old) in session.batches.iter().zip(&eager.batches) {
                assert!(batch.smt2.is_empty() && batch.smt2_delta.is_empty());
                assert_eq!(batch.vc_indices, old.vc_indices);
                assert_eq!(batch.uses_shared, old.uses_shared);
                let full = session.session_batch_smt2(batch, false, &opts);
                assert_eq!(full.as_ref(), Some(&old.smt2));
                if old.uses_shared {
                    let delta = session.session_batch_smt2(batch, true, &opts);
                    assert_eq!(delta.as_ref(), Some(&old.smt2_delta));
                }
            }
        }
    }

    #[test]
    fn output_above_the_limit_is_an_error_value() {
        let opts = default_opts(10);
        let src = generated_program(12);
        let full = lowered(&src, &opts, SESSION).into_json(&[], MAX_JS_STRING);
        let exact = lowered(&src, &opts, SESSION).into_json(&[], full.len());
        assert_eq!(exact, full);
        for scripts in [Scripts::Standalone, Scripts::Batched, Scripts::Session] {
            for rich in [false, true] {
                let shape = Shape { scripts, rich };
                let text = lowered(&src, &opts, shape).into_json(&[], 10_000);
                let result = parse_json(&text).expect("error is JSON");
                assert_eq!(result.get("ok").and_then(JsonVal::as_bool), Some(false));
                assert!(text.contains("more than 10000 bytes of output"), "{text}");
                assert_eq!(strings(&result, "vcs"), Vec::<&str>::new());
            }
        }
    }

    #[test]
    fn a_batch_without_a_script_is_an_error() {
        let opts = default_opts(10);
        let mut program = lowered(&generated_program(4), &opts, SESSION);
        let (writer, boogie) = program.split();
        let mut prepared = writer.prepare(boogie, &[]).expect("has memory");
        let missing = prepared.vcs.len();
        prepared.batches[0].vc_indices = vec![missing];
        let result = writer.write_all(&mut prepared, MAX_JS_STRING);
        assert_eq!(result, Err(OutputError::MissingScript));
    }

    #[test]
    fn missing_memory_stops_the_preparation() {
        let opts = default_opts(10);
        let mut program = lowered(&generated_program(4), &opts, SESSION);
        let calls = std::cell::Cell::new(0);
        let has_memory = || {
            calls.set(calls.get() + 1);
            calls.get() < 3
        };
        let sources = &program.sources;
        let prepared =
            prepare_vcs_for_session(&mut program.boogie, &opts, sources, &[], &has_memory);
        assert!(prepared.is_none());
        assert_eq!(calls.get(), 3);
    }

    #[test]
    fn parts_hold_the_complete_result_in_order() {
        let opts = default_opts(10);
        let src = generated_program(12);
        let full = lowered(&src, &opts, SESSION).into_json(&[], MAX_JS_STRING);
        let full = parse_json(&full).expect("JSON");
        for part_bytes in [1, 20_000, PART_BYTES] {
            let mut parts = Vec::new();
            let status = lowered(&src, &opts, SESSION).into_parts(&[], part_bytes, &mut |part| {
                parts.push(parse_json(part).expect("part is JSON"));
                Ok::<(), Infallible>(())
            });
            let Ok(status) = status;
            assert_eq!(status, "{\"ok\":true,\"diagnostics\":[],\"complete\":true}");
            let (header, items) = parts.split_first().expect("header");
            assert_eq!(
                header.get("shared_preamble").and_then(JsonVal::as_str),
                full.get("shared_preamble").and_then(JsonVal::as_str)
            );
            for (list, count) in [("vcs", "vc_count"), ("batches", "batch_count")] {
                let expected = strings(&full, list);
                let actual: Vec<&str> = items.iter().flat_map(|p| strings(p, list)).collect();
                assert_eq!(actual, expected);
                let count = header.get(count).and_then(JsonVal::as_u64);
                assert_eq!(count, u64::try_from(expected.len()).ok());
            }
            if part_bytes == 1 {
                let count = strings(&full, "vcs").len() + strings(&full, "batches").len();
                assert_eq!(items.len(), count);
            }
        }
    }

    #[test]
    fn a_failed_sink_stops_the_parts() {
        let opts = default_opts(10);
        let mut calls = 0;
        let result = lowered(&generated_program(4), &opts, SESSION).into_parts(&[], 1, &mut |_| {
            calls += 1;
            if calls == 2 { Err("stop") } else { Ok(()) }
        });
        assert_eq!(result, Err("stop"));
        assert_eq!(calls, 2);
    }
}
