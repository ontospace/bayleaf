use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use bayleaf_core::{
    Command, DafnyOptions, ExitValue, FunctionSyntax, GeneralTraits, LogAssertionDetail,
    LogBinding, LogCounterexample, LogFormatKind, LogMemberOutcome, LogMemberResult, LogSpan,
    Progress, QuantifierSyntax, Sha256, hash_hex,
};
use bayleaf_smt::resolve_cache_root;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PROG_CACHE_MAGIC: &[u8] = b"BLPROG01";
const MEMBER_CACHE_MAGIC: &[u8] = b"BLMEMB01";

/// Returns `true` when Tier 1 whole-program warm caching may be used.
#[must_use]
pub fn can_use_program_cache(opts: &DafnyOptions, stdin_override: Option<&str>) -> bool {
    opts.command == Command::Verify
        && opts.solver_option_error.is_none()
        && opts.log_format_error.is_none()
        && !opts.no_verify
        && !opts.no_cache
        && !opts.strict_fresh_solver
        && opts.solver_log.is_none()
        && opts.bprint.is_none()
        && !opts.stdin
        && stdin_override.is_none()
        // Its lines have the times of this run.
        && opts.progress != Progress::Batch
        && opts.verification_coverage_report.is_none()
        && !opts.inputs.is_empty()
}

/// Returns `true` when Tier 2 member-level incremental caching may be used.
#[must_use]
pub fn can_use_member_cache(opts: &DafnyOptions) -> bool {
    !opts.no_cache
        && opts.solver_option_error.is_none()
        && !opts.strict_fresh_solver
        && !opts.needs_unsat_cores()
        && opts.solver_log.is_none()
        && !opts.isolate_assertions
        // A cached result has no time.
        && opts.progress != Progress::Batch
        && !opts
            .boogie_options
            .iter()
            .any(|b| b == "/vcsSplitOnEveryAssert" || b == "-vcsSplitOnEveryAssert")
}

/// Deterministic cached result of a full `bayleaf verify` invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgramCacheEntry {
    pub manifest: Vec<(PathBuf, String)>,
    pub primary_basename: String,
    pub exit: ExitValue,
    pub diag_stdout: Vec<u8>,
    pub summary_stdout: Vec<u8>,
    pub log_members: Vec<LogMemberResult>,
}

/// Tier 1 whole-program manifest-validated disk cache (`<root>/prog-v1`).
#[derive(Debug, Clone)]
pub struct ProgramCache {
    dir: PathBuf,
}

impl ProgramCache {
    #[must_use]
    pub fn new() -> Self {
        Self::with_dir(resolve_cache_root().join("prog-v1"))
    }

    #[must_use]
    pub const fn with_dir(dir: PathBuf) -> Self {
        Self { dir }
    }

    /// Compute a stable cache key covering version, solver version, and all
    /// verification- and output-affecting options.
    #[must_use]
    pub fn program_key(opts: &DafnyOptions, z3_version: &str) -> String {
        let mut h = Sha256::new();
        h.update_str("bayleaf-prog-v53");
        h.update_str(env!("CARGO_PKG_VERSION"));
        h.update_str(z3_version);
        hash_verification_options(&mut h, opts);
        h.update_bool(opts.allow_warnings);
        h.update_bool(opts.allow_deprecation);
        h.update_bool(opts.warn_shadowing);
        h.update_bool(opts.warn_missing_constructor_parentheses);
        h.update_bool(opts.has_project_warning);
        hash_str_slice(&mut h, &opts.cli_warnings);
        hash_opt_path(&mut h, opts.project_file.as_deref());
        h.update_bool(opts.use_basename_for_filename);
        h.update_bool(opts.show_snippets);
        h.update_bool(opts.verbose);
        h.update_bool(opts.progress == Progress::Symbol);
        hash_str_slice(&mut h, &opts.filter_symbol);
        hash_str_slice(&mut h, &opts.filter_position);
        h.update_bool(opts.verify_included_files);
        h.update_bool(opts.isolate_assertions);
        h.update_bool(opts.warn_contradictory_assumptions);
        h.update_bool(opts.warn_redundant_assumptions);
        h.update_bool(opts.analyze_proofs);
        h.update_bool(opts.suggest_proof_refactoring);
        h.update_bool(opts.show_hints);
        hash_opt_path(&mut h, opts.verification_coverage_report.as_deref());
        h.update_bool(opts.no_timestamp_for_coverage_report);
        if opts.standard_libraries {
            h.update_bool(matches!(
                opts.translate_target.as_deref(),
                Some("rs" | "cpp" | "dfy")
            ));
        }
        hash_opt_u64(&mut h, opts.max_resource_count);
        h.update_usize(opts.log_format.len());
        for spec in &opts.log_format {
            h.update_u8(match spec.kind {
                LogFormatKind::Text => 1,
                LogFormatKind::Csv => 2,
                LogFormatKind::Trx => 3,
                LogFormatKind::Json => 4,
            });
            h.update_bool(spec.log_file_name.as_deref() == Some(Path::new("-")));
        }
        hash_opt_path(&mut h, opts.prelude.as_deref());
        // Diagnostic paths depend on the working directory and on the spelling of
        // symlinked inputs. Canonical paths alone do not identify the rendered output.
        if let Ok(cwd) = std::env::current_dir() {
            h.update_str(&cwd.to_string_lossy());
        }
        h.update_usize(opts.libraries.len());
        for lib in &opts.libraries {
            h.update_str(&lib.to_string_lossy());
            hash_canonical_path(&mut h, lib);
        }
        h.update_usize(opts.inputs.len());
        for inp in &opts.inputs {
            h.update_str(&inp.to_string_lossy());
            hash_canonical_path(&mut h, inp);
        }
        h.finish_hex()
    }

    #[must_use]
    pub fn lookup(&self, key: &str) -> Option<ProgramCacheEntry> {
        let path = self.entry_path(key);
        let bytes = fs::read(path).ok()?;
        let entry = decode_program_entry(&bytes)?;
        if entry.manifest.is_empty() {
            return None;
        }
        for (file_path, expected_sha) in &entry.manifest {
            let cur = fs::read(file_path).ok()?;
            if hash_hex(&cur) != *expected_sha {
                return None;
            }
        }
        Some(entry)
    }

    pub fn store(&self, key: &str, entry: &ProgramCacheEntry) {
        let bytes = encode_program_entry(entry);
        atomic_write(&self.entry_path(key), key, &bytes);
    }

    fn entry_path(&self, key: &str) -> PathBuf {
        let shard = key.get(..2).unwrap_or("00");
        self.dir.join(shard).join(format!("{key}.cache"))
    }
}

impl Default for ProgramCache {
    fn default() -> Self {
        Self::new()
    }
}

/// Tier 2 member-level incremental cache (`<root>/member-v1`).
#[derive(Debug, Clone)]
pub struct MemberCache {
    dir: PathBuf,
    enabled: bool,
    prefix: [u8; 32],
}

impl MemberCache {
    #[must_use]
    pub fn new(z3_version: &str, opts: &DafnyOptions) -> Self {
        Self::with_dir(resolve_cache_root().join("member-v1"), z3_version, opts)
    }

    #[must_use]
    pub fn with_dir(dir: PathBuf, z3_version: &str, opts: &DafnyOptions) -> Self {
        let mut h = Sha256::new();
        h.update_str("bayleaf-member-v15");
        h.update_str(env!("CARGO_PKG_VERSION"));
        h.update_str(z3_version);
        hash_verification_options(&mut h, opts);
        Self {
            dir,
            enabled: can_use_member_cache(opts),
            prefix: h.finish(),
        }
    }

    #[must_use]
    pub const fn is_enabled(&self) -> bool {
        self.enabled
    }

    #[must_use]
    pub fn key_for(
        &self,
        proc_name: &str,
        proc_kind: &str,
        member_dep_hash: &str,
        arithmetic_solver: Option<u32>,
    ) -> String {
        let mut h = Sha256::new();
        h.update(&self.prefix);
        h.update_str(proc_name);
        h.update_str(proc_kind);
        h.update_str(member_dep_hash);
        hash_opt_u64(&mut h, arithmetic_solver.map(u64::from));
        h.finish_hex()
    }

    #[must_use]
    pub fn lookup_correct(&self, key: &str) -> Option<u64> {
        if !self.enabled {
            return None;
        }
        let bytes = fs::read(self.entry_path(key)).ok()?;
        let mut r = Reader::new(&bytes);
        if r.read_exact(MEMBER_CACHE_MAGIC.len())? != MEMBER_CACHE_MAGIC {
            return None;
        }
        let rlimit = r.read_u64()?;
        r.ensure_eof().then_some(rlimit)
    }

    pub fn store_correct(&self, key: &str, resource_count: u64) {
        if !self.enabled {
            return;
        }
        let mut w = Writer::new(MEMBER_CACHE_MAGIC.len() + 8);
        w.write_raw(MEMBER_CACHE_MAGIC);
        w.write_u64(resource_count);
        atomic_write(&self.entry_path(key), key, &w.buf);
    }

    fn entry_path(&self, key: &str) -> PathBuf {
        let shard = key.get(..2).unwrap_or("00");
        self.dir.join(shard).join(format!("{key}.ok"))
    }
}

fn hash_verification_options(h: &mut Sha256, opts: &DafnyOptions) {
    h.update_bool(opts.unicode_char);
    h.update_bool(opts.unicode_char_explicit_false);
    h.update_bool(opts.standard_libraries);
    h.update_u8(match opts.function_syntax {
        FunctionSyntax::V3 => 0,
        FunctionSyntax::V4 => 1,
        FunctionSyntax::Migration3To4 => 2,
        FunctionSyntax::ExperimentalDefaultGhost => 3,
        FunctionSyntax::ExperimentalDefaultCompiled => 4,
        FunctionSyntax::ExperimentalPredicateAlwaysGhost => 5,
    });
    h.update_u8(match opts.quantifier_syntax {
        QuantifierSyntax::Version3 => 0,
        QuantifierSyntax::Version4 => 1,
    });
    h.update_bool(opts.type_system_refresh);
    h.update_bool(opts.general_newtypes);
    h.update_u8(match opts.general_traits {
        GeneralTraits::Legacy => 0,
        GeneralTraits::Datatype => 1,
        GeneralTraits::Full => 2,
    });
    hash_opt_u64(h, opts.effective_verification_time_limit(None));
    hash_opt_u64(h, opts.resource_limit);
    hash_opt_u64(h, opts.random_seed);
    h.update_bool(opts.disable_nonlinear_arithmetic);
    h.update_bool(opts.manual_lemma_induction);
    h.update_bool(opts.manual_triggers);
    match opts.induction_mode {
        None => h.update_u8(0),
        Some(m) => {
            h.update_u8(1);
            h.update_u8(m);
        }
    }
    h.update_bool(opts.extract_counterexample);
    h.update_bool(opts.reads_clauses_on_methods);
    h.update_bool(opts.enforce_determinism);
    h.update_bool(opts.track_print_effects);
    h.update_bool(opts.relax_definite_assignment);
    match opts.default_function_opacity.as_deref() {
        None => h.update_u8(0),
        Some(s) => {
            h.update_u8(1);
            h.update_str(s);
        }
    }
    h.update_bool(opts.allow_axioms);
    h.update_bool(opts.allow_external_contracts);
    h.update_bool(opts.referrers);
    h.update_bool(opts.optimize_erasable_datatype_wrappers);
    hash_opt_path(h, opts.solver_path.as_deref());
    // Older cache entries can reflect solver-local aliases accepted as
    // global parameters. Revalidate any program with custom settings.
    if !opts.solver_options.is_empty() || !opts.boogie_options.is_empty() {
        h.update_str("checked-smtlib-parameters");
    }
    if opts.prover_arithmetic_option {
        h.update_str("dafny-prover-arithmetic");
    }
    hash_str_slice(h, &opts.solver_options);
    hash_str_slice(h, &opts.boogie_options);
}

fn hash_opt_u64(h: &mut Sha256, v: Option<u64>) {
    match v {
        None => h.update_u8(0),
        Some(n) => {
            h.update_u8(1);
            h.update_u64(n);
        }
    }
}

fn hash_opt_path(h: &mut Sha256, p: Option<&Path>) {
    match p {
        None => h.update_u8(0),
        Some(path) => {
            h.update_u8(1);
            hash_canonical_path(h, path);
        }
    }
}

fn hash_canonical_path(h: &mut Sha256, p: &Path) {
    let resolved = fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    h.update_str(&resolved.to_string_lossy());
}

fn hash_str_slice(h: &mut Sha256, items: &[String]) {
    h.update_usize(items.len());
    for s in items {
        h.update_str(s);
    }
}

fn atomic_write(path: &Path, key: &str, bytes: &[u8]) {
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = path.with_file_name(format!("{key}.{}.{seq}.tmp", std::process::id()));
    if fs::write(&tmp, bytes).is_ok() && fs::rename(&tmp, path).is_err() {
        let _ = fs::remove_file(&tmp);
    }
}

struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    fn new(cap: usize) -> Self {
        Self {
            buf: Vec::with_capacity(cap),
        }
    }

    fn write_raw(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
    }

    fn write_u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    fn write_bool(&mut self, v: bool) {
        self.write_u8(u8::from(v));
    }

    fn write_u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn write_bytes(&mut self, bytes: &[u8]) {
        self.write_u64(bytes.len() as u64);
        self.buf.extend_from_slice(bytes);
    }

    fn write_str(&mut self, s: &str) {
        self.write_bytes(s.as_bytes());
    }

    fn write_opt<T>(&mut self, v: Option<T>, f: impl FnOnce(&mut Self, T)) {
        match v {
            None => self.write_u8(0),
            Some(v) => {
                self.write_u8(1);
                f(self, v);
            }
        }
    }

    fn write_list<T>(&mut self, items: &[T], mut f: impl FnMut(&mut Self, &T)) {
        self.write_u64(items.len() as u64);
        for item in items {
            f(self, item);
        }
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn read_exact(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.pos.checked_add(n)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        Some(slice)
    }

    fn read_u8(&mut self) -> Option<u8> {
        Some(self.read_exact(1)?[0])
    }

    fn read_bool(&mut self) -> Option<bool> {
        match self.read_u8()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    fn read_u64(&mut self) -> Option<u64> {
        let raw = self.read_exact(8)?;
        let arr: [u8; 8] = raw.try_into().ok()?;
        Some(u64::from_le_bytes(arr))
    }

    fn read_usize(&mut self) -> Option<usize> {
        usize::try_from(self.read_u64()?).ok()
    }

    fn read_bytes(&mut self) -> Option<Vec<u8>> {
        let len = self.read_usize()?;
        Some(self.read_exact(len)?.to_vec())
    }

    fn read_str(&mut self) -> Option<String> {
        String::from_utf8(self.read_bytes()?).ok()
    }

    /// `None` means corrupt input; `Some(None)` is an encoded absent value.
    #[allow(clippy::option_option)]
    fn read_opt<T>(&mut self, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<Option<T>> {
        match self.read_u8()? {
            0 => Some(None),
            1 => f(self).map(Some),
            _ => None,
        }
    }

    fn read_list<T>(&mut self, mut f: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let len = self.read_usize()?;
        // The length is untrusted, so it only bounds the preallocation.
        let mut items = Vec::with_capacity(len.min(1024));
        for _ in 0..len {
            items.push(f(self)?);
        }
        Some(items)
    }

    const fn ensure_eof(&self) -> bool {
        self.pos == self.bytes.len()
    }
}

fn encode_program_entry(entry: &ProgramCacheEntry) -> Vec<u8> {
    let mut w = Writer::new(1024);
    w.write_raw(PROG_CACHE_MAGIC);
    w.write_list(&entry.manifest, |w, (p, sha)| {
        w.write_str(&p.to_string_lossy());
        w.write_str(sha);
    });
    w.write_str(&entry.primary_basename);
    w.write_u8(entry.exit as u8);
    w.write_bytes(&entry.diag_stdout);
    w.write_bytes(&entry.summary_stdout);
    w.write_list(&entry.log_members, write_member);
    w.buf
}

fn write_member(w: &mut Writer, m: &LogMemberResult) {
    w.write_str(&m.name);
    w.write_str(&m.kind);
    w.write_u8(match m.outcome {
        LogMemberOutcome::Correct => 0,
        LogMemberOutcome::Errors => 1,
        LogMemberOutcome::TimedOut => 2,
        LogMemberOutcome::OutOfResource => 3,
        LogMemberOutcome::Inconclusive => 4,
    });
    w.write_u64(m.duration_micros);
    w.write_u64(m.resource_count);
    w.write_list(&m.assertions, |w, a| w.write_str(a));
    w.write_opt(m.span.as_ref(), write_span);
    w.write_list(&m.assertion_details, |w, d| {
        w.write_str(&d.file);
        w.write_u64(d.line as u64);
        w.write_u64(d.column as u64);
        w.write_str(&d.message);
        w.write_bool(d.failed);
        w.write_opt(d.related.as_ref(), write_span);
        w.write_opt(d.related_message.as_deref(), Writer::write_str);
    });
    w.write_opt(m.counterexample.as_ref(), |w, ce| {
        w.write_str(&ce.raw);
        w.write_list(&ce.bindings, |w, b| {
            w.write_str(&b.name);
            w.write_str(&b.value);
        });
    });
}

fn write_span(w: &mut Writer, s: &LogSpan) {
    w.write_str(&s.file);
    w.write_u64(s.line as u64);
    w.write_u64(s.column as u64);
}

fn read_span(r: &mut Reader<'_>) -> Option<LogSpan> {
    Some(LogSpan {
        file: r.read_str()?,
        line: r.read_usize()?,
        column: r.read_usize()?,
    })
}

fn read_member(r: &mut Reader<'_>) -> Option<LogMemberResult> {
    let name = r.read_str()?;
    let kind = r.read_str()?;
    let outcome = match r.read_u8()? {
        0 => LogMemberOutcome::Correct,
        1 => LogMemberOutcome::Errors,
        2 => LogMemberOutcome::TimedOut,
        3 => LogMemberOutcome::OutOfResource,
        4 => LogMemberOutcome::Inconclusive,
        _ => return None,
    };
    Some(LogMemberResult {
        random_seed: 0,
        name,
        kind,
        outcome,
        duration_micros: r.read_u64()?,
        resource_count: r.read_u64()?,
        assertions: r.read_list(Reader::read_str)?,
        span: r.read_opt(read_span)?,
        assertion_details: r.read_list(|r| {
            Some(LogAssertionDetail {
                file: r.read_str()?,
                line: r.read_usize()?,
                column: r.read_usize()?,
                message: r.read_str()?,
                failed: r.read_bool()?,
                related: r.read_opt(read_span)?,
                related_message: r.read_opt(Reader::read_str)?,
            })
        })?,
        counterexample: r.read_opt(|r| {
            Some(LogCounterexample {
                raw: r.read_str()?,
                bindings: r.read_list(|r| {
                    Some(LogBinding {
                        name: r.read_str()?,
                        value: r.read_str()?,
                    })
                })?,
            })
        })?,
    })
}

fn decode_program_entry(bytes: &[u8]) -> Option<ProgramCacheEntry> {
    let mut r = Reader::new(bytes);
    if r.read_exact(PROG_CACHE_MAGIC.len())? != PROG_CACHE_MAGIC {
        return None;
    }
    let manifest = r.read_list(|r| Some((PathBuf::from(r.read_str()?), r.read_str()?)))?;
    let primary_basename = r.read_str()?;
    let exit = match r.read_u8()? {
        0 => ExitValue::Success,
        1 => ExitValue::PreprocessingError,
        2 => ExitValue::DafnyError,
        3 => ExitValue::CompileError,
        4 => ExitValue::VerificationError,
        5 => ExitValue::FormatError,
        _ => return None,
    };
    let diag_stdout = r.read_bytes()?;
    let summary_stdout = r.read_bytes()?;
    let log_members = r.read_list(read_member)?;
    r.ensure_eof().then_some(ProgramCacheEntry {
        manifest,
        primary_basename,
        exit,
        diag_stdout,
        summary_stdout,
        log_members,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    struct TempDir(PathBuf);

    impl std::ops::Deref for TempDir {
        type Target = Path;

        fn deref(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn temp_dir(label: &str) -> TempDir {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "bayleaf_inc_unit_{label}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("mkdir");
        TempDir(dir)
    }

    #[test]
    fn solver_version_is_part_of_program_and_member_keys() {
        let dir = temp_dir("version");
        let opts = DafnyOptions::default();
        let keys = |version| {
            let member = MemberCache::with_dir(dir.join("member"), version, &opts);
            (
                ProgramCache::program_key(&opts, version),
                member.key_for("A", "Impl", "hash", None),
            )
        };
        let (old_program, old_member) = keys("5.4.1.0");
        let (program, member) = keys("4.16.0.0");
        assert_ne!(program, old_program);
        assert_ne!(member, old_member);
    }

    #[test]
    fn direct_and_prover_arithmetic_options_do_not_share_program_and_member_keys() {
        let dir = temp_dir("arithmetic");
        let cli = bayleaf_core::parse_cli_args([
            "verify",
            "--solver-option=O:smt.arith.solver=6",
            "input.dfy",
        ])
        .expect("options");
        let mut native = cli.clone();
        native.prover_arithmetic_option = false;
        assert_ne!(
            ProgramCache::program_key(&cli, "z3"),
            ProgramCache::program_key(&native, "z3")
        );
        let direct = MemberCache::with_dir(dir.join("direct"), "z3", &native);
        let prover = MemberCache::with_dir(dir.join("prover"), "z3", &cli);
        assert_ne!(
            direct.key_for("A", "Impl", "hash", None),
            prover.key_for("A", "Impl", "hash", None)
        );
        let module_key = |n| prover.key_for("A", "Impl", "hash", n);
        assert_ne!(module_key(None), module_key(Some(2)));
        assert_ne!(module_key(Some(2)), module_key(Some(6)));
    }

    #[test]
    fn program_cache_round_trips_and_invalidates_on_file_edit() {
        let dir = temp_dir("prog");
        let src_file = dir.join("test.dfy");
        fs::write(&src_file, "method M() {}\n").expect("write");
        let sha = hash_hex(b"method M() {}\n");
        let cache = ProgramCache::with_dir(dir.join("prog-v1"));
        let entry = ProgramCacheEntry {
            manifest: vec![(src_file.clone(), sha)],
            primary_basename: "test.dfy".to_owned(),
            exit: ExitValue::Success,
            diag_stdout: b"warn\n".to_vec(),
            summary_stdout: b"summary\n".to_vec(),
            log_members: vec![LogMemberResult {
                random_seed: 0,
                name: "M".to_owned(),
                kind: "correctness".to_owned(),
                outcome: LogMemberOutcome::Correct,
                duration_micros: 123,
                resource_count: 456,
                assertions: vec!["a".to_owned()],
                span: Some(LogSpan {
                    file: "test.dfy".to_owned(),
                    line: 1,
                    column: 1,
                }),
                assertion_details: Vec::new(),
                counterexample: None,
            }],
        };
        cache.store("abc123", &entry);
        assert_eq!(cache.lookup("abc123"), Some(entry));
        fs::write(&src_file, "method M() { assert true; }\n").expect("rewrite");
        assert_eq!(cache.lookup("abc123"), None);
    }

    #[test]
    fn member_cache_round_trips_and_rejects_corruption() {
        let dir = temp_dir("member");
        let opts = DafnyOptions::default();
        let cache = MemberCache::with_dir(dir.join("member-v1"), "5.4.1.0", &opts);
        let key = cache.key_for("Impl$$_module.M", "correctness", "deadbeef", None);
        cache.store_correct(&key, 999);
        assert_eq!(cache.lookup_correct(&key), Some(999));
        fs::write(cache.entry_path(&key), b"corrupt").expect("corrupt");
        assert_eq!(cache.lookup_correct(&key), None);
    }
}
