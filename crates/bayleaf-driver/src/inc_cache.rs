use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use bayleaf_core::{
    Command, DafnyOptions, ExitValue, FunctionSyntax, GeneralTraits, LogAssertionDetail,
    LogBinding, LogCounterexample, LogFormatKind, LogMemberOutcome, LogMemberResult, LogSpan,
    QuantifierSyntax, Sha256, hash_hex,
};
use bayleaf_smt::resolve_cache_root;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PROG_CACHE_MAGIC: &[u8] = b"BLPROG01";
const MEMBER_CACHE_MAGIC: &[u8] = b"BLMEMB01";

/// Returns `true` when Tier 1 whole-program warm caching may be used.
#[must_use]
pub fn can_use_program_cache(opts: &DafnyOptions, stdin_override: Option<&str>) -> bool {
    opts.command == Command::Verify
        && !opts.no_verify
        && !opts.no_cache
        && !opts.strict_fresh_solver
        && opts.solver_log.is_none()
        && opts.bprint.is_none()
        && !opts.stdin
        && stdin_override.is_none()
        && !opts.inputs.is_empty()
}

/// Returns `true` when Tier 2 member-level incremental caching may be used.
#[must_use]
pub fn can_use_member_cache(opts: &DafnyOptions) -> bool {
    !opts.no_cache
        && !opts.strict_fresh_solver
        && opts.solver_log.is_none()
        && !opts.isolate_assertions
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
        h.update_str("bayleaf-prog-v1");
        h.update_str(env!("CARGO_PKG_VERSION"));
        h.update_str(z3_version);
        hash_verification_options(&mut h, opts);
        h.update_bool(opts.allow_warnings);
        h.update_bool(opts.allow_deprecation);
        h.update_bool(opts.use_basename_for_filename);
        h.update_bool(opts.show_snippets);
        hash_str_slice(&mut h, &opts.filter_symbol);
        hash_str_slice(&mut h, &opts.filter_position);
        h.update_bool(opts.verify_included_files);
        h.update_bool(opts.isolate_assertions);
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
        h.update_usize(opts.libraries.len());
        for lib in &opts.libraries {
            hash_canonical_path(&mut h, lib);
        }
        h.update_usize(opts.inputs.len());
        for inp in &opts.inputs {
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
        h.update_str("bayleaf-member-v1");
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
    pub fn key_for(&self, proc_name: &str, proc_kind: &str, member_dep_hash: &str) -> String {
        let mut h = Sha256::new();
        h.update(&self.prefix);
        h.update_str(proc_name);
        h.update_str(proc_kind);
        h.update_str(member_dep_hash);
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
    h.update_u8(match opts.general_traits {
        GeneralTraits::Legacy => 0,
        GeneralTraits::Datatype => 1,
        GeneralTraits::Full => 2,
    });
    hash_opt_u64(h, opts.verification_time_limit);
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

    const fn ensure_eof(&self) -> bool {
        self.pos == self.bytes.len()
    }
}

fn encode_program_entry(entry: &ProgramCacheEntry) -> Vec<u8> {
    let mut w = Writer::new(1024);
    w.write_raw(PROG_CACHE_MAGIC);
    w.write_u64(entry.manifest.len() as u64);
    for (p, sha) in &entry.manifest {
        w.write_str(&p.to_string_lossy());
        w.write_str(sha);
    }
    w.write_str(&entry.primary_basename);
    w.write_u8(entry.exit as u8);
    w.write_bytes(&entry.diag_stdout);
    w.write_bytes(&entry.summary_stdout);
    w.write_u64(entry.log_members.len() as u64);
    for m in &entry.log_members {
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
        w.write_u64(m.assertions.len() as u64);
        for a in &m.assertions {
            w.write_str(a);
        }
        write_opt_span(&mut w, m.span.as_ref());
        w.write_u64(m.assertion_details.len() as u64);
        for d in &m.assertion_details {
            w.write_str(&d.file);
            w.write_u64(d.line as u64);
            w.write_u64(d.column as u64);
            w.write_str(&d.message);
            w.write_bool(d.failed);
            write_opt_span(&mut w, d.related.as_ref());
            match d.related_message.as_deref() {
                None => w.write_u8(0),
                Some(rm) => {
                    w.write_u8(1);
                    w.write_str(rm);
                }
            }
        }
        match m.counterexample.as_ref() {
            None => w.write_u8(0),
            Some(ce) => {
                w.write_u8(1);
                w.write_str(&ce.raw);
                w.write_u64(ce.bindings.len() as u64);
                for b in &ce.bindings {
                    w.write_str(&b.name);
                    w.write_str(&b.value);
                }
            }
        }
    }
    w.buf
}

fn write_opt_span(w: &mut Writer, sp: Option<&LogSpan>) {
    match sp {
        None => w.write_u8(0),
        Some(s) => {
            w.write_u8(1);
            w.write_str(&s.file);
            w.write_u64(s.line as u64);
            w.write_u64(s.column as u64);
        }
    }
}

fn read_opt_span(r: &mut Reader<'_>) -> Result<Option<LogSpan>, ()> {
    match r.read_u8().ok_or(())? {
        0 => Ok(None),
        1 => Ok(Some(LogSpan {
            file: r.read_str().ok_or(())?,
            line: r.read_usize().ok_or(())?,
            column: r.read_usize().ok_or(())?,
        })),
        _ => Err(()),
    }
}

#[allow(clippy::too_many_lines)]
fn decode_program_entry(bytes: &[u8]) -> Option<ProgramCacheEntry> {
    let mut r = Reader::new(bytes);
    if r.read_exact(PROG_CACHE_MAGIC.len())? != PROG_CACHE_MAGIC {
        return None;
    }
    let manifest_len = r.read_usize()?;
    let mut manifest = Vec::with_capacity(manifest_len.min(1024));
    for _ in 0..manifest_len {
        let path = PathBuf::from(r.read_str()?);
        let sha = r.read_str()?;
        manifest.push((path, sha));
    }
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
    let member_len = r.read_usize()?;
    let mut log_members = Vec::with_capacity(member_len.min(4096));
    for _ in 0..member_len {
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
        let duration_micros = r.read_u64()?;
        let resource_count = r.read_u64()?;
        let asserts_len = r.read_usize()?;
        let mut assertions = Vec::with_capacity(asserts_len.min(4096));
        for _ in 0..asserts_len {
            assertions.push(r.read_str()?);
        }
        let span = read_opt_span(&mut r).ok()?;
        let details_len = r.read_usize()?;
        let mut assertion_details = Vec::with_capacity(details_len.min(4096));
        for _ in 0..details_len {
            let file = r.read_str()?;
            let line = r.read_usize()?;
            let column = r.read_usize()?;
            let message = r.read_str()?;
            let failed = r.read_bool()?;
            let related = read_opt_span(&mut r).ok()?;
            let related_message = match r.read_u8()? {
                0 => None,
                1 => Some(r.read_str()?),
                _ => return None,
            };
            assertion_details.push(LogAssertionDetail {
                file,
                line,
                column,
                message,
                failed,
                related,
                related_message,
            });
        }
        let counterexample = match r.read_u8()? {
            0 => None,
            1 => {
                let raw = r.read_str()?;
                let bind_len = r.read_usize()?;
                let mut bindings = Vec::with_capacity(bind_len.min(4096));
                for _ in 0..bind_len {
                    let bname = r.read_str()?;
                    let bval = r.read_str()?;
                    bindings.push(LogBinding {
                        name: bname,
                        value: bval,
                    });
                }
                Some(LogCounterexample { raw, bindings })
            }
            _ => return None,
        };
        log_members.push(LogMemberResult {
            name,
            kind,
            outcome,
            duration_micros,
            resource_count,
            assertions,
            span,
            assertion_details,
            counterexample,
        });
    }
    if !r.ensure_eof() {
        return None;
    }
    Some(ProgramCacheEntry {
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

    fn temp_dir(label: &str) -> PathBuf {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "bayleaf_inc_unit_{label}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("mkdir");
        dir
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
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn member_cache_round_trips_and_rejects_corruption() {
        let dir = temp_dir("member");
        let opts = DafnyOptions::default();
        let cache = MemberCache::with_dir(dir.join("member-v1"), "5.4.1.0", &opts);
        let key = cache.key_for("Impl$$_module.M", "correctness", "deadbeef");
        cache.store_correct(&key, 999);
        assert_eq!(cache.lookup_correct(&key), Some(999));
        fs::write(cache.entry_path(&key), b"corrupt").expect("corrupt");
        assert_eq!(cache.lookup_correct(&key), None);
        let _ = fs::remove_dir_all(&dir);
    }
}
