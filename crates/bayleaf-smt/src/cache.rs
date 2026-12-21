use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use bayleaf_core::{DafnyOptions, hash_hex};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Sound `unsat`-only verification cache keyed by compiler + solver version + options + SMT2.
#[derive(Debug, Clone)]
pub struct UnsatCache {
    dir: PathBuf,
    enabled: bool,
    prefix_key: String,
}

impl UnsatCache {
    #[must_use]
    pub fn new(z3_version: &str, opts: &DafnyOptions) -> Self {
        let enabled = !opts.no_cache && !opts.strict_fresh_solver && opts.solver_log.is_none();
        let dir = resolve_cache_dir();
        let mut prefix_key = String::new();
        prefix_key.push_str("bayleaf-v");
        prefix_key.push_str(env!("CARGO_PKG_VERSION"));
        prefix_key.push('\0');
        prefix_key.push_str(z3_version);
        prefix_key.push('\0');
        for sopt in &opts.solver_options {
            prefix_key.push_str(sopt);
            prefix_key.push('\0');
        }
        prefix_key.push('\0');
        if let Some(tl) = opts.verification_time_limit {
            let _ = write!(prefix_key, "tl={tl};");
        }
        if let Some(rl) = opts.resource_limit {
            let _ = write!(prefix_key, "rl={rl};");
        }
        if let Some(seed) = opts.random_seed {
            let _ = write!(prefix_key, "seed={seed};");
        }
        if opts.disable_nonlinear_arithmetic {
            prefix_key.push_str("no-nl;");
        }
        Self {
            dir,
            enabled,
            prefix_key,
        }
    }

    #[must_use]
    pub const fn is_enabled(&self) -> bool {
        self.enabled
    }

    #[must_use]
    pub fn key_for(&self, smt2: &str) -> String {
        let mut material = Vec::with_capacity(self.prefix_key.len() + smt2.len() + 1);
        material.extend_from_slice(self.prefix_key.as_bytes());
        material.push(0);
        material.extend_from_slice(smt2.as_bytes());
        hash_hex(&material)
    }

    #[must_use]
    pub fn lookup_unsat(&self, key: &str) -> Option<u64> {
        if !self.enabled {
            return None;
        }
        let path = self.entry_path(key);
        let content = fs::read_to_string(path).ok()?;
        let mut lines = content.lines();
        if lines.next()?.trim() != "unsat" {
            return None;
        }
        let rlimit = lines
            .next()
            .and_then(|s| s.trim().parse::<u64>().ok())
            .unwrap_or(0);
        Some(rlimit)
    }

    pub fn store_unsat(&self, key: &str, resource_count: u64) {
        if !self.enabled {
            return;
        }
        let path = self.entry_path(key);
        if let Some(parent) = path.parent() {
            let _ = fs::create_dir_all(parent);
        }
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = path.with_file_name(format!("{key}.{}.{seq}.tmp", std::process::id()));
        let payload = format!("unsat\n{resource_count}\n");
        if fs::write(&tmp, payload).is_ok() && fs::rename(&tmp, &path).is_err() {
            let _ = fs::remove_file(&tmp);
        }
    }

    fn entry_path(&self, key: &str) -> PathBuf {
        let shard = key.get(..2).unwrap_or("00");
        self.dir.join(shard).join(format!("{key}.unsat"))
    }
}

fn resolve_cache_dir() -> PathBuf {
    if let Some(env_dir) = env::var_os("BAYLEAF_CACHE_DIR") {
        return PathBuf::from(env_dir);
    }
    if let Some(home) = env::var_os("HOME") {
        let p = Path::new(&home)
            .join(".cache")
            .join("bayleaf")
            .join("vc-cache-v1");
        if fs::create_dir_all(&p).is_ok() {
            return p;
        }
    }
    env::temp_dir().join("bayleaf-vc-cache-v1")
}
