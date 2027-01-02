use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

use bayleaf_boogie::{BBinOp, BUnOp, BoogieDecl, BoogieExpr, BoogieSort};
use bayleaf_core::{DafnyOptions, Sha256, hash_hex};
use bayleaf_vc::{PrunedDecls, VcPlan};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Resolve the root cache directory (`BAYLEAF_CACHE_DIR`, else `$HOME/.cache/bayleaf`,
/// else `<temp>/bayleaf-cache`).
#[must_use]
pub fn resolve_cache_root() -> PathBuf {
    if let Some(env_dir) = env::var_os("BAYLEAF_CACHE_DIR") {
        return PathBuf::from(env_dir);
    }
    if let Some(home) = env::var_os("HOME") {
        let p = Path::new(&home).join(".cache").join("bayleaf");
        if fs::create_dir_all(&p).is_ok() {
            return p;
        }
    }
    env::temp_dir().join("bayleaf-cache")
}

/// Cached deterministic verdict for a single verification condition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CachedVcVerdict {
    Unsat {
        resource_count: u64,
    },
    Sat {
        failing_assertions: Vec<usize>,
        resource_count: u64,
    },
}

/// Lazily computes and caches structural SHA-256 hashes for declarations in a `BoogieProgram`.
pub struct DeclHashCache<'a> {
    decls: &'a [BoogieDecl],
    hashes: Vec<OnceLock<[u8; 32]>>,
}

impl<'a> DeclHashCache<'a> {
    #[must_use]
    pub fn new(decls: &'a [BoogieDecl]) -> Self {
        let hashes = vec![OnceLock::new(); decls.len()];
        Self { decls, hashes }
    }

    #[must_use]
    pub fn hash_of(&self, idx: usize) -> [u8; 32] {
        let Some(slot) = self.hashes.get(idx) else {
            return [0_u8; 32];
        };
        *slot.get_or_init(|| {
            let mut h = Sha256::new();
            hash_boogie_decl(&mut h, &self.decls[idx]);
            h.finish()
        })
    }
}

/// Sound verification cache keyed by compiler + solver version + options + SMT2 or structural IR.
#[derive(Debug, Clone)]
pub struct UnsatCache {
    dir: PathBuf,
    enabled: bool,
    prefix_key: String,
    ir_prefix_sha: Sha256,
}

impl UnsatCache {
    #[must_use]
    pub fn new(z3_version: &str, opts: &DafnyOptions) -> Self {
        let dir = resolve_cache_root().join("vc-cache-v3");
        Self::with_dir(dir, z3_version, opts)
    }

    /// Construct a cache backed by an explicit directory (useful for isolated tests).
    #[must_use]
    pub fn with_dir(dir: PathBuf, z3_version: &str, opts: &DafnyOptions) -> Self {
        let enabled = !opts.no_cache
            && !opts.strict_fresh_solver
            && !opts.needs_unsat_cores()
            && opts.solver_log.is_none();
        let mut prefix_key = String::new();
        prefix_key.push_str(if opts.prover_arithmetic_option {
            "bayleaf-vc-v10-prover-arithmetic-"
        } else {
            "bayleaf-vc-v10-"
        });
        prefix_key.push_str(env!("CARGO_PKG_VERSION"));
        prefix_key.push('\0');
        prefix_key.push_str(z3_version);
        prefix_key.push('\0');
        for sopt in &opts.solver_options {
            prefix_key.push_str(sopt);
            prefix_key.push('\0');
        }
        prefix_key.push('\0');
        for bopt in &opts.boogie_options {
            prefix_key.push_str(bopt);
            prefix_key.push('\0');
        }
        prefix_key.push('\0');
        if let Some(tl) = opts.effective_verification_time_limit(None) {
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
        let mut ir_prefix_sha = Sha256::new();
        ir_prefix_sha.update_str("ir-v4");
        ir_prefix_sha.update_str(&prefix_key);
        Self {
            dir,
            enabled,
            prefix_key,
            ir_prefix_sha,
        }
    }

    #[must_use]
    pub const fn is_enabled(&self) -> bool {
        self.enabled
    }

    #[must_use]
    pub fn key_for(&self, smt2: &str) -> String {
        let mut material = Vec::with_capacity(self.prefix_key.len() + smt2.len() + 6);
        material.extend_from_slice(b"smt2\0");
        material.extend_from_slice(self.prefix_key.as_bytes());
        material.push(0);
        material.extend_from_slice(smt2.as_bytes());
        hash_hex(&material)
    }

    /// Compute a zero-SMT2-allocation structural cache key directly from `VcPlan` and `PrunedDecls`.
    #[must_use]
    pub fn structural_key_for(
        &self,
        plan: &VcPlan,
        pruned: &PrunedDecls<'_>,
        decl_hashes: &DeclHashCache<'_>,
    ) -> String {
        let mut h = self.ir_prefix_sha.clone();
        hash_opt_u64(&mut h, plan.time_limit);
        hash_opt_u64(&mut h, plan.resource_limit);
        hash_opt_u64(&mut h, plan.arithmetic_solver.map(u64::from));
        h.update_usize(pruned.indices.len());
        for &idx in &pruned.indices {
            h.update(&decl_hashes.hash_of(idx));
        }
        h.update_usize(plan.dsa_vars.len());
        for (name, sort) in &plan.dsa_vars {
            h.update_str(name);
            hash_boogie_sort(&mut h, sort);
        }
        h.update_usize(plan.bool_defs.len());
        for (name, expr) in &plan.bool_defs {
            h.update_str(name);
            hash_boogie_expr(&mut h, expr);
        }
        hash_boogie_expr(&mut h, &plan.goal_formula);
        h.finish_hex()
    }

    #[must_use]
    pub fn lookup_unsat(&self, key: &str) -> Option<u64> {
        match self.lookup_cached(key, false)? {
            CachedVcVerdict::Unsat { resource_count } => Some(resource_count),
            CachedVcVerdict::Sat { .. } => None,
        }
    }

    #[must_use]
    pub fn lookup_cached(&self, key: &str, allow_sat: bool) -> Option<CachedVcVerdict> {
        if !self.enabled {
            return None;
        }
        let path = self.entry_path(key);
        let content = fs::read_to_string(path).ok()?;
        let mut lines = content.lines();
        let tag = lines.next()?.trim();
        match tag {
            "unsat" => {
                let resource_count = lines
                    .next()
                    .and_then(|s| s.trim().parse::<u64>().ok())
                    .unwrap_or(0);
                Some(CachedVcVerdict::Unsat { resource_count })
            }
            // Older "sat" entries could contain only the first five models.
            "sat-v2" if allow_sat => {
                let rlimit = lines.next()?.trim().parse::<u64>().ok()?;
                let flags_line = lines.next().unwrap_or("").trim();
                let failing_assertions = if flags_line.is_empty() {
                    Vec::new()
                } else {
                    flags_line
                        .split(',')
                        .map(|tok| tok.trim().parse::<usize>().ok())
                        .collect::<Option<Vec<_>>>()?
                };
                Some(CachedVcVerdict::Sat {
                    failing_assertions,
                    resource_count: rlimit,
                })
            }
            _ => None,
        }
    }

    pub fn store_unsat(&self, key: &str, resource_count: u64) {
        self.write_entry(key, &format!("unsat\n{resource_count}\n"));
    }

    pub fn store_sat(&self, key: &str, failing_assertions: &[usize], resource_count: u64) {
        let flags = failing_assertions
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",");
        self.write_entry(key, &format!("sat-v2\n{resource_count}\n{flags}\n"));
    }

    fn write_entry(&self, key: &str, payload: &str) {
        if !self.enabled {
            return;
        }
        let path = self.entry_path(key);
        if let Some(parent) = path.parent() {
            let _ = fs::create_dir_all(parent);
        }
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = path.with_file_name(format!("{key}.{}.{seq}.tmp", std::process::id()));
        if fs::write(&tmp, payload).is_ok() && fs::rename(&tmp, &path).is_err() {
            let _ = fs::remove_file(&tmp);
        }
    }

    fn entry_path(&self, key: &str) -> PathBuf {
        let shard = key.get(..2).unwrap_or("00");
        self.dir.join(shard).join(format!("{key}.vc"))
    }
}

fn hash_opt_u64(h: &mut Sha256, val: Option<u64>) {
    match val {
        None => h.update_u8(0),
        Some(v) => {
            h.update_u8(1);
            h.update_u64(v);
        }
    }
}

fn hash_opt_i32(h: &mut Sha256, val: Option<i32>) {
    match val {
        None => h.update_u8(0),
        Some(v) => {
            h.update_u8(1);
            h.update(&v.to_le_bytes());
        }
    }
}

fn hash_boogie_decl(h: &mut Sha256, decl: &BoogieDecl) {
    match decl {
        BoogieDecl::Sort(name) => {
            h.update_u8(1);
            h.update_str(name);
        }
        BoogieDecl::Const {
            name, sort, unique, ..
        } => {
            h.update_u8(2);
            h.update_str(name);
            hash_boogie_sort(h, sort);
            h.update_bool(*unique);
        }
        BoogieDecl::Function {
            name,
            params,
            ret,
            body,
            ..
        } => {
            h.update_u8(3);
            h.update_str(name);
            h.update_usize(params.len());
            for (pn, ps) in params {
                h.update_str(pn);
                hash_boogie_sort(h, ps);
            }
            hash_boogie_sort(h, ret);
            match body {
                None => h.update_u8(0),
                Some(b) => {
                    h.update_u8(1);
                    hash_boogie_expr(h, b);
                }
            }
        }
        BoogieDecl::Axiom { expr, .. } => {
            h.update_u8(4);
            hash_boogie_expr(h, expr);
        }
        BoogieDecl::GatedAxiom { expr, gate, .. } => {
            h.update_u8(5);
            h.update_str(gate);
            hash_boogie_expr(h, expr);
        }
        BoogieDecl::Definition { expr, name, .. } => {
            h.update_u8(6);
            h.update_str(name);
            hash_boogie_expr(h, expr);
        }
    }
}

fn hash_boogie_sort(h: &mut Sha256, sort: &BoogieSort) {
    match sort {
        BoogieSort::Bool => h.update_u8(1),
        BoogieSort::Int => h.update_u8(2),
        BoogieSort::Char => h.update_u8(3),
        BoogieSort::Real => h.update_u8(4),
        BoogieSort::Fp32 => h.update_u8(18),
        BoogieSort::Fp64 => h.update_u8(19),
        BoogieSort::BitVec(w) => {
            h.update_u8(5);
            h.update_u32(*w);
        }
        BoogieSort::Box => h.update_u8(6),
        BoogieSort::LayerType => h.update_u8(7),
        BoogieSort::Seq => h.update_u8(8),
        BoogieSort::Set => h.update_u8(9),
        BoogieSort::MultiSet => h.update_u8(10),
        BoogieSort::Map => h.update_u8(11),
        BoogieSort::Datatype => h.update_u8(12),
        BoogieSort::Handle => h.update_u8(13),
        BoogieSort::Ref => h.update_u8(14),
        BoogieSort::Field => h.update_u8(15),
        BoogieSort::Heap => h.update_u8(16),
        BoogieSort::Named(s) => {
            h.update_u8(17);
            h.update_str(s);
        }
    }
}

const fn bunop_tag(op: BUnOp) -> u8 {
    match op {
        BUnOp::Not => 1,
        BUnOp::Neg => 2,
        BUnOp::BvNot => 3,
        BUnOp::BvNeg => 4,
    }
}

const fn bbinop_tag(op: BBinOp) -> u8 {
    match op {
        BBinOp::Equiv => 1,
        BBinOp::Implies => 2,
        BBinOp::And => 3,
        BBinOp::Or => 4,
        BBinOp::Eq => 5,
        BBinOp::Neq => 6,
        BBinOp::Lt => 7,
        BBinOp::Le => 8,
        BBinOp::Gt => 9,
        BBinOp::Ge => 10,
        BBinOp::Add => 11,
        BBinOp::Sub => 12,
        BBinOp::Mul => 13,
        BBinOp::Div => 14,
        BBinOp::RealDiv => 15,
        BBinOp::Mod => 16,
        BBinOp::BvAdd => 17,
        BBinOp::BvSub => 18,
        BBinOp::BvMul => 19,
        BBinOp::BvUDiv => 20,
        BBinOp::BvURem => 21,
        BBinOp::BvAnd => 22,
        BBinOp::BvOr => 23,
        BBinOp::BvXor => 24,
        BBinOp::BvShl => 25,
        BBinOp::BvLShr => 26,
        BBinOp::BvULt => 27,
        BBinOp::BvULe => 28,
        BBinOp::BvUGt => 29,
        BBinOp::BvUGe => 30,
    }
}

#[allow(clippy::too_many_lines)]
fn hash_boogie_expr(h: &mut Sha256, expr: &BoogieExpr) {
    match expr {
        BoogieExpr::BoolLit(b) => {
            h.update_u8(1);
            h.update_bool(*b);
        }
        BoogieExpr::IntLit(s) => {
            h.update_u8(2);
            h.update_str(s);
        }
        BoogieExpr::RealLit(s) => {
            h.update_u8(3);
            h.update_str(s);
        }
        BoogieExpr::Fp32Lit(bits) => {
            h.update_u8(20);
            h.update_u32(*bits);
        }
        BoogieExpr::Fp64Lit(bits) => {
            h.update_u8(21);
            h.update_u64(*bits);
        }
        BoogieExpr::BvLit(val, w) => {
            h.update_u8(4);
            h.update_str(val);
            h.update_u32(*w);
        }
        BoogieExpr::BvZeroExtend(k, e) => {
            h.update_u8(5);
            h.update_u32(*k);
            hash_boogie_expr(h, e);
        }
        BoogieExpr::BvExtract(hi, lo, e) => {
            h.update_u8(6);
            h.update_u32(*hi);
            h.update_u32(*lo);
            hash_boogie_expr(h, e);
        }
        BoogieExpr::BvToInt(e) => {
            h.update_u8(7);
            hash_boogie_expr(h, e);
        }
        BoogieExpr::IntToBv(w, e) => {
            h.update_u8(8);
            h.update_u32(*w);
            hash_boogie_expr(h, e);
        }
        BoogieExpr::Var(s) => {
            h.update_u8(9);
            h.update_str(s);
        }
        BoogieExpr::App(name, args) => {
            h.update_u8(10);
            h.update_str(name);
            h.update_usize(args.len());
            for a in args {
                hash_boogie_expr(h, a);
            }
        }
        BoogieExpr::Unary(op, e) => {
            h.update_u8(11);
            h.update_u8(bunop_tag(*op));
            hash_boogie_expr(h, e);
        }
        BoogieExpr::Binary(op, l, r) => {
            h.update_u8(12);
            h.update_u8(bbinop_tag(*op));
            hash_boogie_expr(h, l);
            hash_boogie_expr(h, r);
        }
        BoogieExpr::Ite(c, t, e) => {
            h.update_u8(13);
            hash_boogie_expr(h, c);
            hash_boogie_expr(h, t);
            hash_boogie_expr(h, e);
        }
        BoogieExpr::Select(a, i) => {
            h.update_u8(14);
            hash_boogie_expr(h, a);
            hash_boogie_expr(h, i);
        }
        BoogieExpr::Store(a, i, v) => {
            h.update_u8(15);
            hash_boogie_expr(h, a);
            hash_boogie_expr(h, i);
            hash_boogie_expr(h, v);
        }
        BoogieExpr::ConstArray(idx_s, val_s, v) => {
            h.update_u8(16);
            hash_boogie_sort(h, idx_s);
            hash_boogie_sort(h, val_s);
            hash_boogie_expr(h, v);
        }
        BoogieExpr::Let(binds, body) => {
            h.update_u8(17);
            h.update_usize(binds.len());
            for (n, v) in binds {
                h.update_str(n);
                hash_boogie_expr(h, v);
            }
            hash_boogie_expr(h, body);
        }
        BoogieExpr::Quant {
            is_forall,
            vars,
            triggers,
            weight,
            body,
        } => {
            h.update_u8(18);
            h.update_bool(*is_forall);
            h.update_usize(vars.len());
            for (n, s) in vars {
                h.update_str(n);
                hash_boogie_sort(h, s);
            }
            h.update_usize(triggers.len());
            for tg in triggers {
                h.update_usize(tg.len());
                for t in tg {
                    hash_boogie_expr(h, t);
                }
            }
            hash_opt_i32(h, *weight);
            hash_boogie_expr(h, body);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct TempDir(PathBuf);

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn test_temp_dir(label: &str) -> TempDir {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "bayleaf_vc_cache_test_{label}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        TempDir(dir)
    }

    fn simple_plan(goal: BoogieExpr) -> VcPlan {
        VcPlan {
            dsa_vars: vec![("x".to_owned(), BoogieSort::Int)],
            bool_defs: Vec::new(),
            goal_formula: goal,
            wp_goal: None,
            assertions: Vec::new(),
            parts: None,
            time_limit: None,
            revealed: None,
            arithmetic_solver: None,
            resource_limit: None,
            track_ids: Vec::new(),
            visible_fn_dep_ids: Vec::new(),
        }
    }

    #[test]
    fn direct_and_prover_arithmetic_options_do_not_share_vc_keys() {
        let dir = test_temp_dir("arithmetic");
        let cli = bayleaf_core::parse_cli_args([
            "verify",
            "--solver-option=O:smt.arith.solver=6",
            "input.dfy",
        ])
        .expect("options");
        let mut native = cli.clone();
        native.prover_arithmetic_option = false;
        let direct = UnsatCache::with_dir(dir.0.clone(), "z3", &native);
        let prover = UnsatCache::with_dir(dir.0.clone(), "z3", &cli);
        assert_ne!(direct.key_for("query"), prover.key_for("query"));
    }

    #[test]
    fn structural_key_is_deterministic_and_sensitive() {
        let opts = DafnyOptions::default();
        let dir1 = test_temp_dir("det");
        let cache = UnsatCache::with_dir(dir1.0.clone(), "5.4.1.0", &opts);
        let decls = vec![BoogieDecl::Const {
            name: "c".to_owned(),
            sort: BoogieSort::Int,
            unique: false,
            uses: Vec::new(),
        }];
        let dh = DeclHashCache::new(&decls);
        let p1 = simple_plan(BoogieExpr::bin(
            BBinOp::Gt,
            BoogieExpr::var("x"),
            BoogieExpr::int(0),
        ));
        let p2 = simple_plan(BoogieExpr::bin(
            BBinOp::Ge,
            BoogieExpr::var("x"),
            BoogieExpr::int(0),
        ));
        let pruned = PrunedDecls {
            decls: decls.iter().collect(),
            indices: vec![0],
        };
        let k1a = cache.structural_key_for(&p1, &pruned, &dh);
        let k1b = cache.structural_key_for(&p1, &pruned, &dh);
        let k2 = cache.structural_key_for(&p2, &pruned, &dh);
        assert_eq!(k1a, k1b);
        assert_ne!(k1a, k2);

        let pinned = UnsatCache::with_dir(dir1.0.clone(), "4.16.0.0", &opts);
        assert_ne!(cache.key_for("query"), pinned.key_for("query"));
        assert_ne!(k1a, pinned.structural_key_for(&p1, &pruned, &dh));

        let mut annotated = p1.clone();
        annotated.arithmetic_solver = Some(2);
        let two = cache.structural_key_for(&annotated, &pruned, &dh);
        annotated.arithmetic_solver = Some(6);
        let six = cache.structural_key_for(&annotated, &pruned, &dh);
        assert_ne!(two, k1a);
        assert_ne!(two, six);

        let mut opts_boogie = opts;
        opts_boogie
            .boogie_options
            .push("/proverOpt:O:foo=1".to_owned());
        let dir2 = test_temp_dir("opt");
        let cache2 = UnsatCache::with_dir(dir2.0.clone(), "5.4.1.0", &opts_boogie);
        assert_ne!(k1a, cache2.structural_key_for(&p1, &pruned, &dh));
    }

    #[test]
    fn stores_and_loads_unsat_and_sat_verdicts() {
        let guard = test_temp_dir("roundtrip");
        let opts = DafnyOptions::default();
        let cache = UnsatCache::with_dir(guard.0.clone(), "5.4.1.0", &opts);
        cache.store_unsat("k_unsat", 12345);
        cache.store_sat("k_sat", &[0, 3], 6789);
        assert_eq!(
            cache.lookup_cached("k_unsat", false),
            Some(CachedVcVerdict::Unsat {
                resource_count: 12345
            })
        );
        assert_eq!(cache.lookup_cached("k_sat", false), None);
        assert_eq!(
            cache.lookup_cached("k_sat", true),
            Some(CachedVcVerdict::Sat {
                failing_assertions: vec![0, 3],
                resource_count: 6789,
            })
        );
    }
}
