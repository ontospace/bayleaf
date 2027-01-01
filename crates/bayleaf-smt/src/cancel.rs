//! Cooperative cancellation of a solve from another thread.
//!
//! A token is ambient: [`with_cancel_token`] installs it for the current thread and the solver
//! pool passes it on to its workers. Raw queries can also set a per-check deadline.

use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::time::{Duration, Instant};

use z3::Context;

/// Pause between two interrupts of a cancelled solve.
const INTERRUPT_INTERVAL: Duration = Duration::from_millis(10);

thread_local! {
    static CURRENT: RefCell<Option<CancelToken>> = const { RefCell::new(None) };
}

#[derive(Debug, Default)]
struct CancelState {
    cancelled: AtomicBool,
    lock: Mutex<()>,
    changed: Condvar,
}

/// Shared flag that stops the solves running under it.
#[derive(Debug, Clone, Default)]
pub struct CancelToken(Arc<CancelState>);

impl CancelToken {
    /// Interrupt running Z3 checks and stop further ones from starting.
    pub fn cancel(&self) {
        self.signal(&self.0.cancelled);
    }

    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.0.cancelled.load(Ordering::SeqCst)
    }

    /// Set `flag` under the lock, so that a waiter cannot miss it, and wake every waiter.
    fn signal(&self, flag: &AtomicBool) {
        let _guard = self.0.lock.lock().unwrap_or_else(PoisonError::into_inner);
        flag.store(true, Ordering::SeqCst);
        self.0.changed.notify_all();
    }

    /// Block until `done`, interrupting repeatedly after cancellation or the local deadline.
    ///
    /// Z3 forgets an interrupt that arrives between two checks, or while a check sets up its
    /// resource limit, so a single call is not enough.
    fn interrupt_until_done(
        &self,
        done: &AtomicBool,
        deadline: Option<Instant>,
        interrupt: impl Fn(),
    ) {
        let running = |(): &mut ()| !done.load(Ordering::SeqCst);
        let waiting = |unit: &mut ()| running(unit) && !self.is_cancelled();
        let guard = self.0.lock.lock().unwrap_or_else(PoisonError::into_inner);
        let mut guard = if let Some(end) = deadline {
            self.0
                .changed
                .wait_timeout_while(
                    guard,
                    end.saturating_duration_since(Instant::now()),
                    waiting,
                )
                .unwrap_or_else(PoisonError::into_inner)
                .0
        } else {
            self.0
                .changed
                .wait_while(guard, waiting)
                .unwrap_or_else(PoisonError::into_inner)
        };
        while running(&mut guard) {
            // An interrupt can enter native code. Keep cancel() nonblocking
            // for callers such as the JavaScript event loop.
            drop(guard);
            interrupt();
            let lock = self.0.lock.lock().unwrap_or_else(PoisonError::into_inner);
            guard = self
                .0
                .changed
                .wait_timeout_while(lock, INTERRUPT_INTERVAL, running)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
        drop(guard);
    }
}

/// Restores the previous token when dropped, also on unwind.
struct Restore(Option<CancelToken>);

impl Drop for Restore {
    fn drop(&mut self) {
        CURRENT.set(self.0.take());
    }
}

/// Run `f` so that cancelling `token` stops the solves it starts.
///
/// The results of a cancelled solve are incomplete, so callers must discard them.
pub fn with_cancel_token<R>(token: &CancelToken, f: impl FnOnce() -> R) -> R {
    with_inherited_token(Some(token), f)
}

/// Run `f` under the token that [`current_token`] returned on the spawning thread.
pub(crate) fn with_inherited_token<R>(token: Option<&CancelToken>, f: impl FnOnce() -> R) -> R {
    let _restore = Restore(CURRENT.replace(token.cloned()));
    f()
}

pub(crate) fn current_token() -> Option<CancelToken> {
    CURRENT.with_borrow(Clone::clone)
}

/// Whether the token of the current thread, if any, was cancelled.
#[must_use]
pub fn is_cancelled() -> bool {
    CURRENT.with_borrow(|token| token.as_ref().is_some_and(CancelToken::is_cancelled))
}

/// Signals the watcher thread that the solve ended, also on unwind.
struct Finished<'a> {
    token: &'a CancelToken,
    done: &'a AtomicBool,
}

impl Drop for Finished<'_> {
    fn drop(&mut self) {
        self.token.signal(self.done);
    }
}

/// Run `f` on the current Z3 context and interrupt that context on cancellation.
pub(crate) fn interruptible<R>(f: impl FnOnce() -> R) -> R {
    interruptible_until(None, f)
}

/// A check's deadline must not cancel another check sharing its caller's token.
pub(crate) fn interruptible_until<R>(deadline: Option<Instant>, f: impl FnOnce() -> R) -> R {
    let Some(token) = current_token().or_else(|| deadline.map(|_| CancelToken::default())) else {
        return f();
    };
    let context = Context::thread_local();
    let handle = context.handle();
    let done = AtomicBool::new(false);
    std::thread::scope(|scope| {
        // Without a watcher the current check runs to its limit, but no later one starts.
        let _ = std::thread::Builder::new().spawn_scoped(scope, || {
            token.interrupt_until_done(&done, deadline, || handle.interrupt());
        });
        let _finished = Finished {
            token: &token,
            done: &done,
        };
        f()
    })
}

#[cfg(test)]
mod tests {
    use std::fmt::Write as _;
    use std::sync::atomic::AtomicUsize;
    use std::sync::{OnceLock, mpsc};

    use bayleaf_core::{DafnyOptions, Span};
    use bayleaf_vc::VerificationCondition;
    use z3::{Params, SatResult, Solver};

    use super::*;
    use crate::cache::UnsatCache;
    use crate::inproc::with_dafny_z3_context;
    use crate::pool::run_vc_worker;
    use crate::z3::Z3Status;
    use crate::{RawSmtOptions, SolverVerdict, eval_raw_smt2};

    /// `n + 1` pigeons in `n` holes: unsatisfiable, but far out of reach of a CDCL search.
    fn pigeonhole_smt2(n: usize) -> String {
        let mut out = String::from("(declare-const bayleaf_fail_0 Bool)\n");
        for p in 0..=n {
            for h in 0..n {
                let _ = writeln!(out, "(declare-const p{p}_{h} Bool)");
            }
        }
        for p in 0..=n {
            let holes: Vec<String> = (0..n).map(|h| format!("p{p}_{h}")).collect();
            let _ = writeln!(out, "(assert (or {}))", holes.join(" "));
        }
        for h in 0..n {
            for a in 0..=n {
                for b in 0..a {
                    let _ = writeln!(out, "(assert (not (and p{a}_{h} p{b}_{h})))");
                }
            }
        }
        out.push_str("(assert bayleaf_fail_0)\n(check-sat)\n");
        out
    }

    /// Time limit of each Z3 check, so that a lost interrupt fails a test instead of hanging it.
    const CHECK_LIMIT: Duration = Duration::from_mins(1);

    /// Run `solve` and cancel it shortly after it calls its argument. It must end long before a
    /// check that was not interrupted would reach [`CHECK_LIMIT`].
    fn cancel_during<R: Send>(solve: impl FnOnce(&(dyn Fn() + Sync)) -> R + Send) -> R {
        let token = CancelToken::default();
        let (started, has_started) = mpsc::channel();
        let (result, elapsed) = std::thread::scope(|scope| {
            let solver = scope.spawn(|| {
                with_cancel_token(&token, || {
                    solve(&|| {
                        let _ = started.send(());
                    })
                })
            });
            has_started.recv().expect("solve start");
            // Let the search begin, so that this covers the interrupt and not only the flag.
            std::thread::sleep(Duration::from_millis(200));
            let cancelled_at = Instant::now();
            token.cancel();
            (solver.join().expect("solve thread"), cancelled_at.elapsed())
        });
        assert!(elapsed < CHECK_LIMIT / 2, "cancel took {elapsed:?}");
        result
    }

    #[test]
    fn raw_query_cancellation_interrupts_the_current_z3_context() {
        let smt2 = pigeonhole_smt2(14);
        let opts = RawSmtOptions {
            timeout_ms: Some(u64::try_from(CHECK_LIMIT.as_millis()).expect("limit fits")),
            ..RawSmtOptions::default()
        };
        let result = cancel_during(|started| {
            started();
            eval_raw_smt2(&smt2, &opts).expect("valid SMT")
        });
        assert_eq!(result.verdict, SolverVerdict::Unknown);
        assert_eq!(result.reason_unknown.as_deref(), Some("cancelled"));
        assert_eq!(result.stdout, "unknown\n");
        assert!(result.model.is_none());
    }

    #[test]
    fn raw_query_cancellation_discards_even_an_immediate_answer() {
        let token = CancelToken::default();
        token.cancel();
        for (query, verdict) in [
            ("(assert false)(check-sat)", SolverVerdict::Unsat),
            ("(assert true)(check-sat)(get-model)", SolverVerdict::Sat),
        ] {
            let solve = || eval_raw_smt2(query, &RawSmtOptions::default()).expect("valid SMT");
            let result = with_cancel_token(&token, solve);
            assert_eq!(result.verdict, SolverVerdict::Unknown);
            assert_eq!(result.reason_unknown.as_deref(), Some("cancelled"));
            assert!(result.model.is_none());
            assert_eq!(solve().verdict, verdict);
        }
    }

    #[test]
    fn raw_query_timeout_is_local_to_one_check() {
        let token = CancelToken::default();
        with_cancel_token(&token, || {
            let opts = RawSmtOptions::default();
            let smt2 = format!("(set-option :timeout 50)\n{}", pigeonhole_smt2(14));
            let result = eval_raw_smt2(&smt2, &opts).expect("valid SMT");
            assert_eq!(result.verdict, SolverVerdict::Unknown);
            assert_eq!(result.reason_unknown.as_deref(), Some("timeout"));
            assert!(!is_cancelled());
            let next = eval_raw_smt2("(assert false)(check-sat)", &opts).expect("valid SMT");
            assert_eq!(next.verdict, SolverVerdict::Unsat);
        });
    }

    // The short deadline belongs only to our watcher. Give Z3 a much longer
    // timeout to show that a second internal check gets interrupted as well.
    #[test]
    fn deadline_interrupts_checks_even_without_a_caller_token() {
        let solver = Solver::new();
        let mut params = Params::new();
        params.set_u32(
            "timeout",
            u32::try_from(CHECK_LIMIT.as_millis()).expect("limit fits"),
        );
        solver.set_params(&params).expect("set time limit");
        solver
            .load_smtlib2(pigeonhole_smt2(14).replace("(check-sat)\n", ""))
            .expect("load");
        let start = Instant::now();
        let answers = interruptible_until(Some(start + Duration::from_millis(100)), || {
            [solver.check(), solver.check()]
        });
        assert_eq!(answers, [SatResult::Unknown; 2]);
        assert!(start.elapsed() < CHECK_LIMIT / 2);
        assert!(!is_cancelled());
    }

    /// The attempts after the first one could each use the full time limit.
    #[test]
    fn cancelled_evaluation_has_no_verdict_and_no_cache_entry() {
        let dir = std::env::temp_dir().join(format!("bayleaf-cancel-{}", std::process::id()));
        let opts = DafnyOptions::default();
        let cache = UnsatCache::with_dir(dir.clone(), "test", &opts);
        assert!(cache.is_enabled());
        let limit_ms = CHECK_LIMIT.as_millis();
        for flag_count in [1, 4] {
            let vc = VerificationCondition {
                name: "pigeonhole".to_owned(),
                verbose_name: "pigeonhole".to_owned(),
                member_name: "pigeonhole".to_owned(),
                kind: "assertion",
                span: Span::dummy(),
                time_limit: None,
                isolated: false,
                smt2: format!("(set-option :timeout {limit_ms})\n{}", pigeonhole_smt2(14)),
                uses_shared: false,
                smt2_delta: String::new(),
                assertions: Vec::new(),
                flag_names: vec!["bayleaf_fail_0".to_owned(); flag_count],
                parts: bayleaf_vc::VcParts::default(),
                track_ids: Vec::new(),
                visible_fn_dep_ids: Vec::new(),
                hidden_functions: Vec::new(),
            };
            let slots = [OnceLock::new()];
            cancel_during(|started| {
                started();
                let next = AtomicUsize::new(0);
                run_vc_worker((&[vc], &[]), &[0], &next, &slots, &cache, None, &opts);
            });
            let status = slots[0].get().map(|result| result.status);
            assert!(
                !matches!(status, Some(Z3Status::Unsat | Z3Status::Sat)),
                "flags={flag_count} status={status:?}"
            );
            assert!(!dir.exists(), "a cancelled solve wrote to the cache");
        }
    }

    /// Calls Z3 directly, so that only the repeated interrupt can stop the second and third check.
    #[test]
    fn cancel_interrupts_each_later_check_in_the_context() {
        let smt2 = pigeonhole_smt2(14).replace("(check-sat)\n", "");
        let limit_ms = u32::try_from(CHECK_LIMIT.as_millis()).expect("limit fits");
        let results = cancel_during(|started| {
            with_dafny_z3_context(|| {
                let solvers: Vec<Solver> = (0..3)
                    .map(|_| {
                        let solver = Solver::new();
                        let mut params = Params::new();
                        params.set_u32("timeout", limit_ms);
                        solver.set_params(&params).expect("set time limit");
                        solver.load_smtlib2(smt2.as_bytes()).expect("load");
                        solver
                    })
                    .collect();
                started();
                solvers
                    .iter()
                    .map(|solver| solver.check() == SatResult::Unknown)
                    .collect::<Vec<_>>()
            })
        });
        assert_eq!(results, [true; 3]);
    }

    #[test]
    fn token_is_scoped_to_the_closure() {
        let token = CancelToken::default();
        token.cancel();
        assert!(!is_cancelled());
        with_cancel_token(&token, || {
            assert!(is_cancelled());
            with_inherited_token(None, || assert!(!is_cancelled()));
            assert!(is_cancelled());
        });
        assert!(!is_cancelled());
    }
}
