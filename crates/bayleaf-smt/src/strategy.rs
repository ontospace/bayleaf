//! The order of solver attempts for one verification condition.
//!
//! Every internal cap is a Z3 resource limit, so the result does not depend on the speed or the
//! load of the machine. The only clock is the time limit of the user. The rules are:
//!
//! - Only `unsat` proves something. A capped attempt can prove, but it can never refute.
//! - An incomplete answer for one assertion is an error only after the whole VC, in one shot and
//!   without a short cap, also has no proof. The search is path dependent: Z3 can prove a whole
//!   VC and be incomplete on each assertion of it.
//! - When a limit of the user stops the work, the result names that limit.
//! - A cancelled solve starts no more attempts and has no result, not even a proof.

use std::ops::Range;

use crate::cancel::is_cancelled;
use crate::z3::Z3Status;

/// Resource cap for the first attempt, which is the query that Boogie sends. It must be large
/// enough for slow proofs: the split rarely finds a proof that this query cannot find.
pub const WHOLE_RLIMIT: u64 = 30_000_000;
/// Resource cap for the attempt on the whole VC in incremental mode.
const INCREMENTAL_RLIMIT: u64 = 10_000_000;
/// The default limit for callers that request model flags directly.
pub const ERROR_LIMIT: usize = 5;
/// Highest resource cap for one query over several assertions during the split.
const RANGE_RLIMIT: u64 = 500_000;
/// Lowest value of that cap. When the search for the whole VC ended, a query over a part of it
/// gets four times what the whole VC used. A cut query costs only time, because the split then
/// goes on with smaller ranges.
const MIN_RANGE_RLIMIT: u64 = 50_000;
/// Resource cap for one query over a single assertion, and for the second arithmetic solver.
const SINGLE_RLIMIT: u64 = 1_000_000;
/// Minimum cap for a single-assertion check when the whole VC ended early.
const MIN_SINGLE_RLIMIT: u64 = 150_000;
/// Minimum cap for a single-assertion retry when the whole VC ended early.
const MIN_RETRY_RLIMIT: u64 = 250_000;
/// Resource cap for the fresh solver when the loaded one was incomplete on the same assertion.
/// It finds a different proof quickly or not at all.
const RECHECK_RLIMIT: u64 = 250_000;
/// Resource cap for one more attempt on an assertion that no attempt could finish, when the
/// whole VC is also hard.
const DEEP_RLIMIT: u64 = 30_000_000;
/// The same cap when the search for the whole VC ended without a proof.
const RETRY_RLIMIT: u64 = 4_000_000;
/// Total resources for one VC when the user gives no limit. This stops a search that diverges.
pub const CEILING_RLIMIT: u64 = 200_000_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Query {
    /// All assertions, on a fresh solver that can use the tactics for a single check.
    Whole,
    /// The last query again, on the same solver, after `Backend::exclude`.
    Again,
    /// All parts of all assertions, on a fresh solver in incremental mode.
    AllParts,
    /// All assertions, on a fresh solver in incremental mode.
    WholeIncremental,
    /// All assertions, after a fresh solver in incremental mode processed the rest of the VC. As in
    /// Boogie, a resource limit then covers the search and not the work on the axioms.
    WholeAfterLoad,
    /// Assertions or parts `lo..hi`, on a loaded incremental solver.
    Range(usize, usize),
    /// One assertion or part, on a fresh solver that can use the tactics for a single check.
    Single(usize),
    /// All assertions (`None`) or one, with the other arithmetic solver. Only `Unsat` counts.
    OtherArith(Option<usize>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answer {
    Unsat,
    Sat,
    /// The search ended without a proof (for example `incomplete quantifiers`).
    Incomplete,
    /// A limit stopped the search. This says nothing about the goal.
    Cut,
    /// The solver could not run the query.
    Failed(String),
}

impl Answer {
    /// Classify the `reason-unknown` text of an `unknown` answer.
    pub fn from_unknown_reason(reason: &str) -> Self {
        if reason.contains("incomplete") {
            Self::Incomplete
        } else {
            Self::Cut
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QueryLimits {
    pub rlimit: u32,
    pub timeout_ms: Option<u32>,
}

/// A solver that holds one VC.
pub trait Backend {
    /// Run `query` and return its answer and the resources that it used.
    fn check(&mut self, query: Query, limits: QueryLimits) -> (Answer, u64);
    /// The assertions or parts in `asked` that fail in the model of the last query over all of them.
    fn model_flags(&mut self, asked: Range<usize>) -> Vec<usize>;
    /// The driver applies the user limit after choosing and sorting the diagnostics.
    fn model_limit(&self) -> usize {
        ERROR_LIMIT
    }
    /// Candidate failing assertions captured from a partial/incomplete model, if available.
    fn candidate_model_flags(&mut self, _asked: Range<usize>) -> Vec<usize> {
        Vec::new()
    }
    /// Check a specific subset of assertion/part indices on a loaded solver.
    /// Defaults to `Cut` when the backend does not support arbitrary subsets.
    fn check_subset(&mut self, _indices: &[usize], _limits: QueryLimits) -> (Answer, u64) {
        (Answer::Cut, 0)
    }
    /// Assume in the solver of the last query that the assertions or parts in `failed` hold.
    fn exclude(&mut self, failed: &[usize]);
    /// The numbers of the parts of assertion `idx`, after those of the assertions. Dafny makes one
    /// check for each part. All checks together are the assertion, so they are asked for only when
    /// the assertion has no proof.
    fn parts(&self, _idx: usize) -> Range<usize> {
        0..0
    }
    /// `true` if `Query::OtherArith` can give a different answer for this VC.
    fn has_other_arith(&self) -> bool;
    /// Milliseconds since the work on this VC started.
    fn elapsed_ms(&self) -> u64;
    /// Whether the caller no longer wants the result.
    fn cancelled(&self) -> bool {
        is_cancelled()
    }
}

/// Limits that the user set; zero means no limit.
#[derive(Debug, Clone, Copy, Default)]
pub struct UserLimits {
    pub timeout_ms: u64,
    pub rlimit: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outcome {
    pub status: Z3Status,
    /// The assertions to report, in order.
    pub failing: Vec<usize>,
    /// Do not store the result: the user's time was used up, so that a second solve can end
    /// differently, or Z3 was incomplete on a VC with one assertion.
    pub uncertain: bool,
    /// The last query of the back end was a whole VC with a model.
    pub whole_model: bool,
    pub detail: Option<String>,
}

impl Outcome {
    const fn new(status: Z3Status) -> Self {
        Self {
            status,
            failing: Vec::new(),
            uncertain: false,
            whole_model: false,
            detail: None,
        }
    }

    fn whole_refuted(failing: Vec<usize>) -> Self {
        Self {
            failing,
            whole_model: true,
            ..Self::new(Z3Status::Sat)
        }
    }

    /// The attempts that did not run say nothing, so nothing else may be reported.
    fn cancelled() -> Self {
        Self::failed("the solve was cancelled".to_owned())
    }

    fn failed(detail: String) -> Self {
        Self {
            detail: Some(detail),
            ..Self::new(Z3Status::Unknown)
        }
    }
}

/// What the split found for the assertions that it could not prove.
#[derive(Default)]
struct Split {
    /// The solver gave a model.
    refuted: Vec<usize>,
    /// The search ended without a proof.
    incomplete: Vec<usize>,
    /// Only cut attempts.
    open: Vec<usize>,
}

impl Split {
    fn add(&mut self, idx: usize, answer: &Answer) {
        match answer {
            Answer::Unsat => {}
            Answer::Sat => self.refuted.push(idx),
            Answer::Incomplete => self.incomplete.push(idx),
            Answer::Cut | Answer::Failed(_) => self.open.push(idx),
        }
    }

    fn all_proved(&self) -> bool {
        self.refuted.is_empty() && self.incomplete.is_empty() && self.open.is_empty()
    }

    /// Report the assertions without a proof; open ones only when nothing else is known.
    fn into_errors(self) -> Outcome {
        let mut failing = self.refuted;
        failing.extend(self.incomplete);
        let detail = (!failing.is_empty() && !self.open.is_empty())
            .then(|| "some assertions remained inconclusive during split".to_owned());
        if failing.is_empty() {
            failing = self.open;
        }
        failing.sort_unstable();
        Outcome {
            failing,
            detail,
            ..Outcome::new(Z3Status::Sat)
        }
    }
}

/// Decide one VC with `flag_count` assertions. `unproved` lists, in order, the assertions that
/// have no proof yet.
pub fn solve<B: Backend>(backend: &mut B, flag_count: usize, user: UserLimits) -> Outcome {
    let mut outcome = solve_to_end(backend, flag_count, user);
    if backend.cancelled() {
        return Outcome::cancelled();
    }
    outcome.uncertain |= user.timeout_ms > 0 && backend.elapsed_ms() >= user.timeout_ms;
    outcome
}

fn solve_to_end<B: Backend>(backend: &mut B, flag_count: usize, user: UserLimits) -> Outcome {
    let mut run = Run {
        backend,
        user,
        left: if user.rlimit > 0 {
            user.rlimit
        } else {
            CEILING_RLIMIT
        },
        deep_rlimit: None,
        range_rlimit: RANGE_RLIMIT,
        single_rlimit: SINGLE_RLIMIT,
        retry_rlimit: RETRY_RLIMIT,
    };

    let before = run.left;
    // Only the form that Boogie sends gives the limit of the user the meaning that it has there.
    let (first, second) = if user.rlimit > 0 {
        (Query::WholeAfterLoad, Query::Whole)
    } else if flag_count > 1 {
        (Query::Whole, Query::WholeAfterLoad)
    } else {
        (Query::Whole, Query::WholeIncremental)
    };
    let one_shot = run.check(first, WHOLE_RLIMIT);
    if one_shot == Answer::Incomplete {
        run.scale_for_early_incomplete(before - run.left);
    }
    if let Some(early) = immediate_outcome(&one_shot, &mut run, flag_count) {
        return early;
    }
    let incremental = run.check(second, INCREMENTAL_RLIMIT);
    if let Some(early) = immediate_outcome_no_fail(&incremental, &mut run, flag_count) {
        return early;
    }
    // A limit of the user stopped the second mode, which could still find the proof.
    if incremental == Answer::Cut
        && let Some(stopped) = run.stopped_by_user()
    {
        return stopped;
    }

    let mut split = Split::default();
    let is_one_check = flag_count == 0 || flag_count == 1 && run.backend.parts(0).is_empty();
    let suspects = (!is_one_check
        && second == Query::WholeAfterLoad
        && incremental == Answer::Incomplete
        && flag_count > 4)
        .then(|| run.backend.candidate_model_flags(0..flag_count))
        .filter(|s| !s.is_empty() && s.len() < flag_count);
    let narrowed = suspects.filter(|s| {
        let rest: Vec<usize> = (0..flag_count).filter(|i| !s.contains(i)).collect();
        run.check_subset(&rest, run.range_rlimit) == Answer::Unsat
    });
    // Check `OtherArith(None)` only when candidate-model narrowing did not already isolate
    // the failing subset; narrowed suspects still try `OtherArith(Some(idx))` inside `check_single`.
    if narrowed.is_none() && run.proved_by_other_arith(None) {
        return Outcome::new(Z3Status::Unsat);
    }

    if !is_one_check {
        run.deep_rlimit = Some(if one_shot == Answer::Cut {
            DEEP_RLIMIT
        } else {
            run.retry_rlimit
        });
        if let Some(suspects) = narrowed {
            for idx in suspects {
                run.split_range(idx, idx + 1, &mut split);
            }
        } else {
            split = run.split(flag_count);
        }
        if split.all_proved() {
            return Outcome::new(Z3Status::Unsat);
        }
        // A model for one assertion is also a model for the whole VC.
        if !split.refuted.is_empty() {
            return split.into_errors();
        }
    }

    decide_after_split(&mut run, first, one_shot, &incremental, flag_count, split)
}

fn immediate_outcome<B: Backend>(
    answer: &Answer,
    run: &mut Run<'_, B>,
    flag_count: usize,
) -> Option<Outcome> {
    match answer {
        Answer::Unsat => Some(Outcome::new(Z3Status::Unsat)),
        Answer::Sat => Some(run.all_errors(flag_count)),
        Answer::Failed(detail) => Some(Outcome::failed(detail.clone())),
        Answer::Incomplete | Answer::Cut => None,
    }
}

fn immediate_outcome_no_fail<B: Backend>(
    answer: &Answer,
    run: &mut Run<'_, B>,
    flag_count: usize,
) -> Option<Outcome> {
    match answer {
        Answer::Unsat => Some(Outcome::new(Z3Status::Unsat)),
        Answer::Sat => Some(run.all_errors(flag_count)),
        Answer::Incomplete | Answer::Cut | Answer::Failed(_) => None,
    }
}

fn decide_after_split<B: Backend>(
    run: &mut Run<'_, B>,
    first: Query,
    one_shot: Answer,
    incremental: &Answer,
    flag_count: usize,
    mut split: Split,
) -> Outcome {
    // The deciding attempt: the whole VC with everything that is left.
    let decided = if one_shot == Answer::Cut {
        run.check(first, u64::MAX)
    } else {
        one_shot
    };
    match decided {
        Answer::Unsat => return Outcome::new(Z3Status::Unsat),
        Answer::Sat => return run.all_errors(flag_count),
        Answer::Failed(detail) => return Outcome::failed(detail),
        // The split did not end, so the assertion that fails is not known. The candidate model
        // of an incomplete search is no help: it also violates assertions that hold.
        Answer::Incomplete => {
            if split.incomplete.is_empty()
                && let Some(stopped) = run.stopped_by_user()
            {
                return stopped;
            }
        }
        Answer::Cut => {
            if let Some(stopped) = run.stopped_by_user() {
                return stopped;
            }
            // Nothing in this VC gave an answer before the ceiling.
            if split.incomplete.is_empty() && *incremental != Answer::Incomplete {
                return Outcome {
                    detail: Some("the search did not end".to_owned()),
                    ..Outcome::new(Z3Status::TimedOut)
                };
            }
        }
    }
    let is_one_check = flag_count == 0 || flag_count == 1 && run.backend.parts(0).is_empty();
    if is_one_check {
        split.incomplete = (0..flag_count).collect();
    }
    Outcome {
        uncertain: is_one_check,
        ..split.into_errors()
    }
}

struct Run<'b, B> {
    backend: &'b mut B,
    user: UserLimits,
    /// Resources left for this VC.
    left: u64,
    /// Cap for one more attempt on the next open assertion. One failure is enough to stop this.
    deep_rlimit: Option<u64>,
    range_rlimit: u64,
    single_rlimit: u64,
    retry_rlimit: u64,
}

impl<B: Backend> Run<'_, B> {
    fn scale_for_early_incomplete(&mut self, used: u64) {
        self.range_rlimit = used.saturating_mul(4).clamp(MIN_RANGE_RLIMIT, RANGE_RLIMIT);
        self.single_rlimit = used
            .saturating_mul(8)
            .clamp(MIN_SINGLE_RLIMIT, SINGLE_RLIMIT);
        self.retry_rlimit = used
            .saturating_mul(12)
            .clamp(MIN_RETRY_RLIMIT, RETRY_RLIMIT);
    }
    fn time_left_ms(&self) -> Option<u64> {
        (self.user.timeout_ms > 0).then(|| {
            self.user
                .timeout_ms
                .saturating_sub(self.backend.elapsed_ms())
        })
    }

    fn exhausted(&self) -> bool {
        self.backend.cancelled() || self.left == 0 || self.time_left_ms() == Some(0)
    }

    fn check(&mut self, query: Query, cap: u64) -> Answer {
        if self.exhausted() {
            return Answer::Cut;
        }
        // With a limit of the user, each attempt may use all of it, as in Boogie.
        let cap = if self.user.rlimit > 0 {
            self.left
        } else {
            cap.min(self.left)
        };
        let rlimit = u32::try_from(cap).unwrap_or(u32::MAX);
        let timeout_ms = self
            .time_left_ms()
            .map(|ms| u32::try_from(ms).unwrap_or(u32::MAX));
        let (answer, used) = self
            .backend
            .check(query, QueryLimits { rlimit, timeout_ms });
        let used = if answer == Answer::Cut && !self.exhausted() {
            used.max(u64::from(rlimit))
        } else {
            used
        };
        self.left = self.left.saturating_sub(used);
        answer
    }

    fn check_subset(&mut self, indices: &[usize], cap: u64) -> Answer {
        if self.exhausted() || indices.is_empty() {
            return Answer::Cut;
        }
        let cap = if self.user.rlimit > 0 {
            self.left
        } else {
            cap.min(self.left)
        };
        let rlimit = u32::try_from(cap).unwrap_or(u32::MAX);
        let timeout_ms = self
            .time_left_ms()
            .map(|ms| u32::try_from(ms).unwrap_or(u32::MAX));
        let (answer, used) = self
            .backend
            .check_subset(indices, QueryLimits { rlimit, timeout_ms });
        let used = if answer == Answer::Cut && !self.exhausted() {
            used.max(u64::from(rlimit))
        } else {
            used
        };
        self.left = self.left.saturating_sub(used);
        answer
    }

    /// The result when a limit of the user is used up.
    fn stopped_by_user(&self) -> Option<Outcome> {
        if self.time_left_ms() == Some(0) {
            // The detail tells callers that this result is final: a new attempt would need more
            // time than the user permits.
            Some(Outcome {
                detail: Some("the time limit is used up".to_owned()),
                ..Outcome::new(Z3Status::TimedOut)
            })
        } else if self.user.rlimit > 0 && self.left == 0 {
            Some(Outcome::new(Z3Status::OutOfResource))
        } else {
            None
        }
    }

    fn proved_by_other_arith(&mut self, flag: Option<usize>) -> bool {
        self.backend.has_other_arith()
            && self.check(Query::OtherArith(flag), SINGLE_RLIMIT) == Answer::Unsat
    }

    /// All assertions that fail after a model for the whole VC. One model is one execution, so it
    /// shows only the errors of one path. As Boogie, assume then that the failed assertion holds and
    /// ask the same solver again, until there is no other model.
    fn all_errors(&mut self, flag_count: usize) -> Outcome {
        let mut asked = 0..flag_count;
        // The assertions that a model refutes, and the assertions and parts to report.
        let mut refuted: Vec<usize> = Vec::new();
        let mut failing: Vec<usize> = Vec::new();
        let last = loop {
            let mut found = self.backend.model_flags(asked.clone());
            found.retain(|idx| !failing.contains(idx));
            if found.is_empty() {
                break Answer::Incomplete;
            }
            let is_whole = asked.start == 0;
            if is_whole {
                refuted.extend(&found);
            }
            let answer = if is_whole && found.iter().any(|&idx| self.has_parts(idx)) {
                asked = self.all_parts(flag_count);
                let answer = self.check(Query::AllParts, WHOLE_RLIMIT);
                failing.clear();
                answer
            } else {
                failing.extend(&found);
                if failing.len() == asked.len() {
                    return Outcome {
                        whole_model: is_whole && failing.len() == found.len(),
                        ..Outcome::whole_refuted(self.as_assertions(failing, flag_count))
                    };
                }
                if failing.len() >= self.backend.model_limit() {
                    break Answer::Unsat;
                }
                self.backend.exclude(&found);
                self.check(Query::Again, WHOLE_RLIMIT)
            };
            if answer != Answer::Sat {
                break answer;
            }
        };
        let failing = self.as_assertions(failing, flag_count);
        match last {
            Answer::Unsat if failing.is_empty() => Outcome::new(Z3Status::Unsat),
            Answer::Unsat => Outcome {
                whole_model: false,
                ..Outcome::whole_refuted(failing)
            },
            _ => self.other_errors(flag_count, &refuted, failing),
        }
    }

    fn has_parts(&self, idx: usize) -> bool {
        self.backend.parts(idx).len() > 1
    }

    /// The numbers of all parts.
    fn all_parts(&self, flag_count: usize) -> Range<usize> {
        let end = (0..flag_count).map(|idx| self.backend.parts(idx).end).max();
        flag_count..end.unwrap_or(flag_count)
    }

    /// `failing` in order, with the number of the assertion for an assertion with one part.
    fn as_assertions(&self, mut failing: Vec<usize>, flag_count: usize) -> Vec<usize> {
        for idx in 0..flag_count {
            let parts = self.backend.parts(idx);
            if parts.len() == 1 {
                for part in failing.iter_mut().filter(|part| **part == parts.start) {
                    *part = idx;
                }
            }
        }
        failing.sort_unstable();
        failing.dedup();
        failing
    }

    /// The search for more errors when the solver gave no answer for all other assertions together.
    /// There is a model for each assertion in `refuted`, and `failing` is known to fail.
    fn other_errors(
        &mut self,
        flag_count: usize,
        refuted: &[usize],
        mut failing: Vec<usize>,
    ) -> Outcome {
        let is_known = |run: &Self, idx: usize| {
            let parts = run.backend.parts(idx);
            refuted.contains(&idx) || failing.iter().any(|f| *f == idx || parts.contains(f))
        };
        let known: Vec<usize> = (0..flag_count).filter(|&idx| is_known(self, idx)).collect();
        let mut split = Split::default();
        let mut start = 0;
        for end in known.into_iter().chain([flag_count]) {
            for (lo, hi) in split_chunks(end.saturating_sub(start)) {
                self.split_range(start + lo, start + hi, &mut split);
            }
            start = end + 1;
            if end < flag_count && self.has_parts(end) {
                for part in self.backend.parts(end) {
                    if !failing.contains(&part) {
                        self.split_parts(part..part + 1, &mut split);
                    }
                }
            } else if end < flag_count && !failing.contains(&end) {
                failing.push(end);
            }
        }
        if failing.is_empty() && split.all_proved() {
            return Outcome::new(Z3Status::Unsat);
        }
        split.refuted.append(&mut failing);
        split.into_errors()
    }

    fn split(&mut self, flag_count: usize) -> Split {
        let mut split = Split::default();
        if flag_count == 1 {
            self.split_parts(self.backend.parts(0), &mut split);
            return split;
        }
        if (2..=4).contains(&flag_count) {
            // The terms of one assertion can help to prove another one. Dafny gets that help only
            // from the whole VC, so after a failed query each assertion must hold alone.
            if self.check(Query::Range(0, flag_count), self.range_rlimit) == Answer::Unsat {
                return split;
            }
            for idx in 0..flag_count {
                self.split_range(idx, idx + 1, &mut split);
            }
            return split;
        }
        for (lo, hi) in split_chunks(flag_count) {
            self.split_range(lo, hi, &mut split);
        }
        split
    }

    fn split_range(&mut self, lo: usize, hi: usize, split: &mut Split) {
        if self.exhausted() {
            split.open.extend(lo..hi);
            return;
        }
        if hi - lo > 1 {
            if self.check(Query::Range(lo, hi), self.range_rlimit) != Answer::Unsat {
                let mid = lo + (hi - lo) / 2;
                self.split_range(lo, mid, split);
                self.split_range(mid, hi, split);
            }
            return;
        }
        let answer = self.check_single(lo);
        if answer == Answer::Unsat || !self.has_parts(lo) {
            split.add(lo, &answer);
        } else {
            self.split_parts(self.backend.parts(lo), split);
        }
    }

    fn split_parts(&mut self, parts: Range<usize>, split: &mut Split) {
        for part in parts {
            let answer = if self.exhausted() {
                Answer::Cut
            } else {
                self.check_single(part)
            };
            split.add(part, &answer);
        }
    }

    fn check_single(&mut self, idx: usize) -> Answer {
        let mut incomplete = false;
        for query in [Query::Range(idx, idx + 1), Query::Single(idx)] {
            let cap = if incomplete {
                RECHECK_RLIMIT
            } else {
                self.single_rlimit
            };
            match self.check(query, cap) {
                decided @ (Answer::Unsat | Answer::Sat) => return decided,
                answer => incomplete |= answer == Answer::Incomplete,
            }
        }
        if self.proved_by_other_arith(Some(idx)) {
            return Answer::Unsat;
        }
        // With a resource limit of the user, there are no smaller caps to raise.
        if !incomplete
            && self.user.rlimit == 0
            && let Some(cap) = self.deep_rlimit
        {
            for query in [Query::Range(idx, idx + 1), Query::Single(idx)] {
                match self.check(query, cap) {
                    decided @ (Answer::Unsat | Answer::Sat) => return decided,
                    answer => incomplete |= answer == Answer::Incomplete,
                }
            }
            if !incomplete {
                self.deep_rlimit = None;
            }
        }
        if incomplete {
            Answer::Incomplete
        } else {
            Answer::Cut
        }
    }
}

/// The ranges of assertions that the split checks together first.
fn split_chunks(flag_count: usize) -> impl Iterator<Item = (usize, usize)> {
    let chunk_size = if flag_count > 64 {
        16
    } else if flag_count > 16 {
        8
    } else {
        4
    };
    (0..flag_count)
        .step_by(chunk_size)
        .map(move |start| (start, (start + chunk_size).min(flag_count)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// How one query ends: the answer, and the resources that Z3 needs to reach it.
    type Script = fn(Query) -> (Answer, u64);

    /// A solver without a clock: `ms_per_million` gives the time that the work would take.
    struct Fake {
        script: Script,
        ms_per_million: u64,
        elapsed_ms: u64,
        real: bool,
        /// The caller cancels while this query runs (counted from zero).
        cancel_at: Option<usize>,
        /// The parts of assertion 1.
        parts: Range<usize>,
        /// The assertions and parts that a model refutes, one for each model.
        failing: Vec<usize>,
        excluded: Vec<usize>,
        log: Vec<(Query, QueryLimits)>,
    }

    impl Fake {
        fn new(script: Script, ms_per_million: u64) -> Self {
            Self {
                script,
                ms_per_million,
                elapsed_ms: 0,
                real: false,
                cancel_at: None,
                parts: 0..0,
                failing: vec![1],
                excluded: Vec::new(),
                log: Vec::new(),
            }
        }
    }

    impl Backend for Fake {
        fn check(&mut self, query: Query, limits: QueryLimits) -> (Answer, u64) {
            self.log.push((query, limits));
            if self.cancelled() {
                return (Answer::Cut, 0);
            }
            let (mut answer, mut used) = (self.script)(query);
            if query == Query::AllParts {
                // From now on, the solver is asked for the parts of this assertion.
                self.excluded.push(1);
            }
            let is_open = |idx: &usize| !self.excluded.contains(idx);
            if query == Query::Again && answer == Answer::Sat && !self.failing.iter().any(is_open) {
                answer = Answer::Unsat;
            }
            if used > u64::from(limits.rlimit) {
                (answer, used) = (Answer::Cut, u64::from(limits.rlimit));
            }
            let mut ms = used * self.ms_per_million / 1_000_000;
            if let Some(cap) = limits.timeout_ms
                && ms >= u64::from(cap)
            {
                ms = u64::from(cap);
                answer = Answer::Cut;
            }
            self.elapsed_ms += ms;
            (answer, used)
        }

        fn model_flags(&mut self, asked: Range<usize>) -> Vec<usize> {
            let failing = |idx: &usize| !self.excluded.contains(idx) && self.failing.contains(idx);
            asked.filter(failing).take(1).collect()
        }

        fn exclude(&mut self, failed: &[usize]) {
            self.excluded.extend(failed);
        }

        fn parts(&self, idx: usize) -> Range<usize> {
            if idx == 1 { self.parts.clone() } else { 0..0 }
        }

        fn has_other_arith(&self) -> bool {
            self.real
        }

        fn elapsed_ms(&self) -> u64 {
            self.elapsed_ms
        }

        fn cancelled(&self) -> bool {
            self.cancel_at.is_some_and(|at| self.log.len() > at)
        }
    }

    const FAST: u64 = 100;
    const SLOW: u64 = 1_000_000;
    const DIVERGES: u64 = u64::MAX;
    const NO_LIMIT: UserLimits = UserLimits {
        timeout_ms: 0,
        rlimit: 0,
    };

    fn solve_all(fake: &mut Fake, flags: usize, user: UserLimits) -> Outcome {
        solve(fake, flags, user)
    }

    fn run(script: Script, flags: usize, user: UserLimits, speed: u64) -> (Outcome, Fake) {
        let mut fake = Fake::new(script, speed);
        let outcome = solve_all(&mut fake, flags, user);
        (outcome, fake)
    }

    #[test]
    fn speed_of_the_machine_does_not_change_the_attempts() {
        let script: Script = |query| match query {
            Query::Whole => (Answer::Unsat, 60_000_000),
            Query::WholeIncremental => (Answer::Incomplete, 700_000),
            Query::Range(lo, hi) if (lo..hi).contains(&2) => (Answer::Incomplete, 600_000),
            Query::Single(2) => (Answer::Incomplete, 200_000),
            _ => (Answer::Unsat, 1_000),
        };
        let (fast, fast_run) = run(script, 6, NO_LIMIT, FAST);
        let (slow, slow_run) = run(script, 6, NO_LIMIT, SLOW);
        // The incomplete assertion is not an error, because the whole VC has a proof.
        assert_eq!(fast.status, Z3Status::Unsat);
        assert_eq!(fast, slow);
        assert_eq!(fast_run.log, slow_run.log);
        assert!(fast_run.log.iter().all(|(_, l)| l.timeout_ms.is_none()));
    }

    #[test]
    fn proof_beyond_the_first_cap_is_found_for_one_assertion() {
        let script: Script = |query| match query {
            Query::Whole => (Answer::Unsat, 100_000_000),
            _ => (Answer::Incomplete, 1_000),
        };
        assert_eq!(run(script, 1, NO_LIMIT, SLOW).0.status, Z3Status::Unsat);
    }

    fn run_with_errors(
        script: Script,
        flags: usize,
        parts: Range<usize>,
        failing: &[usize],
    ) -> (Outcome, Fake) {
        let mut fake = Fake::new(script, SLOW);
        fake.parts = parts;
        fake.failing = failing.to_vec();
        let outcome = solve_all(&mut fake, flags, NO_LIMIT);
        (outcome, fake)
    }

    fn queries(fake: &Fake) -> Vec<Query> {
        fake.log.iter().map(|(query, _)| *query).collect()
    }

    #[test]
    fn model_of_one_path_does_not_hide_the_other_errors() {
        let (outcome, fake) = run_with_errors(|_| (Answer::Sat, 500), 3, 0..0, &[1, 2]);
        assert_eq!(outcome.status, Z3Status::Sat);
        assert_eq!(outcome.failing, vec![1, 2]);
        assert_eq!(queries(&fake), [Query::Whole, Query::Again, Query::Again]);
    }

    #[test]
    fn search_for_errors_stops_at_the_limit() {
        let (outcome, fake) = run_with_errors(|_| (Answer::Sat, 500), 9, 0..0, &[1, 2, 3, 5, 6, 8]);
        assert_eq!(outcome.failing, vec![1, 2, 3, 5, 6]);
        assert_eq!(fake.log.len(), ERROR_LIMIT);
    }

    #[test]
    fn other_errors_are_searched_one_by_one_without_an_answer_for_all() {
        let script: Script = |query| match query {
            Query::Again => (Answer::Incomplete, 500),
            Query::Range(0, 1) => (Answer::Unsat, 500),
            _ => (Answer::Sat, 500),
        };
        let (outcome, _) = run_with_errors(script, 3, 0..0, &[1, 2]);
        assert_eq!(outcome.failing, vec![1, 2]);
    }

    fn run_with_parts(script: Script, flags: usize, parts: Range<usize>) -> (Outcome, Fake) {
        run_with_errors(script, flags, parts, &[1])
    }

    #[test]
    fn the_parts_of_a_proved_assertion_are_not_asked_for() {
        let (outcome, fake) = run_with_parts(|_| (Answer::Unsat, 500), 2, 2..4);
        assert_eq!(outcome.status, Z3Status::Unsat);
        assert_eq!(fake.log.len(), 1);
    }

    #[test]
    fn a_failed_assertion_is_reported_by_its_parts() {
        let script: Script = |_| (Answer::Sat, 500);
        let (outcome, fake) = run_with_errors(script, 2, 2..5, &[1, 2, 4]);
        assert_eq!(outcome.status, Z3Status::Sat);
        assert_eq!(outcome.failing, vec![2, 4]);
        let asked = [Query::Whole, Query::AllParts, Query::Again, Query::Again];
        assert_eq!(queries(&fake), asked);
    }

    #[test]
    fn proofs_of_all_parts_prove_the_assertion() {
        let script: Script = |query| match query {
            Query::Range(1, 2) | Query::Single(1) => (Answer::Incomplete, 500),
            Query::Range(..) => (Answer::Unsat, 500),
            _ => (Answer::Incomplete, 500),
        };
        let (outcome, _) = run_with_parts(script, 5, 5..7);
        assert_eq!(outcome.status, Z3Status::Unsat);
    }

    #[test]
    fn a_part_without_an_answer_is_not_proved() {
        let script: Script = |query| match query {
            Query::Range(0, 1) | Query::Range(2, 3) => (Answer::Unsat, 500),
            Query::Range(3, 4) | Query::Single(3) | Query::AllParts => (Answer::Cut, 500),
            _ => (Answer::Sat, 500),
        };
        let (outcome, _) = run_with_parts(script, 2, 2..4);
        assert_eq!(outcome.status, Z3Status::Sat);
        assert_eq!(outcome.failing, vec![3]);
    }

    #[test]
    fn false_goal_without_a_model_names_the_assertion() {
        let script: Script = |query| match query {
            Query::Range(lo, hi) if !(lo..hi).contains(&4) => (Answer::Unsat, 1_000),
            _ => (Answer::Incomplete, 1_000),
        };
        let (outcome, _) = run(script, 6, NO_LIMIT, SLOW);
        assert_eq!(outcome.status, Z3Status::Sat);
        assert_eq!(outcome.failing, vec![4]);
        assert!(!outcome.uncertain);
        let (single, _) = run(|_| (Answer::Incomplete, 1_000), 1, NO_LIMIT, SLOW);
        assert_eq!((single.status, single.failing), (Z3Status::Sat, vec![0]));
    }

    #[test]
    fn time_limit_that_cuts_the_whole_vc_is_a_timeout() {
        let script: Script = |query| match query {
            Query::Whole => (Answer::Unsat, 60_000_000),
            _ => (Answer::Incomplete, 1_000),
        };
        let user = UserLimits {
            timeout_ms: 30_000,
            rlimit: 0,
        };
        let (cut, fake) = run(script, 6, user, 1_000);
        assert_eq!(cut.status, Z3Status::TimedOut);
        assert_eq!(cut.failing, [] as [usize; 0]);
        assert!(cut.detail.is_some());
        assert!(fake.elapsed_ms <= user.timeout_ms);
        // The same goal has a proof when the machine is fast enough.
        assert_eq!(run(script, 6, user, FAST).0.status, Z3Status::Unsat);
    }

    #[test]
    fn time_limit_that_cuts_the_second_mode_is_a_timeout() {
        let script: Script = |query| match query {
            Query::WholeIncremental | Query::WholeAfterLoad => (Answer::Unsat, 9_000_000),
            _ => (Answer::Incomplete, 1_000),
        };
        let user = UserLimits {
            timeout_ms: 5_000,
            rlimit: 0,
        };
        assert_eq!(run(script, 6, user, 1_000).0.status, Z3Status::TimedOut);
        assert_eq!(run(script, 6, user, FAST).0.status, Z3Status::Unsat);
    }

    #[test]
    fn time_limit_that_cuts_the_split_reports_only_known_errors() {
        let user = UserLimits {
            timeout_ms: 20_000,
            rlimit: 0,
        };
        let none: Script = |query| match query {
            Query::Range(..) | Query::Single(_) => (Answer::Unsat, DIVERGES),
            _ => (Answer::Incomplete, 1_000),
        };
        let (outcome, _) = run(none, 6, user, 1_000_000);
        assert_eq!(outcome.status, Z3Status::TimedOut);
        assert_eq!(outcome.failing, [] as [usize; 0]);
        let one: Script = |query| match query {
            Query::Range(lo, _) if lo >= 4 => (Answer::Unsat, DIVERGES),
            Query::Range(0, 1) => (Answer::Unsat, 1_000),
            _ => (Answer::Incomplete, 1_000),
        };
        let (outcome, _) = run(one, 6, user, 1_000_000);
        assert_eq!(outcome.status, Z3Status::Sat);
        assert_eq!(outcome.failing, [1, 2, 3]);
        assert!(outcome.detail.is_some());
    }

    #[test]
    fn search_that_never_ends_stops_at_the_ceiling() {
        for flags in [1, 40] {
            let (outcome, fake) = run(|_| (Answer::Unsat, DIVERGES), flags, NO_LIMIT, FAST);
            assert_eq!(outcome.status, Z3Status::TimedOut);
            assert_eq!(outcome.failing, [] as [usize; 0]);
            let total: u64 = fake.log.iter().map(|(_, l)| u64::from(l.rlimit)).sum();
            assert_eq!(total, CEILING_RLIMIT);
        }
    }

    #[test]
    fn resource_limit_of_the_user_is_the_total() {
        let user = UserLimits {
            timeout_ms: 0,
            rlimit: 5_000,
        };
        let (outcome, fake) = run(|_| (Answer::Unsat, 6_000), 4, user, FAST);
        assert_eq!(outcome.status, Z3Status::OutOfResource);
        assert_eq!(fake.log.len(), 1);
        assert_eq!(fake.log[0].1.rlimit, 5_000);
        assert_eq!(fake.log[0].0, Query::WholeAfterLoad);
    }

    #[test]
    fn other_arithmetic_solver_can_only_prove() {
        let script: Script = |query| match query {
            Query::OtherArith(None) => (Answer::Unsat, 1_000),
            _ => (Answer::Incomplete, 1_000),
        };
        let mut fake = Fake::new(script, FAST);
        fake.real = true;
        assert_eq!(solve_all(&mut fake, 3, NO_LIMIT).status, Z3Status::Unsat);
        let mut fake = Fake::new(
            |query| match query {
                Query::OtherArith(_) => (Answer::Sat, 1_000),
                _ => (Answer::Incomplete, 1_000),
            },
            FAST,
        );
        fake.real = true;
        let outcome = solve_all(&mut fake, 1, NO_LIMIT);
        assert_eq!(outcome.status, Z3Status::Sat);
        assert!(outcome.uncertain);
    }

    #[test]
    fn only_an_incomplete_reason_counts_as_an_answer() {
        assert_eq!(
            Answer::from_unknown_reason("(incomplete quantifiers)"),
            Answer::Incomplete
        );
        for reason in ["timeout", "canceled", "max. resource limit exceeded", ""] {
            assert_eq!(Answer::from_unknown_reason(reason), Answer::Cut);
        }
    }

    #[test]
    fn range_queries_cost_little_when_the_whole_vc_ended_early() {
        let script: Script = |query| match query {
            Query::Range(lo, hi) if hi - lo > 1 => (Answer::Cut, DIVERGES),
            Query::Range(2, 3)
            | Query::Single(2)
            | Query::Whole
            | Query::WholeIncremental
            | Query::WholeAfterLoad => (Answer::Incomplete, 20_000),
            _ => (Answer::Unsat, 1_000),
        };
        let (outcome, fake) = run(script, 4, NO_LIMIT, FAST);
        assert_eq!((outcome.status, outcome.failing), (Z3Status::Sat, vec![2]));
        let ranges = fake
            .log
            .iter()
            .filter(|(q, _)| matches!(q, Query::Range(lo, hi) if hi - lo > 1));
        assert!(ranges.clone().count() > 0);
        assert!(
            ranges
                .into_iter()
                .all(|(_, limits)| limits.rlimit == 80_000)
        );
    }

    /// The first two assertions end quickly, and the time stops the attempts on the third.
    #[test]
    fn errors_found_before_a_timeout_are_uncertain() {
        let script: Script = |query| match query {
            Query::Range(0, 1) => (Answer::Sat, 1_000),
            Query::Range(2, 3) | Query::Single(2) => (Answer::Cut, DIVERGES),
            Query::Range(1, 2) => (Answer::Unsat, 1_000),
            _ => (Answer::Incomplete, 1_000),
        };
        let limited = UserLimits {
            timeout_ms: 50,
            rlimit: 0,
        };
        let (outcome, _) = run(script, 3, limited, FAST);
        assert_eq!((outcome.status, outcome.failing), (Z3Status::Sat, vec![0]));
        assert!(outcome.uncertain);
        let (outcome, _) = run(script, 3, NO_LIMIT, FAST);
        assert!(!outcome.uncertain);
    }

    /// Cancel at each position in turn: no later attempt starts, and what the earlier attempts
    /// found is not reported.
    #[test]
    fn cancelled_solve_ends_at_once_without_a_verdict() {
        let scripts: [Script; 3] = [
            |query| match query {
                Query::Range(0, 1) | Query::Single(0) => (Answer::Incomplete, 1_000),
                Query::Range(1, 2) => (Answer::Sat, 1_000),
                _ => (Answer::Incomplete, 2_000),
            },
            |_| (Answer::Cut, DIVERGES),
            |query| match query {
                Query::Range(lo, hi) if hi - lo == 1 => (Answer::Unsat, 1_000),
                _ => (Answer::Incomplete, 2_000),
            },
        ];
        for script in scripts {
            let attempts = run(script, 6, NO_LIMIT, FAST).1.log.len();
            assert!(attempts > 3);
            for at in 0..attempts {
                let mut fake = Fake::new(script, FAST);
                fake.cancel_at = Some(at);
                let outcome = solve_all(&mut fake, 6, NO_LIMIT);
                assert_eq!(
                    fake.log.len(),
                    at + 1,
                    "an attempt started after the cancel"
                );
                assert_eq!(outcome, Outcome::cancelled(), "cancelled at {at}");
            }
        }
    }

    #[test]
    fn cancel_during_the_deciding_attempt_discards_its_proof() {
        let mut fake = Fake::new(|_| (Answer::Unsat, 1_000), FAST);
        fake.cancel_at = Some(0);
        let outcome = solve_all(&mut fake, 3, NO_LIMIT);
        assert_eq!(outcome.status, Z3Status::Unknown);
        assert_eq!(outcome.failing, [0_usize; 0]);
    }

    #[test]
    fn early_incomplete_scales_single_and_retry_rlimits_within_bounds() {
        let mut fake = Fake::new(|_| (Answer::Incomplete, 1_000), FAST);
        let mut run = Run {
            backend: &mut fake,
            user: NO_LIMIT,
            left: CEILING_RLIMIT,
            deep_rlimit: None,
            range_rlimit: RANGE_RLIMIT,
            single_rlimit: SINGLE_RLIMIT,
            retry_rlimit: RETRY_RLIMIT,
        };
        run.scale_for_early_incomplete(1_000);
        assert_eq!(run.single_rlimit, MIN_SINGLE_RLIMIT);
        assert_eq!(run.retry_rlimit, MIN_RETRY_RLIMIT);

        run.single_rlimit = SINGLE_RLIMIT;
        run.retry_rlimit = RETRY_RLIMIT;
        run.scale_for_early_incomplete(100_000_000);
        assert_eq!(run.single_rlimit, SINGLE_RLIMIT);
        assert_eq!(run.retry_rlimit, RETRY_RLIMIT);
    }

    #[test]
    fn candidate_subset_check_skipped_when_four_or_fewer_assertions() {
        struct CandidateFake {
            inner: Fake,
            subset_called: bool,
        }

        impl Backend for CandidateFake {
            fn check(&mut self, query: Query, limits: QueryLimits) -> (Answer, u64) {
                self.inner.check(query, limits)
            }

            fn model_flags(&mut self, asked: Range<usize>) -> Vec<usize> {
                self.inner.model_flags(asked)
            }

            fn candidate_model_flags(&mut self, asked: Range<usize>) -> Vec<usize> {
                std::iter::once(0).filter(|i| asked.contains(i)).collect()
            }

            fn check_subset(&mut self, indices: &[usize], _limits: QueryLimits) -> (Answer, u64) {
                self.subset_called = true;
                if indices == [1, 2, 3] {
                    (Answer::Unsat, 1_000)
                } else {
                    (Answer::Incomplete, 1_000)
                }
            }

            fn exclude(&mut self, failed: &[usize]) {
                self.inner.exclude(failed);
            }

            fn parts(&self, idx: usize) -> Range<usize> {
                self.inner.parts(idx)
            }

            fn has_other_arith(&self) -> bool {
                self.inner.has_other_arith()
            }

            fn elapsed_ms(&self) -> u64 {
                self.inner.elapsed_ms()
            }

            fn cancelled(&self) -> bool {
                self.inner.cancelled()
            }
        }

        let script: Script = |query| match query {
            Query::Range(0, 1) | Query::Range(2, 3) => (Answer::Sat, 1_000),
            Query::Range(1, 2) | Query::Range(3, 4) => (Answer::Unsat, 1_000),
            _ => (Answer::Incomplete, 1_000),
        };
        let mut fake = CandidateFake {
            inner: Fake::new(script, FAST),
            subset_called: false,
        };
        fake.inner.failing = vec![0, 2];
        let outcome = solve(&mut fake, 4, NO_LIMIT);
        assert!(!fake.subset_called);
        assert_eq!(outcome.status, Z3Status::Sat);
        assert_eq!(outcome.failing, vec![0, 2]);
    }
}
