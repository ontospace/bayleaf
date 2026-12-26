//! Finds which checks of one verification condition can fail, for `find-dead-code`.
//!
//! Each check is a probe of a basic block. One model tells all blocks that an execution passes, so
//! most blocks need no query of their own.

use bayleaf_boogie::AssertMeta;
use bayleaf_vc::VerificationCondition;

use crate::Z3Status;
use crate::inproc::{ProbeSession, with_dafny_z3_context};

/// Finds checks of `vc` that can fail, and gives an answer for each check.
///
/// `questions` are groups of indices into `vc.assertions`. A question is whether one check of the
/// group can fail, so the other checks of the group can keep the answer `false`. After a failure
/// for which `is_decisive` holds, there are no more queries. As in Dafny, an unknown result counts
/// as a failure, and a query without a result in time does not. `None` if Z3 cannot read `vc`.
#[must_use]
pub fn failing_checks(
    vc: &VerificationCondition,
    questions: &[Vec<usize>],
    is_decisive: impl Fn(&AssertMeta) -> bool + Send + Sync,
) -> Option<Vec<bool>> {
    with_dafny_z3_context(|| {
        let mut session = ProbeSession::new(vc)?;
        let mut fails = vec![false; vc.flag_names.len()];
        for question in questions {
            let mut parts = vec![question.as_slice()];
            while let Some(part) = parts.pop() {
                if part.is_empty() || question.iter().any(|&i| fails[i]) {
                    continue;
                }
                let (status, hits) = session.check(part)?;
                for &hit in &hits {
                    fails[hit] = true;
                }
                if hits.iter().any(|&i| is_decisive(&vc.assertions[i])) {
                    return Some(fails);
                }
                if let [only] = part {
                    fails[*only] = matches!(status, Z3Status::Sat | Z3Status::Unknown);
                } else if status != Z3Status::Unsat {
                    let (first, rest) = part.split_at(part.len() / 2);
                    parts.extend([rest, first]);
                }
            }
        }
        Some(fails)
    })
}
