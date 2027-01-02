//! Independent diagnostic expectations for the two false proofs documented
//! in KNOWN_BUGS.md. Only the harness has this information. A source edit
//! invalidates its fingerprint. Moving the file only changes the printed path.

use crate::diff::DiffOutcome;
use bayleaf_core::hash::hash_hex;
use std::process::Output;

const DOMAIN: &str = "d8ca44d74a23fb88959f323069043f110e187abbca3577d7cdac7982813705a3";
const WIDE: &str = "067bf04144764027621b274e92e9d4cadf97f237d3dd29a5f732e6303f884a80";

pub fn compare(source: &[u8], path: &str, b: &Output, d: &Output) -> Option<(DiffOutcome, String)> {
    let expected = Expected::for_source(source, path)?;
    let correct = expected.render(&expected.failures);
    // Reject even a byte-for-byte match if both verifiers accept a
    // known false assertion. Never forgive a different diagnostic either.
    if b.status.code() != Some(4) || !b.stderr.is_empty() || b.stdout != correct.as_bytes() {
        return Some((
            DiffOutcome::OutputDiff,
            format!(
                "expected all {} independently refuted assertions, exact diagnostics and exit 4",
                expected.failures.len()
            ),
        ));
    }
    if d.stderr.is_empty()
        && let Some(accepted) = expected.false_proofs(d.status.code(), &d.stdout)
    {
        return Some((
            DiffOutcome::Corrected,
            format!("pinned Dafny accepted {accepted} false assertion(s), see KNOWN_BUGS.md"),
        ));
    }
    None
}

struct Expected {
    obligations: usize,
    failures: Vec<String>,
}

impl Expected {
    fn for_source(source: &[u8], path: &str) -> Option<Self> {
        // ground_integer independently recomputes the values in the
        // 54 arithmetic equalities. The domain example executes assert
        // false with b == false. All other obligations must succeed.
        let (obligations, range) = match hash_hex(source).as_str() {
            DOMAIN => (4, 12..=12),
            WIDE => (66, 72..=125),
            _ => return None,
        };
        let lines: Vec<_> = std::str::from_utf8(source).ok()?.lines().collect();
        let mut failures = Vec::new();
        for line in range {
            let text = lines.get(line - 1)?;
            let column = text.find("assert ")?;
            let pad = " ".repeat(line.to_string().len());
            let indent = " ".repeat(column);
            failures.push(format!(
                "{path}({line},{column}): Error: assertion could not be proved\n{pad} |\n{line} | {text}\n{pad} | {indent}^^^^^^\n\n"
            ));
        }
        Some(Self {
            obligations,
            failures,
        })
    }

    fn render(&self, errors: &[String]) -> String {
        let n = errors.len();
        let verified = self.obligations - n;
        let plural = if n == 1 { "" } else { "s" };
        format!(
            "{}\nDafny program verifier finished with {verified} verified, {n} error{plural}\n",
            errors.concat()
        )
    }

    // The set of false arithmetic claims accepted by the pinned solver
    // varies between runs. Require an ordered, proper subset of complete
    // diagnostic blocks and the exact corresponding summary. A timeout,
    // an extra warning, reordered output or a changed location is a diff.
    fn false_proofs(&self, exit: Option<i32>, stdout: &[u8]) -> Option<usize> {
        let mut rest = std::str::from_utf8(stdout).ok()?;
        let mut reported = Vec::new();
        for error in &self.failures {
            if let Some(tail) = rest.strip_prefix(error) {
                rest = tail;
                reported.push(error.clone());
            }
        }
        let accepted = self.failures.len() - reported.len();
        (accepted != 0
            && exit == Some(if reported.is_empty() { 0 } else { 4 })
            && stdout == self.render(&reported).as_bytes())
        .then_some(accepted)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const READS: &[u8] =
        include_bytes!("../../../crates/bayleaf-driver/tests/fixtures/read_frame_domain.dfy");
    const NUMBERS: &[u8] =
        include_bytes!("../../../crates/bayleaf-driver/tests/fixtures/wide_arithmetic.dfy");

    #[test]
    fn unchanged_inputs_only_and_no_other_difference() {
        for input in [READS, NUMBERS] {
            let mut changed = input.to_vec();
            changed.push(b' ');
            assert!(Expected::for_source(&changed, "unchanged.dfy").is_none());
            let e = Expected::for_source(input, "new.dfy").expect("documented source");
            let correct = e.render(&e.failures);
            assert_eq!(e.false_proofs(Some(4), correct.as_bytes()), None);
            let omitted = &e.failures[1..];
            let upstream = e.render(omitted);
            let code = if omitted.is_empty() { 0 } else { 4 };
            assert_eq!(e.false_proofs(Some(code), upstream.as_bytes()), Some(1));
            assert_eq!(e.false_proofs(None, upstream.as_bytes()), None);
            assert_eq!(e.false_proofs(Some(1), upstream.as_bytes()), None);
            for other in [
                format!("warning\n{upstream}"),
                upstream.replace("verified", "verified, 1 time out"),
                upstream.replace('\n', "\r\n"),
                upstream.replace("error", "error "),
            ] {
                assert_eq!(e.false_proofs(Some(code), other.as_bytes()), None);
            }
        }
    }

    #[test]
    fn arithmetic_order_locations_and_counts_are_strict() {
        let e = Expected::for_source(NUMBERS, "arithmetic.dfy").expect("documented source");
        assert_eq!(e.failures.len(), 54);
        let mut subset = e.failures[2..].to_vec();
        let reference = e.render(&subset);
        assert_eq!(e.false_proofs(Some(4), reference.as_bytes()), Some(2));
        for changed in [
            reference.replace("(74,26)", "(74,27)"),
            reference.replace("14 verified", "15 verified"),
            reference.replace("^^^^^^", "^^^^^"),
        ] {
            assert_eq!(e.false_proofs(Some(4), changed.as_bytes()), None);
        }
        subset.swap(0, 1);
        assert_eq!(e.false_proofs(Some(4), e.render(&subset).as_bytes()), None);
    }
    #[cfg(unix)]
    #[test]
    fn copying_an_incorrect_proof_is_a_failure_even_if_all_bytes_match() {
        use std::os::unix::process::ExitStatusExt as _;
        use std::process::ExitStatus;
        let path = "example.dfy";
        let expected = Expected::for_source(READS, path).expect("unchanged input");
        let accepted = Output {
            status: ExitStatus::from_raw(0),
            stdout: expected.render(&[]).into_bytes(),
            stderr: vec![],
        };
        let mut rejected = Output {
            status: ExitStatus::from_raw(4 << 8),
            stdout: expected.render(&expected.failures).into_bytes(),
            stderr: vec![],
        };
        let classify = |b: &Output, d: &Output| compare(READS, path, b, d).map(|r| r.0);
        assert_eq!(
            classify(&accepted, &accepted),
            Some(DiffOutcome::OutputDiff)
        );
        assert_eq!(classify(&rejected, &accepted), Some(DiffOutcome::Corrected));
        assert_eq!(classify(&rejected, &rejected), None);
        rejected.stderr.push(b'X');
        assert_eq!(
            classify(&rejected, &accepted),
            Some(DiffOutcome::OutputDiff)
        );
        rejected.stderr.clear();
        rejected.stdout.pop();
        assert_eq!(
            classify(&rejected, &accepted),
            Some(DiffOutcome::OutputDiff)
        );
    }
}
