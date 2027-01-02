//! Strict outputs for demonstrated false proofs, documented in KNOWN_BUGS.md.
//! Any edit to the source or the pinned .expect restores the ordinary checks.

use std::path::Path;

const SOURCE: &str = include_str!("../oracles/read4.source");
const UPSTREAM: &str = include_str!("../oracles/read4.upstream");
const CORRECTED: &str = include_str!("../oracles/read4.corrected");

#[derive(Clone, Copy)]
pub struct Oracle {
    stdout: &'static str,
    source_name: &'static str,
    exit: i32,
}

pub fn lookup(source: &str, upstream: &str) -> Option<Oracle> {
    (source == SOURCE && upstream == UPSTREAM).then_some(Oracle {
        stdout: CORRECTED,
        source_name: "ReadPreconditionBypass4.dfy",
        exit: 4,
    })
}

impl Oracle {
    pub fn matches(self, file: &Path, code: Option<i32>, stdout: &[u8], stderr: &[u8]) -> bool {
        // The CLI prints the supplied argument. Render the expected file
        // name only. Never normalize actual output or select by path.
        code == Some(self.exit)
            && stderr.is_empty()
            && stdout
                == self
                    .stdout
                    .replace(self.source_name, &file.to_string_lossy())
                    .as_bytes()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strict_read_oracle_checks_both_inputs_and_every_output_byte() {
        assert!(lookup(&SOURCE.replace("assert false", "assert true"), UPSTREAM).is_none());
        assert!(lookup(SOURCE, &UPSTREAM.replace("(30,2)", "(33,2)")).is_none());
        let oracle = lookup(SOURCE, UPSTREAM).expect("unchanged pin");
        let path = Path::new("moved.dfy");
        let out = CORRECTED.replace("ReadPreconditionBypass4.dfy", "moved.dfy");
        assert!(oracle.matches(path, Some(4), out.as_bytes(), b""));
        assert!(!oracle.matches(path, Some(0), out.as_bytes(), b""));
        assert!(!oracle.matches(path, Some(4), out.as_bytes(), b"warning"));
        assert!(!oracle.matches(path, Some(4), UPSTREAM.as_bytes(), b""));
        for change in [
            out.replace("(31,2)", "(31,3)"),
            out.replace("(44,2)", "(42,2)"),
            out.replace("2 verified", "1 verified"),
            out.replace("4 errors", "3 errors"),
            out.replace("could not", "might not"),
        ] {
            assert!(!oracle.matches(path, Some(4), change.as_bytes(), b""));
        }
    }
}
