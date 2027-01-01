use std::ops::Range;

use bayleaf_vc::VcParts;

/// The assertions of one VC, and the checks that Dafny makes for them.
///
/// The numbers from zero are the assertions of the VC. The numbers after them are the parts of the
/// assertions with more than one check.
pub struct Checks<'a> {
    pub(crate) model_limit: usize,
    flag_names: &'a [String],
    ranges: &'a [Range<usize>],
    part_flags: &'a [String],
    /// The script with the definitions of `part_flags`. Most VCs have a proof and do not need it.
    parts_smt2: &'a (dyn Fn() -> Option<String> + Sync),
}

impl<'a> Checks<'a> {
    /// Assertions with one check each.
    #[must_use]
    pub const fn new(flag_names: &'a [String]) -> Self {
        Self {
            model_limit: crate::strategy::ERROR_LIMIT,
            flag_names,
            ranges: &[],
            part_flags: &[],
            parts_smt2: &|| None,
        }
    }

    #[must_use]
    pub const fn with_parts(
        flag_names: &'a [String],
        parts: &'a VcParts,
        parts_smt2: &'a (dyn Fn() -> Option<String> + Sync),
    ) -> Self {
        Self {
            // Prepared conditions may serve several reporting limits through
            // the same cache entry, including --error-limit 0.
            model_limit: usize::MAX,
            flag_names,
            ranges: parts.ranges.as_slice(),
            part_flags: parts.flag_names.as_slice(),
            parts_smt2,
        }
    }

    /// The flags of the assertions.
    #[must_use]
    pub const fn flag_names(&self) -> &'a [String] {
        self.flag_names
    }

    /// The flags of all parts.
    #[must_use]
    pub const fn all_part_flags(&self) -> &'a [String] {
        self.part_flags
    }

    #[must_use]
    pub fn is_part(&self, idx: usize) -> bool {
        idx >= self.flag_names.len()
    }

    /// The flags of the assertions or parts `lo..hi`.
    #[must_use]
    pub fn flags(&self, lo: usize, hi: usize) -> &'a [String] {
        let count = self.flag_names.len();
        if self.is_part(lo) {
            &self.part_flags[lo - count..hi - count]
        } else {
            &self.flag_names[lo..hi]
        }
    }

    #[must_use]
    pub fn parts(&self, idx: usize) -> Range<usize> {
        let count = self.flag_names.len();
        self.ranges
            .get(idx)
            .map_or(0..0, |r| r.start + count..r.end + count)
    }

    /// The script with the parts, without its goal.
    #[must_use]
    pub fn parts_script(&self) -> Option<String> {
        let mut script = (self.parts_smt2)()?;
        let end = script.rfind("\n(assert ")?;
        script.truncate(end);
        Some(script)
    }

    /// The positions of `failing` in the list of all checks of the VC, in order.
    #[must_use]
    pub fn positions(&self, failing: &[usize]) -> Vec<usize> {
        if self.ranges.is_empty() {
            return failing.to_vec();
        }
        let mut first = 0;
        let mut positions = Vec::with_capacity(failing.len());
        for idx in 0..self.ranges.len() {
            let parts = self.parts(idx);
            if parts.len() <= 1 {
                positions.extend(failing.contains(&idx).then_some(first));
            } else {
                let failed = parts.clone().filter(|part| failing.contains(part));
                positions.extend(failed.map(|part| first + part - parts.start));
            }
            first += parts.len().max(1);
        }
        positions
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(names: &[&str]) -> Vec<String> {
        names.iter().map(|&name| name.to_owned()).collect()
    }

    #[test]
    fn parts_have_the_positions_of_their_checks() {
        let flags = names(&["a", "b", "c"]);
        let parts = VcParts {
            ranges: vec![0..0, 0..2, 2..5],
            flag_names: names(&["b0", "b1", "c0", "c1", "c2"]),
            smt2: String::new(),
        };
        let checks = Checks::with_parts(&flags, &parts, &|| None);
        assert!(checks.parts(0).is_empty());
        assert_eq!(checks.parts(2), 5..8);
        assert_eq!(checks.flags(5, 7), names(&["c0", "c1"]));
        assert_eq!(checks.positions(&[0, 4, 5, 7]), vec![0, 2, 3, 5]);
        assert_eq!(Checks::new(&flags).positions(&[2]), vec![2]);
    }
}
