//! Fast, non-cryptographic FxHash-based hasher and map/set aliases.
//!
//! Intended for hot internal compiler tables where keys are trusted and
//! iteration order does not affect externally visible output or proof search.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, Hasher};

const SEED64: u64 = 0x517c_c1b7_2722_0a95;

/// Pure-Rust, zero-unsafe FxHasher matching `rustc-hash` semantics.
#[derive(Debug, Clone, Default)]
pub struct FxHasher {
    hash: u64,
}

impl FxHasher {
    #[must_use]
    pub const fn new() -> Self {
        Self { hash: 0 }
    }

    #[inline]
    fn add_to_hash(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(SEED64);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }

    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        while let Some((chunk, rest)) = bytes.split_first_chunk::<8>() {
            self.add_to_hash(u64::from_ne_bytes(*chunk));
            bytes = rest;
        }
        if let Some((chunk, rest)) = bytes.split_first_chunk::<4>() {
            self.add_to_hash(u64::from(u32::from_ne_bytes(*chunk)));
            bytes = rest;
        }
        if let Some((chunk, rest)) = bytes.split_first_chunk::<2>() {
            self.add_to_hash(u64::from(u16::from_ne_bytes(*chunk)));
            bytes = rest;
        }
        if let Some(&b) = bytes.first() {
            self.add_to_hash(u64::from(b));
        }
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add_to_hash(u64::from(i));
    }

    #[inline]
    fn write_u16(&mut self, i: u16) {
        self.add_to_hash(u64::from(i));
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add_to_hash(u64::from(i));
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add_to_hash(i);
    }

    #[inline]
    fn write_u128(&mut self, i: u128) {
        let bytes = i.to_le_bytes();
        let lo = u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]);
        let hi = u64::from_le_bytes([
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
        ]);
        self.add_to_hash(lo);
        self.add_to_hash(hi);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add_to_hash(i as u64);
    }
}

/// Deterministic `BuildHasher` constructing [`FxHasher`] instances.
#[derive(Debug, Clone, Copy, Default)]
pub struct FastBuildHasher;

impl BuildHasher for FastBuildHasher {
    type Hasher = FxHasher;

    #[inline]
    fn build_hasher(&self) -> Self::Hasher {
        FxHasher::new()
    }
}

/// `HashMap` backed by [`FastBuildHasher`].
pub type FastHashMap<K, V> = HashMap<K, V, FastBuildHasher>;

/// `HashSet` backed by [`FastBuildHasher`].
pub type FastHashSet<T> = HashSet<T, FastBuildHasher>;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fast_hash_map_and_set_round_trip() {
        let mut map = FastHashMap::default();
        for i in 0_u32..128 {
            map.insert(i, format!("v{i}"));
        }
        assert_eq!(map.len(), 128);
        assert_eq!(map.get(&42).map(String::as_str), Some("v42"));

        let mut set = FastHashSet::default();
        assert!(set.insert("alpha"));
        assert!(set.insert("beta"));
        assert!(!set.insert("alpha"));
        assert!(set.contains("beta"));
    }
}
