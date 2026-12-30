//! Rate-limited, best-effort removal of old entries from the on-disk caches.

use std::ffi::OsStr;
use std::fs::{self, DirEntry};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use bayleaf_core::DafnyOptions;

use crate::cache::resolve_cache_root;

/// Every cache directory that bayleaf has written, current and older formats. The cache root
/// can hold unrelated files, so nothing else is touched.
const CACHE_DIR_NAMES: [&str; 5] = [
    "vc-cache-v1",
    "vc-cache-v2",
    "vc-cache-v3",
    "prog-v1",
    "member-v1",
];
/// Extensions of the entries in those directories, and of a write that did not complete.
const ENTRY_EXTENSIONS: [&str; 5] = ["unsat", "vc", "cache", "ok", "tmp"];
const STAMP_NAME: &str = "cleanup-stamp";
const DAY: Duration = Duration::from_hours(24);
/// Entries are not touched on a hit, so this is the time since an entry was written. Removing
/// an entry that is still in use only costs one cache miss.
const MAX_ENTRY_AGE: Duration = Duration::from_hours(30 * 24);
/// A very large cache is cleaned over several days instead of in one long pause.
const TIME_BUDGET: Duration = Duration::from_secs(1);

/// Remove cache entries older than 30 days, at most once a day.
///
/// Does nothing when `opts` turns the caches off. Costs one `stat` when a cleanup is not due.
/// Every failure is ignored, because a leftover entry is harmless.
pub fn clean_stale_cache_entries(opts: &DafnyOptions) {
    if opts.no_cache || opts.strict_fresh_solver || opts.solver_log.is_some() {
        return;
    }
    clean_cache_root(&resolve_cache_root(), SystemTime::now());
}

fn clean_cache_root(root: &Path, now: SystemTime) {
    let stamp = root.join(STAMP_NAME);
    if let Ok(meta) = fs::symlink_metadata(&stamp)
        && (!meta.is_file() || meta.modified().is_ok_and(|t| is_younger_than(t, now, DAY)))
    {
        return;
    }
    // Claim the cleanup first. Without a stamp the next run would repeat it, so give up.
    let secs = now
        .duration_since(UNIX_EPOCH)
        .map_or(0, |since| since.as_secs());
    if fs::write(&stamp, format!("{secs}\n")).is_err() {
        return;
    }

    let mut shards: Vec<PathBuf> = CACHE_DIR_NAMES
        .iter()
        .map(|name| root.join(name))
        .filter(|dir| fs::symlink_metadata(dir).is_ok_and(|meta| meta.is_dir()))
        .flat_map(|dir| read_entries(&dir))
        .filter(is_shard_dir)
        .map(|entry| entry.path())
        .collect();
    if shards.is_empty() {
        return;
    }
    // Start at a different shard each day, so that the time budget cannot starve any of them.
    let offset = usize::try_from(secs / DAY.as_secs() * 97).unwrap_or(0) % shards.len();
    shards.rotate_left(offset);

    let started = Instant::now();
    for shard in shards {
        if started.elapsed() > TIME_BUDGET {
            break;
        }
        for entry in read_entries(&shard) {
            if is_stale_entry(&entry, now) {
                let _ = fs::remove_file(entry.path());
            }
        }
    }
}

/// A time in the future counts as old, so that a clock change cannot stop the cleanup.
fn is_younger_than(time: SystemTime, now: SystemTime, limit: Duration) -> bool {
    now.duration_since(time).is_ok_and(|age| age < limit)
}

fn read_entries(dir: &Path) -> impl Iterator<Item = DirEntry> + use<> {
    fs::read_dir(dir).into_iter().flatten().flatten()
}

/// Whether `entry` is a real directory (not a symlink) with a two-digit hex name.
fn is_shard_dir(entry: &DirEntry) -> bool {
    let name = entry.file_name();
    let name = name.as_encoded_bytes();
    name.len() == 2
        && name.iter().all(u8::is_ascii_hexdigit)
        && entry.file_type().is_ok_and(|kind| kind.is_dir())
}

/// Whether `entry` is a regular cache file (not a symlink) past the age limit.
fn is_stale_entry(entry: &DirEntry, now: SystemTime) -> bool {
    let path = entry.path();
    let known_extension = path
        .extension()
        .and_then(OsStr::to_str)
        .is_some_and(|ext| ENTRY_EXTENSIONS.contains(&ext));
    known_extension
        && entry.metadata().is_ok_and(|meta| {
            meta.is_file()
                && meta
                    .modified()
                    .is_ok_and(|t| now.duration_since(t).is_ok_and(|age| age >= MAX_ENTRY_AGE))
        })
}

#[cfg(test)]
mod tests {
    use std::fs::File;
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::*;

    static SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempRoot(PathBuf);

    impl TempRoot {
        fn new() -> Self {
            let seq = SEQ.fetch_add(1, Ordering::Relaxed);
            let dir =
                std::env::temp_dir().join(format!("bayleaf_cleanup_{}_{seq}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).expect("create root");
            Self(dir)
        }

        fn write(&self, rel: &str, age: Duration) -> PathBuf {
            let path = self.0.join(rel);
            fs::create_dir_all(path.parent().expect("parent")).expect("create parent");
            fs::write(&path, "x").expect("write entry");
            set_age(&path, age);
            path
        }
    }

    impl Drop for TempRoot {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn set_age(path: &Path, age: Duration) {
        let file = File::options().write(true).open(path).expect("open entry");
        file.set_modified(SystemTime::now() - age).expect("set age");
    }

    #[test]
    fn removes_only_old_entries_of_known_caches() {
        let root = TempRoot::new();
        let old = MAX_ENTRY_AGE + DAY;
        let stale = [
            root.write("vc-cache-v1/00/a.unsat", old),
            root.write("vc-cache-v2/0f/a.vc", old),
            root.write("vc-cache-v2/0f/a.1.2.tmp", old),
            root.write("prog-v1/ab/a.cache", old),
            root.write("member-v1/ff/a.ok", old),
        ];
        let kept = [
            root.write("vc-cache-v2/0f/new.vc", DAY),
            root.write("vc-cache-v2/0f/notes.txt", old),
            root.write("vc-cache-v2/other/a.vc", old),
            root.write("vc-cache-v2/a.vc", old),
            root.write("unrelated/00/a.vc", old),
            root.write("a.vc", old),
        ];
        clean_cache_root(&root.0, SystemTime::now());
        for path in &stale {
            assert!(!path.exists(), "{} must be removed", path.display());
        }
        for path in &kept {
            assert!(path.exists(), "{} must be kept", path.display());
        }
    }

    #[test]
    fn runs_at_most_once_a_day() {
        let root = TempRoot::new();
        let old = MAX_ENTRY_AGE + DAY;
        clean_cache_root(&root.0, SystemTime::now());
        let entry = root.write("vc-cache-v2/00/a.vc", old);
        clean_cache_root(&root.0, SystemTime::now());
        assert!(entry.exists(), "a fresh stamp must skip the cleanup");

        set_age(&root.0.join(STAMP_NAME), DAY * 2);
        clean_cache_root(&root.0, SystemTime::now());
        assert!(!entry.exists(), "an old stamp must allow the cleanup");
    }

    #[test]
    fn missing_root_is_ignored_and_not_created() {
        let root = TempRoot::new();
        let missing = root.0.join("missing");
        clean_cache_root(&missing, SystemTime::now());
        assert!(!missing.exists());
    }

    #[cfg(unix)]
    #[test]
    fn does_not_follow_symlinks() {
        use std::os::unix::fs::symlink;

        let root = TempRoot::new();
        let outside = TempRoot::new();
        let old = MAX_ENTRY_AGE + DAY;
        let in_dir = outside.write("cache/00/a.vc", old);
        let in_shard = outside.write("shard/a.vc", old);
        let single = outside.write("single.vc", old);
        root.write("prog-v1/00/a.cache", DAY);
        symlink(outside.0.join("cache"), root.0.join("vc-cache-v2")).expect("link cache dir");
        symlink(outside.0.join("shard"), root.0.join("prog-v1/01")).expect("link shard");
        let link = root.0.join("prog-v1/00/b.cache");
        symlink(&single, &link).expect("link entry");

        clean_cache_root(&root.0, SystemTime::now());
        for path in [&in_dir, &in_shard, &single, &link] {
            assert!(path.exists(), "{} must be kept", path.display());
        }
    }
}
