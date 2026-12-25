#!/usr/bin/env bash
set -euo pipefail

# Sparse-checkout Dafny's official upstream LitTest integration suite at the
# tag pinned in .dafny-version into .dafny-tests/ (gitignored).
#
# Usage: scripts/setup_dafny_tests.sh [tag]
#   A tag overrides .dafny-version, so that a sync can fetch the suite before it bumps the pin.

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
version="${1:-$(tr -d '[:space:]' < "$repo_root/.dafny-version")}"
if [ -z "$version" ]; then
    echo "Error: .dafny-version is empty." >&2
    exit 1
fi

target_dir="$repo_root/.dafny-tests"
lit_subpath="Source/IntegrationTests/TestFiles/LitTests/LitTest"

if [ -d "$target_dir/.git" ]; then
    current_tag="$(git -C "$target_dir" describe --tags --exact-match 2>/dev/null || true)"
    if [ "$current_tag" = "$version" ] && [ -d "$target_dir/$lit_subpath" ]; then
        echo "Upstream Dafny tests already checked out at $version ($target_dir/$lit_subpath)."
        exit 0
    fi
fi

staging_dir="$(mktemp -d "${repo_root}/.dafny-tests.staging.XXXXXX")"
cleanup() {
    rm -rf "$staging_dir"
}
trap cleanup EXIT

echo "Cloning dafny-lang/dafny@$version ($lit_subpath) into $target_dir..."
git clone --depth 1 --branch "$version" --filter=blob:none --sparse \
    https://github.com/dafny-lang/dafny.git "$staging_dir/repo"
git -C "$staging_dir/repo" sparse-checkout set "$lit_subpath"

rm -rf "$target_dir"
mv "$staging_dir/repo" "$target_dir"
echo "Upstream Dafny LitTest suite ready at $target_dir/$lit_subpath."
