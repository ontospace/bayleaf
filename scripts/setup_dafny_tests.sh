#!/usr/bin/env bash
set -euo pipefail

# Sparse-checkout Dafny's official upstream LitTest integration suite at the
# tag pinned in .dafny-version into .dafny-tests/ (gitignored).

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
version="$(tr -d '[:space:]' < "$repo_root/.dafny-version")"
target_dir="$repo_root/.dafny-tests"
lit_subpath="Source/IntegrationTests/TestFiles/LitTests/LitTest"

if [ -d "$target_dir/.git" ]; then
    current_tag="$(git -C "$target_dir" describe --tags --exact-match 2>/dev/null || true)"
    if [ "$current_tag" = "$version" ] && [ -d "$target_dir/$lit_subpath" ]; then
        echo "Upstream Dafny tests already checked out at $version ($target_dir/$lit_subpath)."
        exit 0
    fi
    rm -rf "$target_dir"
fi

echo "Cloning dafny-lang/dafny@$version ($lit_subpath) into $target_dir..."
git clone --depth 1 --branch "$version" --filter=blob:none --sparse \
    https://github.com/dafny-lang/dafny.git "$target_dir"
git -C "$target_dir" sparse-checkout set "$lit_subpath"
echo "Upstream Dafny LitTest suite ready at $target_dir/$lit_subpath."
