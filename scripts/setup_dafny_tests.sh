#!/usr/bin/env bash
set -euo pipefail

# Sparse-checkout Dafny's official upstream LitTest integration suite at the
# nightly build or tag pinned in .dafny-version into .dafny-tests/ (gitignored).
#
# Usage: scripts/setup_dafny_tests.sh [version]
#   A version argument overrides .dafny-version, so that a sync can fetch the suite before it bumps the pin.

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
upstream_repo="https://github.com/dafny-lang/dafny.git"
version="${1:-$(tr -d '[:space:]' < "$repo_root/.dafny-version")}"
if [ -z "$version" ]; then
    echo "Error: .dafny-version is empty." >&2
    exit 1
fi

target_dir="$repo_root/.dafny-tests"
lit_subpath="Source/IntegrationTests/TestFiles/LitTests/LitTest"

curl_gh() {
    local token="${GH_TOKEN:-${GITHUB_TOKEN:-}}"
    if [ -n "$token" ]; then
        printf 'header = "Authorization: Bearer %s"\n' "$token" \
            | curl -fsSL --proto '=https' --tlsv1.2 --connect-timeout 15 --max-time 300 --config - -H "Accept: application/vnd.github+json" "$@"
    else
        curl -fsSL --proto '=https' --tlsv1.2 --connect-timeout 15 --max-time 300 -H "Accept: application/vnd.github+json" "$@"
    fi
}

resolve_full_sha() {
    local short_sha="$1" full_sha="" curl_err=""
    full_sha="$(git ls-remote "$upstream_repo" refs/tags/nightly refs/heads/master 2>/dev/null \
        | awk -v pfx="$short_sha" 'index($1, pfx) == 1 { print $1; exit }' || true)"
    if [[ "$full_sha" =~ ^[0-9a-f]{40}$ ]] && [[ "$full_sha" == "$short_sha"* ]]; then
        printf '%s\n' "$full_sha"
        return 0
    fi

    local api_url="https://api.github.com/repos/dafny-lang/dafny/commits/$short_sha"
    local err_file json
    err_file="$(mktemp "${TMPDIR:-/tmp}/bayleaf-sha-err.XXXXXX")"
    if json="$(curl_gh "$api_url" 2>"$err_file")"; then
        full_sha="$(python3 -c 'import json,sys; print(json.load(sys.stdin).get("sha",""))' <<<"$json" 2>>"$err_file" || true)"
    fi
    curl_err="$(cat "$err_file" 2>/dev/null || true)"
    rm -f "$err_file"
    if ! [[ "$full_sha" =~ ^[0-9a-f]{40}$ ]] || [[ "$full_sha" != "$short_sha"* ]]; then
        echo "Error: unable to resolve valid full commit SHA for '$short_sha'. ${curl_err}" >&2
        return 1
    fi
    printf '%s\n' "$full_sha"
}

if [[ "$version" =~ ^nightly-[0-9]{4}-[0-9]{2}-[0-9]{2}-([0-9a-f]{7,40})$ ]]; then
    short_sha="${BASH_REMATCH[1]}"
    if [ -d "$target_dir/.git" ]; then
        head_sha="$(git -C "$target_dir" rev-parse HEAD 2>/dev/null || true)"
        if [[ "$head_sha" == "$short_sha"* ]] && [ -d "$target_dir/$lit_subpath" ]; then
            echo "Upstream Dafny tests already checked out at $version ($target_dir/$lit_subpath)."
            exit 0
        fi
    fi

    full_sha="$(resolve_full_sha "$short_sha")"
    staging_dir="$(mktemp -d "${repo_root}/.dafny-tests.staging.XXXXXX")"
    cleanup() {
        rm -rf "$staging_dir"
    }
    trap cleanup EXIT

    echo "Fetching dafny-lang/dafny@$full_sha ($lit_subpath) into $target_dir..."
    git init -q "$staging_dir/repo"
    git -C "$staging_dir/repo" remote add origin "$upstream_repo"
    git -C "$staging_dir/repo" sparse-checkout init --cone
    git -C "$staging_dir/repo" sparse-checkout set "$lit_subpath"
    git -C "$staging_dir/repo" fetch --depth 1 --filter=blob:none origin "$full_sha"
    git -C "$staging_dir/repo" checkout -q FETCH_HEAD

    rm -rf "$target_dir"
    mv "$staging_dir/repo" "$target_dir"
    echo "Upstream Dafny LitTest suite ready at $target_dir/$lit_subpath."
    exit 0
fi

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
    "$upstream_repo" "$staging_dir/repo"
git -C "$staging_dir/repo" sparse-checkout set "$lit_subpath"

rm -rf "$target_dir"
mv "$staging_dir/repo" "$target_dir"
echo "Upstream Dafny LitTest suite ready at $target_dir/$lit_subpath."
