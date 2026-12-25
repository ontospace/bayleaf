#!/usr/bin/env bash
set -euo pipefail

# Sync and diff bayleaf against upstream dafny-lang/dafny.
#
# Subcommands:
#   --check [--fail-on-update]
#       Compare .dafny-version against the latest upstream Dafny release.
#   --diff [target] [--out <path>]
#       Generate a crate-mapped Markdown report of upstream changes since .dafny-version.
#   --apply <version|latest> [--skip-doo] [--run-parity]
#       Refresh .dafny-tests/, DafnyPrelude.bpl, stdlib .doo archives, version constants and,
#       last, .dafny-version, then optionally run bayleaf's compatibility suites.

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
version_file="$repo_root/.dafny-version"
upstream_repo="https://github.com/dafny-lang/dafny.git"
latest_api="https://api.github.com/repos/dafny-lang/dafny/releases/latest"

usage() {
    cat <<'EOF'
Usage:
  scripts/sync_upstream_dafny.sh --check [--fail-on-update]
  scripts/sync_upstream_dafny.sh --diff [target] [--out <path>]
  scripts/sync_upstream_dafny.sh --apply <version|latest> [--skip-doo] [--run-parity]
EOF
}

pinned_tag() {
    if [ ! -f "$version_file" ]; then
        echo "Error: missing $version_file" >&2
        exit 1
    fi
    local raw
    raw="$(tr -d '[:space:]' < "$version_file")"
    if [ -z "$raw" ]; then
        echo "Error: $version_file is empty" >&2
        exit 1
    fi
    printf '%s\n' "$raw"
}

normalize_tag() {
    local raw="$1"
    if [[ "$raw" =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]]; then
        printf 'v%s\n' "$raw"
    else
        printf '%s\n' "$raw"
    fi
}

fetch_latest_tag() {
    local auth_header=() token="${GH_TOKEN:-${GITHUB_TOKEN:-}}"
    if [ -n "$token" ]; then
        auth_header=(-H "Authorization: Bearer $token")
    fi

    local json tag=""
    if json="$(curl -fsSL ${auth_header[@]+"${auth_header[@]}"} -H "Accept: application/vnd.github+json" "$latest_api" 2>/dev/null)"; then
        tag="$(python3 -c 'import json,sys; print(json.load(sys.stdin).get("tag_name",""))' <<<"$json" 2>/dev/null || true)"
    fi
    if [ -z "$tag" ]; then
        tag="$(git ls-remote --tags --sort=-v:refname "$upstream_repo" 'v[0-9]*.[0-9]*.[0-9]*' \
            | awk -F'refs/tags/' 'NF>1 && $2 !~ /\^\{\}$/ { print $2; exit }')"
    fi
    if [ -z "$tag" ]; then
        echo "Error: unable to determine latest upstream Dafny release tag." >&2
        exit 1
    fi
    printf '%s\n' "$tag"
}

cmd_check() {
    local fail_on_update=0
    while [ "$#" -gt 0 ]; do
        case "$1" in
            --fail-on-update) fail_on_update=1 ;;
            *) echo "Unknown option for --check: $1" >&2; usage; exit 1 ;;
        esac
        shift
    done

    local pinned latest
    pinned="$(pinned_tag)"
    latest="$(fetch_latest_tag)"
    echo "Pinned Dafny version: $pinned"
    echo "Latest upstream Dafny: $latest"
    if [ "$pinned" = "$latest" ]; then
        echo "Status: up-to-date"
        return 0
    fi
    echo "Status: update-available ($pinned -> $latest)"
    if [ "$fail_on_update" -eq 1 ]; then
        return 2
    fi
    return 0
}

cmd_diff() {
    local target="" out_path=""
    while [ "$#" -gt 0 ]; do
        case "$1" in
            --out)
                shift
                [ "$#" -gt 0 ] || { echo "Error: --out requires a path" >&2; exit 1; }
                out_path="$1"
                ;;
            -*)
                echo "Unknown option for --diff: $1" >&2
                usage
                exit 1
                ;;
            *)
                target="$1"
                ;;
        esac
        shift
    done

    local pinned
    pinned="$(pinned_tag)"
    if [ -z "$target" ]; then
        target="$(fetch_latest_tag)"
    else
        target="$(normalize_tag "$target")"
    fi

    local report=""
    if [ "$pinned" = "$target" ]; then
        report="# Upstream Dafny Diff ($pinned..$target)

No upstream changes: pinned version matches target \`$target\`.

- Commits: \`0\`
- Changed files: \`0\`"
    else
        local staging
        staging="$(mktemp -d "${TMPDIR:-/tmp}/bayleaf-upstream-diff.XXXXXX")"
        trap 'rm -rf "$staging"' RETURN

        git init -q "$staging/repo"
        git -C "$staging/repo" remote add origin "$upstream_repo"
        git -C "$staging/repo" fetch -q --filter=blob:none origin "refs/tags/$pinned:refs/tags/$pinned"
        if [[ "$target" == v* ]]; then
            git -C "$staging/repo" fetch -q --filter=blob:none origin "refs/tags/$target:refs/tags/$target" 2>/dev/null \
                || git -C "$staging/repo" fetch -q --filter=blob:none origin "$target:refs/heads/target_ref"
        else
            git -C "$staging/repo" fetch -q --filter=blob:none origin "$target:refs/heads/target_ref" 2>/dev/null \
                || git -C "$staging/repo" fetch -q --filter=blob:none origin "refs/tags/$target:refs/tags/$target"
        fi
        local target_ref="$target"
        if ! git -C "$staging/repo" rev-parse --verify -q "$target_ref^{commit}" >/dev/null; then
            target_ref="refs/heads/target_ref"
        fi

        local commits_file="$staging/commits.txt"
        local files_file="$staging/files.txt"
        local prelude_file="$staging/prelude.diff"
        git -C "$staging/repo" log --oneline "$pinned..$target_ref" > "$commits_file"
        git -C "$staging/repo" diff --name-status "$pinned..$target_ref" > "$files_file"
        git -C "$staging/repo" diff "$pinned..$target_ref" -- Source/DafnyCore/DafnyPrelude.bpl > "$prelude_file" || true

        report="$(python3 - "$pinned" "$target" "$commits_file" "$files_file" "$prelude_file" <<'PY'
import pathlib, sys
pinned, target, commits_p, files_p, prelude_p = sys.argv[1:6]
commits = [line for line in pathlib.Path(commits_p).read_text(errors="replace").splitlines() if line.strip()]
files = [line.split("\t", 1) for line in pathlib.Path(files_p).read_text(errors="replace").splitlines() if "\t" in line]
prelude = pathlib.Path(prelude_p).read_text(errors="replace")

BUCKETS = [
    ("bayleaf-syntax / bayleaf-core", ("Source/DafnyCore/Dafny.atg", "Source/DafnyCore/Scanner", "Source/DafnyCore/Parser", "Source/DafnyCore/Options", "Source/DafnyCore/Generic")),
    ("bayleaf-resolve", ("Source/DafnyCore/Resolver", "Source/DafnyCore/AST")),
    ("bayleaf-rewrite", ("Source/DafnyCore/Rewriters",)),
    ("bayleaf-boogie / bayleaf-vc / bayleaf-smt", ("Source/DafnyCore/Verifier", "Source/DafnyCore/DafnyPrelude.bpl")),
    ("bayleaf-codegen", ("Source/DafnyCore/Compilers", "Source/DafnyRuntime")),
    ("bayleaf-lsp", ("Source/DafnyLanguageServer",)),
    ("bayleaf-driver / bayleaf-cli", ("Source/DafnyDriver",)),
    ("crates/bayleaf-syntax/assets/*.doo", ("Source/DafnyStandardLibraries",)),
    (".dafny-tests/ (compat-harness)", ("Source/IntegrationTests/TestFiles/LitTests/LitTest",)),
]

grouped = {label: [] for label, _ in BUCKETS}
other = []
lit_changes = []

for status, path in files:
    if path.startswith("Source/IntegrationTests/TestFiles/LitTests/LitTest"):
        lit_changes.append(f"`{status}` `{path}`")
    for label, prefixes in BUCKETS:
        if path.startswith(prefixes):
            grouped[label].append(f"`{status}` `{path}`")
            break
    else:
        other.append(f"`{status}` `{path}`")

def bullets(items, limit, noun):
    out.extend(f"- {item}" for item in items[:limit])
    if len(items) > limit:
        out.append(f"- ... and {len(items) - limit} more {noun}")

out = [
    f"# Upstream Dafny Diff (`{pinned}..{target}`)",
    "",
    f"- Commits: `{len(commits)}`",
    f"- Changed files: `{len(files)}`",
    "",
    "## Changes Mapped to bayleaf Crates",
    "",
]
for label, _ in BUCKETS:
    items = grouped[label]
    if items:
        out.append(f"### {label} ({len(items)})")
        bullets(items, 50, "files")
        out.append("")
if other:
    out.append(f"### Other Upstream Paths ({len(other)})")
    bullets(other, 30, "files")
    out.append("")

out.append("## `Source/DafnyCore/DafnyPrelude.bpl` Diff")
out.append("")
if prelude.strip():
    lines = prelude.splitlines()
    snippet = "\n".join(lines[:200])
    out.append("```diff")
    out.append(snippet)
    if len(lines) > 200:
        out.append(f"... ({len(lines) - 200} more diff lines truncated)")
    out.append("```")
else:
    out.append("No changes to `DafnyPrelude.bpl`.")
out.append("")

out.append(f"## Added / Modified / Removed LitTests ({len(lit_changes)})")
out.append("")
if lit_changes:
    bullets(lit_changes, 100, "LitTest changes")
else:
    out.append("No LitTest changes.")
out.append("")

out.append(f"## Commit Log (`{pinned}..{target}`)")
out.append("")
bullets([f"`{c}`" for c in commits], 100, "commits")
print("\n".join(out))
PY
)"
    fi

    if [ -n "$out_path" ]; then
        printf '%s\n' "$report" > "$out_path"
        echo "Wrote upstream diff report to $out_path"
    else
        printf '%s\n' "$report"
    fi
}

require_non_empty() {
    if [ ! -s "$1" ]; then
        echo "Error: the download of ${1##*/} is empty." >&2
        exit 1
    fi
}

cmd_apply() {
    local requested="" skip_doo=0 run_parity=0
    while [ "$#" -gt 0 ]; do
        case "$1" in
            --skip-doo) skip_doo=1 ;;
            --run-parity) run_parity=1 ;;
            -*)
                echo "Unknown option for --apply: $1" >&2
                usage
                exit 1
                ;;
            *)
                requested="$1"
                ;;
        esac
        shift
    done
    if [ -z "$requested" ]; then
        echo "Error: --apply requires <version|latest>" >&2
        usage
        exit 1
    fi

    local tag bare
    if [ "$requested" = "latest" ]; then
        tag="$(fetch_latest_tag)"
    else
        tag="$(normalize_tag "$requested")"
    fi
    bare="${tag#v}"
    if ! [[ "$bare" =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]]; then
        echo "Error: expected version tag vX.Y.Z or X.Y.Z, got '$tag'" >&2
        exit 1
    fi

    echo "Applying upstream Dafny $tag..."

    # Every step that can fail works in the staging directory or in the gitignored .dafny-tests/,
    # so a failure leaves the tracked files, and first of all .dafny-version, as they were.
    apply_staging="$(mktemp -d "${TMPDIR:-/tmp}/bayleaf-upstream-sync.XXXXXX")"
    trap 'rm -rf "$apply_staging"' EXIT

    local prelude_url="https://raw.githubusercontent.com/dafny-lang/dafny/$tag/Source/DafnyCore/DafnyPrelude.bpl"
    echo "Fetching $prelude_url..."
    curl -fsSL "$prelude_url" -o "$apply_staging/DafnyPrelude.bpl"
    require_non_empty "$apply_staging/DafnyPrelude.bpl"

    local archive doo_archives=()
    if [ "$skip_doo" -eq 0 ]; then
        doo_archives=(DafnyStandardLibraries.doo DafnyStandardLibraries-notarget.doo)
        local rel_api asset_url
        rel_api="https://api.github.com/repos/dafny-lang/dafny/releases/tags/$tag"
        echo "Querying release assets at $rel_api..."
        local rel_json
        rel_json="$(curl -fsSL -H "Accept: application/vnd.github+json" "$rel_api")"
        asset_url="$(REL_JSON="$rel_json" python3 - "$bare" <<'PY'
import json, os, sys
bare = sys.argv[1]
assets = json.loads(os.environ["REL_JSON"]).get("assets", [])
for a in assets:
    name = a.get("name", "")
    if name.startswith(f"dafny-{bare}-") and name.endswith(".zip"):
        print(a["browser_download_url"])
        break
PY
)"
        if [ -z "$asset_url" ]; then
            echo "Error: no release zip found matching dafny-$bare-*.zip for $tag" >&2
            exit 1
        fi
        echo "Downloading $asset_url..."
        curl -fsSL "$asset_url" -o "$apply_staging/dafny.zip"
        for archive in "${doo_archives[@]}"; do
            unzip -oqj "$apply_staging/dafny.zip" "*/$archive" -d "$apply_staging"
            require_non_empty "$apply_staging/$archive"
        done
    fi

    local driver_src="$repo_root/crates/bayleaf-driver/src/lib.rs"
    local doo_src="$repo_root/crates/bayleaf-syntax/src/doo.rs"
    python3 - "$bare" "$driver_src" "$doo_src" "$apply_staging" <<'PY'
import pathlib, re, sys
bare, driver_p, doo_p, staging = sys.argv[1:5]

def bump(source_p, decl, value, staged_name):
    source, count = re.subn(rf'({decl}: &str = ")[^"]+(";)', rf'\g<1>{value}\g<2>', pathlib.Path(source_p).read_text())
    if count != 1:
        raise SystemExit(f"failed to update {decl.split()[-1]}")
    (pathlib.Path(staging) / staged_name).write_text(source)

bump(driver_p, "const DAFNY_COMPAT_VERSION", bare, "driver_lib.rs")
bump(doo_p, "pub const BUNDLED_DAFNY_VERSION", f"{bare}.0", "doo.rs")
PY

    "$repo_root/scripts/setup_dafny_tests.sh" "$tag"

    cat "$apply_staging/DafnyPrelude.bpl" > "$repo_root/crates/bayleaf-boogie/assets/DafnyPrelude.bpl"
    for archive in ${doo_archives[@]+"${doo_archives[@]}"}; do
        cat "$apply_staging/$archive" > "$repo_root/crates/bayleaf-syntax/assets/$archive"
    done
    cat "$apply_staging/driver_lib.rs" > "$driver_src"
    cat "$apply_staging/doo.rs" > "$doo_src"
    printf '%s\n' "$tag" > "$version_file"

    echo "Updated workspace assets and version constants to $tag."
    git -C "$repo_root" status --short
    git -C "$repo_root" diff --stat

    if [ "$run_parity" -eq 1 ]; then
        echo "Building release binaries and running parity suites..."
        (cd "$repo_root/.." && cargo build --release --manifest-path "$repo_root/Cargo.toml" --bin bayleaf --bin compat-harness)
        (
            cd "$repo_root"
            ./target/release/compat-harness --smoke-only
            ./target/release/compat-harness --upstream-parse
            ./target/release/compat-harness --comp-lit
            ./target/release/compat-harness --verify-lit --allow-failures
        )
    else
        echo "Next steps:"
        echo "  just upstream-diff $tag"
        echo "  just parity"
    fi
}

if [ "$#" -lt 1 ]; then
    usage
    exit 1
fi

case "$1" in
    --check) shift; cmd_check "$@" ;;
    --diff) shift; cmd_diff "$@" ;;
    --apply) shift; cmd_apply "$@" ;;
    -h|--help) usage ;;
    *) echo "Unknown command: $1" >&2; usage; exit 1 ;;
esac
