#!/usr/bin/env bash
set -euo pipefail

# Sync and diff bayleaf against upstream dafny-lang/dafny (tracking nightly by default).
#
# Subcommands:
#   --check [--fail-on-update]
#       Compare .dafny-version against the latest upstream Dafny nightly release.
#   --check-docs
#       Verify README.md, AGENTS.md, and docs/upstream-sync.md match .dafny-version.
#   --diff [target] [--out <path>]
#       Generate a crate-mapped Markdown report of upstream changes since .dafny-version.
#   --apply <version|nightly|latest> [--skip-doo] [--run-parity]
#       Refresh .dafny-tests/, DafnyPrelude.bpl, stdlib .doo archives, version constants and,
#       last, .dafny-version, then optionally run bayleaf's compatibility suites.

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
version_file="$repo_root/.dafny-version"
upstream_repo="https://github.com/dafny-lang/dafny.git"
nightly_api="https://api.github.com/repos/dafny-lang/dafny/releases/tags/nightly"

usage() {
    cat <<'EOF'
Usage:
  scripts/sync_upstream_dafny.sh --check [--fail-on-update]
  scripts/sync_upstream_dafny.sh --check-docs
  scripts/sync_upstream_dafny.sh --diff [target] [--out <path>]
  scripts/sync_upstream_dafny.sh --apply <version|nightly|latest> [--skip-doo] [--run-parity]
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

curl_https() {
    curl -fsSL --proto '=https' --tlsv1.2 --connect-timeout 15 --max-time 300 "$@"
}

curl_gh() {
    local token="${GH_TOKEN:-${GITHUB_TOKEN:-}}"
    if [ -n "$token" ]; then
        printf 'header = "Authorization: Bearer %s"\n' "$token" | curl_https --config - -H "Accept: application/vnd.github+json" "$@"
    else
        curl_https -H "Accept: application/vnd.github+json" "$@"
    fi
}

is_nightly_id() {
    [[ "$1" =~ ^nightly-[0-9]{4}-[0-9]{2}-[0-9]{2}-[0-9a-f]{7,40}$ ]]
}

nightly_short_sha() {
    local id="$1"
    if [[ "$id" =~ ^nightly-[0-9]{4}-[0-9]{2}-[0-9]{2}-([0-9a-f]{7,40})$ ]]; then
        printf '%s\n' "${BASH_REMATCH[1]}"
        return 0
    fi
    return 1
}

fetch_latest_nightly() {
    local tmp_json err_file tag="" detail=""
    tmp_json="$(mktemp "${TMPDIR:-/tmp}/bayleaf-nightly-rel.XXXXXX")"
    err_file="$(mktemp "${TMPDIR:-/tmp}/bayleaf-nightly-err.XXXXXX")"
    if curl_gh "$nightly_api" -o "$tmp_json" 2>"$err_file"; then
        tag="$(python3 - "$tmp_json" <<'PY' 2>>"$err_file" || true
import json, re, sys
with open(sys.argv[1], "r", encoding="utf-8") as fh:
    data = json.load(fh)
name = data.get("name", "") or ""
m = re.search(r"nightly-\d{4}-\d{2}-\d{2}-[0-9a-f]{7,40}", name)
if m:
    print(m.group(0))
    raise SystemExit(0)
pat = re.compile(r"^dafny-(nightly-\d{4}-\d{2}-\d{2}-[0-9a-f]{7,40})-.*\.zip$")
matches = []
for asset in data.get("assets", []) or []:
    am = pat.match(asset.get("name", "") or "")
    if am:
        matches.append(am.group(1))
if matches:
    print(max(matches))
PY
)"
    fi
    detail="$(cat "$err_file" 2>/dev/null || true)"
    rm -f "$tmp_json" "$err_file"
    if [ -z "$tag" ]; then
        echo "Error: unable to determine latest upstream Dafny nightly identifier. ${detail}" >&2
        exit 1
    fi
    printf '%s\n' "$tag"
}

resolve_ref_to_sha() {
    local spec="$1" short_sha="" full_sha=""
    if short_sha="$(nightly_short_sha "$spec")"; then
        full_sha="$(git ls-remote "$upstream_repo" refs/tags/nightly refs/heads/master 2>/dev/null \
            | awk -v pfx="$short_sha" 'index($1, pfx) == 1 { print $1; exit }' || true)"
        if [[ "$full_sha" =~ ^[0-9a-f]{40}$ ]] && [[ "$full_sha" == "$short_sha"* ]]; then
            printf '%s\n' "$full_sha"
            return 0
        fi
        local api_url="https://api.github.com/repos/dafny-lang/dafny/commits/$short_sha"
        local err_file detail="" json
        err_file="$(mktemp "${TMPDIR:-/tmp}/bayleaf-sha-err.XXXXXX")"
        if json="$(curl_gh "$api_url" 2>"$err_file")"; then
            full_sha="$(python3 -c 'import json,sys; print(json.load(sys.stdin).get("sha",""))' <<<"$json" 2>>"$err_file" || true)"
        fi
        detail="$(cat "$err_file" 2>/dev/null || true)"
        rm -f "$err_file"
        if ! [[ "$full_sha" =~ ^[0-9a-f]{40}$ ]] || [[ "$full_sha" != "$short_sha"* ]]; then
            echo "Error: unable to resolve valid full commit SHA for '$spec'. ${detail}" >&2
            return 1
        fi
        printf '%s\n' "$full_sha"
        return 0
    fi
    printf '%s\n' "$spec"
}

fetch_into_ref() {
    local repo_dir="$1" spec="$2" dest_ref="$3"
    if is_nightly_id "$spec"; then
        local full_sha
        full_sha="$(resolve_ref_to_sha "$spec")"
        git -C "$repo_dir" fetch -q --filter=blob:none origin "$full_sha:$dest_ref"
    else
        git -C "$repo_dir" fetch -q --filter=blob:none origin "refs/tags/$spec:$dest_ref" 2>/dev/null \
            || git -C "$repo_dir" fetch -q --filter=blob:none origin "$spec:$dest_ref"
    fi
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
    latest="$(fetch_latest_nightly)"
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

cmd_check_docs() {
    if [ "$#" -gt 0 ]; then
        echo "Unknown option for --check-docs: $1" >&2
        usage
        exit 1
    fi

    local pinned expected_compat="" driver_src="$repo_root/crates/bayleaf-driver/src/lib.rs"
    pinned="$(pinned_tag)"
    if [ -f "$driver_src" ]; then
        expected_compat="$(python3 - "$driver_src" <<'PY'
import pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
m = re.search(r'const DAFNY_COMPAT_VERSION: &str = "([^"]+)";', text)
if m:
    print(m.group(1))
PY
)"
    fi

    python3 - "$repo_root" "$pinned" "$expected_compat" <<'PY'
import pathlib, re, sys

repo_root = pathlib.Path(sys.argv[1])
pinned = sys.argv[2]
expected_compat = sys.argv[3]
nightly_re = re.compile(r"nightly-\d{4}-\d{2}-\d{2}-[0-9a-f]{7,40}")
compat_re = re.compile(r"\d+\.\d+\.\d+\+[0-9a-f]{7,40}")

m_pinned = re.fullmatch(r"nightly-\d{4}-\d{2}-\d{2}-([0-9a-f]{7,40})", pinned)
pinned_sha = m_pinned.group(1) if m_pinned else ""

docs = ["README.md", "AGENTS.md", "docs/upstream-sync.md"]
errors = []

for rel in docs:
    path = repo_root / rel
    if not path.is_file():
        errors.append(f"{rel}: missing file")
        continue
    text = path.read_text(encoding="utf-8")
    for lineno, line in enumerate(text.splitlines(), start=1):
        for match in nightly_re.finditer(line):
            found = match.group(0)
            if found != pinned:
                errors.append(f"{rel}:{lineno}: found '{found}', expected '{pinned}'")
        for match in compat_re.finditer(line):
            found = match.group(0)
            if expected_compat:
                if found != expected_compat:
                    errors.append(f"{rel}:{lineno}: found '{found}', expected '{expected_compat}'")
            elif pinned_sha:
                found_sha = found.split("+", 1)[1]
                if found_sha != pinned_sha:
                    errors.append(f"{rel}:{lineno}: found '{found}', expected short SHA '+{pinned_sha}'")
            else:
                errors.append(f"{rel}:{lineno}: found nightly compat version '{found}', but .dafny-version is '{pinned}'")

if errors:
    for err in errors:
        print(f"Error: {err}", file=sys.stderr)
    raise SystemExit(1)

print(f"Docs match .dafny-version ({pinned}" + (f" / {expected_compat}" if expected_compat else "") + ").")
PY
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
    if [ -z "$target" ] || [ "$target" = "latest" ] || [ "$target" = "nightly" ]; then
        target="$(fetch_latest_nightly)"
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
        trap "rm -rf '$staging'" EXIT RETURN

        git init -q "$staging/repo"
        git -C "$staging/repo" remote add origin "$upstream_repo"
        fetch_into_ref "$staging/repo" "$pinned" "refs/bayleaf/pinned"
        fetch_into_ref "$staging/repo" "$target" "refs/bayleaf/target"

        local commits_file="$staging/commits.txt"
        local files_file="$staging/files.txt"
        local prelude_file="$staging/prelude.diff"
        git -C "$staging/repo" log --oneline "refs/bayleaf/pinned..refs/bayleaf/target" > "$commits_file"
        git -C "$staging/repo" diff --name-status "refs/bayleaf/pinned..refs/bayleaf/target" > "$files_file"
        git -C "$staging/repo" diff "refs/bayleaf/pinned..refs/bayleaf/target" -- Source/DafnyCore/DafnyPrelude.bpl > "$prelude_file" || true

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
        echo "Error: --apply requires <version|nightly|latest>" >&2
        usage
        exit 1
    fi

    local target is_nightly=0 short_sha="" raw_ref="" bare=""
    if [ "$requested" = "latest" ] || [ "$requested" = "nightly" ]; then
        target="$(fetch_latest_nightly)"
    else
        target="$(normalize_tag "$requested")"
    fi

    if is_nightly_id "$target"; then
        is_nightly=1
        short_sha="$(nightly_short_sha "$target")"
        raw_ref="$(resolve_ref_to_sha "$target")"
    else
        bare="${target#v}"
        if ! [[ "$bare" =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]]; then
            echo "Error: expected nightly-YYYY-MM-DD-<sha>, vX.Y.Z, X.Y.Z, nightly, or latest; got '$target'" >&2
            exit 1
        fi
        raw_ref="$target"
    fi

    echo "Applying upstream Dafny $target..."

    # Every step that can fail works in the staging directory or in the gitignored .dafny-tests/,
    # so a failure leaves the tracked files, and first of all .dafny-version, as they were.
    apply_staging="$(mktemp -d "${TMPDIR:-/tmp}/bayleaf-upstream-sync.XXXXXX")"
    trap 'rm -rf "$apply_staging"' EXIT

    local prelude_url="https://raw.githubusercontent.com/dafny-lang/dafny/$raw_ref/Source/DafnyCore/DafnyPrelude.bpl"
    echo "Fetching $prelude_url..."
    curl_https "$prelude_url" -o "$apply_staging/DafnyPrelude.bpl"
    require_non_empty "$apply_staging/DafnyPrelude.bpl"

    local archive doo_archives=() compat_ver="" bundled_ver=""
    if [ "$skip_doo" -eq 0 ]; then
        doo_archives=(DafnyStandardLibraries.doo DafnyStandardLibraries-notarget.doo)
        local rel_api asset_prefix asset_line asset_url asset_sha256
        if [ "$is_nightly" -eq 1 ]; then
            rel_api="$nightly_api"
            asset_prefix="dafny-${target}-"
        else
            rel_api="https://api.github.com/repos/dafny-lang/dafny/releases/tags/$target"
            asset_prefix="dafny-${bare}-"
        fi
        echo "Querying release assets at $rel_api..."
        local rel_json_file="$apply_staging/release.json"
        curl_gh "$rel_api" -o "$rel_json_file"
        asset_line="$(python3 - "$rel_json_file" "$asset_prefix" <<'PY'
import json, sys
with open(sys.argv[1], "r", encoding="utf-8") as fh:
    assets = json.load(fh).get("assets", [])
prefix = sys.argv[2]
chosen = None
for a in assets:
    name = a.get("name", "")
    if name.startswith(prefix) and name.endswith(".zip"):
        if name.endswith("-x64-ubuntu-22.04.zip"):
            chosen = a
            break
        if chosen is None:
            chosen = a
if chosen is not None:
    url = chosen.get("browser_download_url", "")
    digest = chosen.get("digest") or ""
    sha = digest[len("sha256:"):].lower() if digest.startswith("sha256:") else ""
    print(f"{url}\t{sha}")
PY
)"
        IFS=$'\t' read -r asset_url asset_sha256 <<< "$asset_line"
        if [ -z "$asset_url" ]; then
            echo "Error: no release zip found matching ${asset_prefix}*.zip for $target" >&2
            exit 1
        fi
        if [[ "$asset_url" != "https://github.com/dafny-lang/dafny/releases/download/"* ]]; then
            echo "Error: unexpected release asset URL '$asset_url'" >&2
            exit 1
        fi
        echo "Downloading $asset_url..."
        curl_https "$asset_url" -o "$apply_staging/dafny.zip"
        if [ -n "$asset_sha256" ]; then
            python3 - "$apply_staging/dafny.zip" "$asset_sha256" <<'PY'
import hashlib, sys
path, expected = sys.argv[1:3]
h = hashlib.sha256()
with open(path, "rb") as fh:
    for chunk in iter(lambda: fh.read(1 << 20), b""):
        h.update(chunk)
got = h.hexdigest().lower()
if got != expected.lower():
    raise SystemExit(f"Error: SHA-256 mismatch for {path}: expected {expected}, got {got}")
PY
        fi
        python3 - "$apply_staging/dafny.zip" "$apply_staging" "${doo_archives[@]}" <<'PY'
import os, pathlib, stat, sys, zipfile
zip_path, staging = sys.argv[1], pathlib.Path(sys.argv[2])
wanted = set(sys.argv[3:])
found = set()
with zipfile.ZipFile(zip_path) as zf:
    for info in zf.infolist():
        mode = (info.external_attr >> 16) & 0o170000
        if mode == stat.S_IFLNK:
            raise SystemExit(f"Error: refusing symlink entry '{info.filename}' in archive")
        base = pathlib.PurePosixPath(info.filename).name
        if base in wanted and not info.is_dir():
            if os.path.isabs(info.filename) or ".." in pathlib.PurePosixPath(info.filename).parts:
                raise SystemExit(f"Error: unsafe archive member path '{info.filename}'")
            (staging / base).write_bytes(zf.read(info))
            found.add(base)
missing = sorted(wanted - found)
if missing:
    raise SystemExit(f"Error: missing stdlib archive(s) in zip: {', '.join(missing)}")
PY
        for archive in "${doo_archives[@]}"; do
            require_non_empty "$apply_staging/$archive"
        done

        if [ "$is_nightly" -eq 1 ]; then
            bundled_ver="$(python3 - "$apply_staging/DafnyStandardLibraries.doo" <<'PY'
import re, sys, zipfile
with zipfile.ZipFile(sys.argv[1]) as zf:
    text = zf.read("manifest.toml").decode("utf-8")
m = re.search(r'(?m)^dafny_version\s*=\s*"([^"]+)"', text)
if not m:
    raise SystemExit("Error: dafny_version not found in DafnyStandardLibraries.doo manifest.toml")
ver = m.group(1)
if not re.fullmatch(r"\d+\.\d+\.\d+(?:\.\d+)?", ver):
    raise SystemExit(f"Error: invalid dafny_version '{ver}'")
print(ver)
PY
)"
            local prefix
            prefix="$(python3 - "$bundled_ver" <<'PY'
import re, sys
parts = sys.argv[1].split(".")
if len(parts) < 3:
    raise SystemExit(f"Error: unexpected dafny_version '{sys.argv[1]}'")
prefix = ".".join(parts[:3])
if not re.fullmatch(r"\d+\.\d+\.\d+", prefix):
    raise SystemExit(f"Error: invalid version prefix '{prefix}'")
print(prefix)
PY
)"
            compat_ver="${prefix}+${short_sha}"
        else
            compat_ver="$bare"
            bundled_ver="${bare}.0"
        fi
    else
        if [ "$is_nightly" -eq 1 ]; then
            local props_url="https://raw.githubusercontent.com/dafny-lang/dafny/$raw_ref/Source/Directory.Build.props"
            echo "Fetching $props_url..."
            curl_https "$props_url" -o "$apply_staging/Directory.Build.props"
            require_non_empty "$apply_staging/Directory.Build.props"
            local prefix
            prefix="$(python3 - "$apply_staging/Directory.Build.props" <<'PY'
import pathlib, re, sys
text = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
m = re.search(r"<VersionPrefix>([^<]+)</VersionPrefix>", text)
if not m:
    raise SystemExit("Error: <VersionPrefix> not found in Source/Directory.Build.props")
prefix = m.group(1).strip()
if not re.fullmatch(r"\d+\.\d+\.\d+", prefix):
    raise SystemExit(f"Error: invalid <VersionPrefix> '{prefix}'")
print(prefix)
PY
)"
            compat_ver="${prefix}+${short_sha}"
            bundled_ver="${prefix}.0"
        else
            compat_ver="$bare"
            bundled_ver="${bare}.0"
        fi
    fi

    local driver_src="$repo_root/crates/bayleaf-driver/src/lib.rs"
    local doo_src="$repo_root/crates/bayleaf-syntax/src/doo.rs"
    local doc_paths=("README.md" "AGENTS.md" "docs/upstream-sync.md")
    local doc_staged=("doc_README.md" "doc_AGENTS.md" "doc_upstream_sync.md")
    python3 - "$compat_ver" "$bundled_ver" "$driver_src" "$doo_src" "$apply_staging" "$is_nightly" "$target" "$repo_root" <<'PY'
import pathlib, re, sys
compat_ver, bundled_ver, driver_p, doo_p, staging, is_nightly, target, repo_root = sys.argv[1:9]
staging_p = pathlib.Path(staging)
repo_p = pathlib.Path(repo_root)
if not re.fullmatch(r"\d+\.\d+\.\d+(?:\+[0-9a-f]{7,40})?", compat_ver):
    raise SystemExit(f"invalid DAFNY_COMPAT_VERSION: {compat_ver}")
if not re.fullmatch(r"\d+\.\d+\.\d+(?:\.\d+)?", bundled_ver):
    raise SystemExit(f"invalid BUNDLED_DAFNY_VERSION: {bundled_ver}")

def bump(source_p, decl, value, staged_name):
    source, count = re.subn(
        rf'({decl}: &str = ")[^"]+(";)',
        lambda m: f"{m.group(1)}{value}{m.group(2)}",
        pathlib.Path(source_p).read_text(encoding="utf-8"),
    )
    if count != 1:
        raise SystemExit(f"failed to update {decl.split()[-1]}")
    (staging_p / staged_name).write_text(source, encoding="utf-8")

bump(driver_p, "const DAFNY_COMPAT_VERSION", compat_ver, "driver_lib.rs")
bump(doo_p, "pub const BUNDLED_DAFNY_VERSION", bundled_ver, "doo.rs")

if is_nightly == "1":
    nightly_re = re.compile(r"nightly-\d{4}-\d{2}-\d{2}-[0-9a-f]{7,40}")
    compat_re = re.compile(r"\d+\.\d+\.\d+\+[0-9a-f]{7,40}")
    docs = [
        ("README.md", "doc_README.md"),
        ("AGENTS.md", "doc_AGENTS.md"),
        ("docs/upstream-sync.md", "doc_upstream_sync.md"),
    ]
    for rel, staged_name in docs:
        doc_p = repo_p / rel
        if not doc_p.is_file():
            raise SystemExit(f"Error: missing doc file {rel}")
        text = doc_p.read_text(encoding="utf-8")
        text, n_count = nightly_re.subn(target, text)
        if n_count < 1:
            raise SystemExit(f"Error: no nightly identifier found in {rel}")
        text, _ = compat_re.subn(compat_ver, text)
        (staging_p / staged_name).write_text(text, encoding="utf-8")
PY

    "$repo_root/scripts/setup_dafny_tests.sh" "$target"

    cat "$apply_staging/DafnyPrelude.bpl" > "$repo_root/crates/bayleaf-boogie/assets/DafnyPrelude.bpl"
    for archive in ${doo_archives[@]+"${doo_archives[@]}"}; do
        cat "$apply_staging/$archive" > "$repo_root/crates/bayleaf-syntax/assets/$archive"
    done
    cat "$apply_staging/driver_lib.rs" > "$driver_src"
    cat "$apply_staging/doo.rs" > "$doo_src"
    if [ "$is_nightly" -eq 1 ]; then
        local idx
        for idx in "${!doc_paths[@]}"; do
            cat "$apply_staging/${doc_staged[$idx]}" > "$repo_root/${doc_paths[$idx]}"
        done
    fi
    printf '%s\n' "$target" > "$version_file"

    echo "Updated workspace assets and version constants to $target ($compat_ver / $bundled_ver)."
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
        echo "  just setup-dafny"
        echo "  just upstream-diff $target"
        echo "  just parity"
    fi
}

if [ "$#" -lt 1 ]; then
    usage
    exit 1
fi

case "$1" in
    --check) shift; cmd_check "$@" ;;
    --check-docs) shift; cmd_check_docs "$@" ;;
    --diff) shift; cmd_diff "$@" ;;
    --apply) shift; cmd_apply "$@" ;;
    -h|--help) usage ;;
    *) echo "Unknown command: $1" >&2; usage; exit 1 ;;
esac
