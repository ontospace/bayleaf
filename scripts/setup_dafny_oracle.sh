#!/usr/bin/env bash
set -euo pipefail

# Download and extract the upstream Dafny binary pinned in .dafny-version into .dafny-bin/.
#
# Usage: scripts/setup_dafny_oracle.sh [--github-path] [version]
#   A version argument overrides .dafny-version.

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
github_path=0
version=""

while [ "$#" -gt 0 ]; do
    case "$1" in
        --github-path) github_path=1 ;;
        -h|--help)
            echo "Usage: scripts/setup_dafny_oracle.sh [--github-path] [version]"
            exit 0
            ;;
        -*)
            echo "Unknown option: $1" >&2
            exit 1
            ;;
        *)
            if [ -n "$version" ]; then
                echo "Error: unexpected extra argument '$1'" >&2
                exit 1
            fi
            version="$1"
            ;;
    esac
    shift
done

if [ -z "$version" ]; then
    version="$(tr -d '[:space:]' < "$repo_root/.dafny-version")"
fi
if [ -z "$version" ]; then
    echo "Error: .dafny-version is empty." >&2
    exit 1
fi

target_dir="$repo_root/.dafny-bin"
version_stamp="$target_dir/.version"
bin_dir="$target_dir/dafny"

emit_path_hint() {
    if [ "$github_path" -eq 1 ] && [ -n "${GITHUB_PATH:-}" ]; then
        printf '%s\n' "$bin_dir" >> "$GITHUB_PATH"
    fi
    echo "To use this Dafny oracle on PATH: export PATH=\"$bin_dir:\$PATH\""
}

if [ -f "$version_stamp" ] && [ -x "$bin_dir/dafny" ]; then
    installed_version="$(tr -d '[:space:]' < "$version_stamp")"
    if [ "$installed_version" = "$version" ]; then
        echo "Dafny oracle $version already installed at $bin_dir/dafny."
        emit_path_hint
        exit 0
    fi
fi

os="$(uname -s)"
arch="$(uname -m)"
is_nightly=0
if [[ "$version" =~ ^nightly-[0-9]{4}-[0-9]{2}-[0-9]{2}-[0-9a-f]{7,40}$ ]]; then
    is_nightly=1
fi

# Check whether a non-nightly release tag is older than 4.11.1 (which used macos-13 assets).
use_macos_13=0
if [ "$is_nightly" -eq 0 ]; then
    bare_check="${version#v}"
    if [[ "$bare_check" =~ ^([0-9]+)\.([0-9]+)\.([0-9]+)$ ]]; then
        major="${BASH_REMATCH[1]}"
        minor="${BASH_REMATCH[2]}"
        patch="${BASH_REMATCH[3]}"
        if [ "$major" -lt 4 ] || { [ "$major" -eq 4 ] && [ "$minor" -lt 11 ]; } || { [ "$major" -eq 4 ] && [ "$minor" -eq 11 ] && [ "$patch" -lt 1 ]; }; then
            use_macos_13=1
        fi
    else
        echo "Error: expected nightly-YYYY-MM-DD-<sha>, vX.Y.Z, or X.Y.Z; got '$version'" >&2
        exit 1
    fi
fi

platform=""
case "$os:$arch" in
    Linux:x86_64)
        platform="x64-ubuntu-22.04"
        ;;
    Darwin:arm64)
        if [ "$use_macos_13" -eq 1 ]; then
            platform="arm64-macos-13"
        else
            platform="arm64-macos-14"
        fi
        ;;
    Darwin:x86_64)
        if [ "$use_macos_13" -eq 1 ]; then
            platform="x64-macos-13"
        else
            platform="x64-macos-14"
        fi
        ;;
    *)
        echo "Error: unsupported platform '$os/$arch' for prebuilt Dafny oracle." >&2
        exit 1
        ;;
esac

if [ "$is_nightly" -eq 1 ]; then
    asset_name="dafny-${version}-${platform}.zip"
    rel_api="https://api.github.com/repos/dafny-lang/dafny/releases/tags/nightly"
    download_url="https://github.com/dafny-lang/dafny/releases/download/nightly/${asset_name}"
else
    bare="${version#v}"
    asset_name="dafny-${bare}-${platform}.zip"
    rel_api="https://api.github.com/repos/dafny-lang/dafny/releases/tags/v${bare}"
    download_url="https://github.com/dafny-lang/dafny/releases/download/v${bare}/${asset_name}"
fi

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

staging_dir="$(mktemp -d "${repo_root}/.dafny-bin.staging.XXXXXX")"
old_dir=""
cleanup() {
    if [ -n "$old_dir" ] && [ -e "$old_dir" ]; then
        if [ ! -e "$target_dir" ]; then
            mv "$old_dir" "$target_dir"
        else
            rm -rf "$old_dir"
        fi
    fi
    rm -rf "$staging_dir"
}
trap cleanup EXIT

expected_sha256="${DAFNY_ORACLE_SHA256:-}"
if [ -z "$expected_sha256" ]; then
    if curl_gh "$rel_api" -o "$staging_dir/release.json" 2>/dev/null; then
        expected_sha256="$(python3 - "$staging_dir/release.json" "$asset_name" <<'PY'
import json, sys
data = json.load(open(sys.argv[1], "r", encoding="utf-8"))
for a in data.get("assets", []) or []:
    if a.get("name") == sys.argv[2]:
        d = a.get("digest") or ""
        if d.startswith("sha256:"):
            print(d[len("sha256:"):].lower())
        break
PY
)"
    fi
    rm -f "$staging_dir/release.json"
fi

echo "Downloading Dafny oracle $version from $download_url..."
curl_https "$download_url" -o "$staging_dir/dafny.zip"

if [ -n "$expected_sha256" ]; then
    python3 - "$staging_dir/dafny.zip" "$expected_sha256" <<'PY'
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

python3 - "$staging_dir/dafny.zip" "$staging_dir" <<'PY'
import os, pathlib, stat, sys, zipfile
zip_path, dest = sys.argv[1], pathlib.Path(sys.argv[2]).resolve()
with zipfile.ZipFile(zip_path) as zf:
    for info in zf.infolist():
        name = info.filename
        if os.path.isabs(name) or ".." in pathlib.PurePosixPath(name).parts:
            raise SystemExit(f"Error: unsafe archive member path '{name}'")
        mode = (info.external_attr >> 16) & 0o170000
        if mode == stat.S_IFLNK:
            raise SystemExit(f"Error: refusing symlink entry '{name}' in archive")
        target = (dest / name).resolve()
        if dest not in target.parents and target != dest:
            raise SystemExit(f"Error: archive member escapes destination: '{name}'")
    for info in zf.infolist():
        extracted = zf.extract(info, dest)
        perm = (info.external_attr >> 16) & 0o777
        if perm and not info.is_dir():
            os.chmod(extracted, perm)
PY
rm -f "$staging_dir/dafny.zip"

if [ ! -f "$staging_dir/dafny/dafny" ]; then
    echo "Error: extracted archive did not contain dafny/dafny." >&2
    exit 1
fi
chmod +x "$staging_dir/dafny/dafny"

if [ "$os" = "Darwin" ]; then
    /usr/bin/xattr -dr com.apple.quarantine "$staging_dir/dafny" >/dev/null 2>&1 || true
fi

printf '%s\n' "$version" > "$staging_dir/.version"

if [ -e "$target_dir" ]; then
    old_dir="${staging_dir}.old"
    mv "$target_dir" "$old_dir"
fi
if ! mv "$staging_dir" "$target_dir"; then
    exit 1
fi
if [ -n "$old_dir" ]; then
    rm -rf "$old_dir"
    old_dir=""
fi

echo "Dafny oracle $version installed at $bin_dir/dafny."
emit_path_hint
