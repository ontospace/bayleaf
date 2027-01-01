#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
sources_file="${1:-${repo_root}/tools/compat-harness/corpus/sources.tsv}"
dest_dir="${2:-${repo_root}/.dafny-corpus}"

if [ ! -f "$sources_file" ]; then
  echo "Error: sources manifest not found: $sources_file" >&2
  exit 1
fi

mkdir -p "$dest_dir"

while IFS=$'\t' read -r name url sha extra || [ -n "${name:-}" ]; do
  # Skip empty lines and comments.
  case "${name:-}" in
    ""|\#*) continue ;;
  esac
  if [ -n "${extra:-}" ] || [ -z "${url:-}" ] || [ -z "${sha:-}" ]; then
    echo "Error: malformed line in $sources_file for '$name'" >&2
    exit 1
  fi
  if ! [[ "$sha" =~ ^[0-9a-f]{40}$ ]]; then
    echo "Error: expected 40-char lowercase hex SHA for '$name', got '$sha'" >&2
    exit 1
  fi

  target="${dest_dir}/${name}"
  if [ -d "${target}/.git" ]; then
    current="$(git -C "$target" rev-parse HEAD 2>/dev/null || true)"
    if [ "$current" = "$sha" ]; then
      echo "ok: ${name} already at ${sha}"
      continue
    fi
    echo "updating: ${name} (${current:-unknown} -> ${sha})"
    current_origin="$(git -C "$target" remote get-url origin 2>/dev/null || true)"
    if [ -z "$current_origin" ]; then
      git -C "$target" remote add origin "$url"
    elif [ "$current_origin" != "$url" ]; then
      git -C "$target" remote set-url origin "$url"
    fi
  else
    echo "cloning: ${name} at ${sha}"
    mkdir -p "$target"
    git -C "$target" init -q
    git -C "$target" remote add origin "$url"
  fi

  if ! git -C "$target" fetch --depth 1 origin "$sha" 2>/dev/null; then
    git -C "$target" fetch origin
  fi
  git -C "$target" checkout -q --detach "$sha"

  actual="$(git -C "$target" rev-parse HEAD)"
  if [ "$actual" != "$sha" ]; then
    echo "Error: ${name} ended up at ${actual}, expected ${sha}" >&2
    exit 1
  fi
  echo "ready: ${name} at ${actual}"
done < "$sources_file"
