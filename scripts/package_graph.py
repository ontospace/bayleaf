#!/usr/bin/env python3
"""Generate and verify the bayleaf package layer graph from code and manifests.

Pure Python 3.11+ stdlib only. Output is strictly deterministic (no timestamps,
sorted nodes and edges). Every edge is derived from Cargo metadata, standalone
manifests, and source imports; nothing is hardcoded.

Usage:
  python3 scripts/package_graph.py --write   # regenerate docs/architecture/package-graph.md
  python3 scripts/package_graph.py --check   # verify invariants and doc freshness (default)
"""

from __future__ import annotations

import argparse
import difflib
import json
import os
import posixpath
import re
import subprocess
import sys
import tomllib
from bisect import bisect_right
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RULES_PATH = ROOT / "layer-rules.json"
OUTPUT_PATH = ROOT / "docs" / "architecture" / "package-graph.md"

JS_EXTS = (".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs")
SKIP_DIRS = {"target", "node_modules", ".git", "dist", "build"}
TEST_DIR_RE = re.compile(
    r"(^|/)(tests?|__tests__|__mocks__|testdata|e2e|benches|examples)(/|$)",
    re.I,
)
TEST_FILE_RE = re.compile(r"(_test\.rs|^tests?\.rs)$")

JS_TOKEN_RE = re.compile(
    r"(?P<comment>//[^\n]*|/\*.*?\*/)"
    r'|(?P<str>"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'|`(?:\\.|[^`\\])*`)',
    re.S,
)
JS_IMPORT_PATTERNS = (
    re.compile(r'(?<![\w.$])(?:import|export)\b[^;"()=]*?\bfrom\s*"(\d+)"'),
    re.compile(r'(?<![\w.$])import\s*"(\d+)"'),
    re.compile(r'(?<![\w.$])(?:import|require)\s*\(\s*"(\d+)"\s*[,)]'),
)
CFG_TEST_RE = re.compile(r"#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]")


@dataclass(frozen=True)
class Package:
    path: str
    name: str
    lib_ident: str
    kind: str  # "rust" | "js"
    internal_deps: tuple[str, ...]  # sorted package paths


def to_rel(path: Path) -> str:
    return path.resolve().relative_to(ROOT.resolve()).as_posix()


def read_text(path: Path) -> str:
    return path.read_text(encoding="utf-8-sig")


def mask_rust(source: str) -> str:
    """Strip Rust comments and string/char literals, keeping line numbers."""
    out: list[str] = []
    i = 0
    n = len(source)
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        # Line comment
        if ch == "/" and nxt == "/":
            end = source.find("\n", i)
            if end == -1:
                out.append(" " * (n - i))
                break
            out.append(" " * (end - i))
            i = end
            continue
        # Nested block comment
        if ch == "/" and nxt == "*":
            depth = 1
            j = i + 2
            newlines = 0
            while j < n and depth > 0:
                c2 = source[j]
                n2 = source[j + 1] if j + 1 < n else ""
                if c2 == "/" and n2 == "*":
                    depth += 1
                    j += 2
                elif c2 == "*" and n2 == "/":
                    depth -= 1
                    j += 2
                else:
                    if c2 == "\n":
                        newlines += 1
                    j += 1
            out.append(" " + ("\n" * newlines))
            i = j
            continue
        # Raw string r#"..."# / br#"..."#
        if (ch == "r" or (ch == "b" and nxt == "r")) and i + 1 < n:
            j = i + (2 if ch == "b" else 1)
            hashes = 0
            while j < n and source[j] == "#":
                hashes += 1
                j += 1
            if j < n and source[j] == '"':
                closer = '"' + ("#" * hashes)
                end = source.find(closer, j + 1)
                if end == -1:
                    end = n
                else:
                    end += len(closer)
                newlines = source.count("\n", i, end)
                out.append('""' + ("\n" * newlines))
                i = end
                continue
        # Normal / byte string
        if ch == '"' or (ch == "b" and nxt == '"'):
            j = i + (2 if ch == "b" else 1)
            newlines = 0
            while j < n:
                cj = source[j]
                if cj == "\\" and j + 1 < n:
                    if source[j + 1] == "\n":
                        newlines += 1
                    j += 2
                    continue
                if cj == "\n":
                    newlines += 1
                if cj == '"':
                    j += 1
                    break
                j += 1
            out.append('""' + ("\n" * newlines))
            i = j
            continue
        # Char literal (avoid matching lifetimes like 'a)
        if ch == "'":
            if i + 2 < n and source[i + 1] != "\\" and source[i + 2] == "'":
                out.append("''")
                i += 3
                continue
            if i + 3 < n and source[i + 1] == "\\":
                end = source.find("'", i + 2)
                if end != -1 and end - i <= 10 and "\n" not in source[i:end]:
                    out.append("''")
                    i = end + 1
                    continue
        out.append(ch)
        i += 1
    return "".join(out)


def mask_js(source: str) -> tuple[str, list[str]]:
    strings: list[str] = []

    def replace(match: re.Match[str]) -> str:
        text = match.group(0)
        newlines = "\n" * text.count("\n")
        if match.lastgroup == "comment":
            return " " + newlines
        if text[0] == "`" and ("${" in text or newlines):
            return "`" + newlines + "`"
        strings.append(text[1:-1])
        return f'"{len(strings) - 1}"{newlines}'

    return JS_TOKEN_RE.sub(replace, source), strings


def strip_cfg_test_items(masked_rust: str) -> str:
    """Replace #[cfg(test)]-gated items with spaces/newlines, keeping line numbers."""
    chars = list(masked_rust)
    n = len(chars)
    pos = 0
    while True:
        match = CFG_TEST_RE.search(masked_rust, pos)
        if not match:
            break
        start = match.start()
        j = match.end()
        # Skip whitespace and additional attributes (#[...], #![...])
        while j < n:
            while j < n and masked_rust[j].isspace():
                j += 1
            if j < n and masked_rust[j] == "#":
                bracket = masked_rust.find("[", j)
                if bracket == -1:
                    break
                depth = 1
                k = bracket + 1
                while k < n and depth > 0:
                    if masked_rust[k] == "[":
                        depth += 1
                    elif masked_rust[k] == "]":
                        depth -= 1
                    k += 1
                j = k
                continue
            break
        # Find the item terminator: either '{ ... }' block or ';'
        end = j
        while end < n:
            c = masked_rust[end]
            if c == ";":
                end += 1
                break
            if c == "{":
                depth = 1
                end += 1
                while end < n and depth > 0:
                    if masked_rust[end] == "{":
                        depth += 1
                    elif masked_rust[end] == "}":
                        depth -= 1
                    end += 1
                break
            end += 1
        for idx in range(start, end):
            if chars[idx] != "\n":
                chars[idx] = " "
        pos = end
    return "".join(chars)


def expand_use(tree: str) -> list[str]:
    """Flatten `a::{b, c::{d, e}}` into a::b, a::c::d, a::c::e."""
    opened = tree.find("{")
    if opened < 0:
        cleaned = re.sub(r"\s+as\s+\w+", "", tree)
        cleaned = re.sub(r"\s", "", cleaned)
        return [cleaned] if cleaned else []
    close = tree.rfind("}")
    if close < opened:
        return []
    prefix, inner = tree[:opened], tree[opened + 1 : close]
    items: list[str] = []
    depth = 0
    start = 0
    for index, char in enumerate(inner + ","):
        if char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
        elif char == "," and depth == 0:
            items.append(inner[start:index])
            start = index + 1
    out: list[str] = []
    for item in items:
        if item.strip():
            out.extend(expand_use(prefix + item))
    return out


def tarjan_sccs(nodes: list[str], edges: dict[str, list[str]]) -> list[list[str]]:
    """Strongly connected components (iterative Tarjan), deterministically sorted."""
    index: dict[str, int] = {}
    low: dict[str, int] = {}
    stack: list[str] = []
    on_stack: set[str] = set()
    result: list[list[str]] = []

    for start in nodes:
        if start in index:
            continue
        work: list[tuple[str, int]] = [(start, 0)]
        index[start] = low[start] = len(index)
        stack.append(start)
        on_stack.add(start)
        while work:
            node, next_idx = work[-1]
            targets = edges.get(node, [])
            if next_idx < len(targets):
                work[-1] = (node, next_idx + 1)
                target = targets[next_idx]
                if target not in index:
                    index[target] = low[target] = len(index)
                    stack.append(target)
                    on_stack.add(target)
                    work.append((target, 0))
                elif target in on_stack:
                    low[node] = min(low[node], index[target])
            else:
                work.pop()
                if work:
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[node])
                if low[node] == index[node]:
                    group: list[str] = []
                    while True:
                        member = stack.pop()
                        on_stack.discard(member)
                        group.append(member)
                        if member == node:
                            break
                    result.append(sorted(group))
    return result


def discover_packages() -> tuple[dict[str, Package], dict[str, str]]:
    """Discover workspace crates, standalone fuzz crate, and npm package."""
    proc = subprocess.run(
        ["cargo", "metadata", "--no-deps", "--format-version", "1"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    meta = json.loads(proc.stdout)

    # First pass: collect all Rust package paths & names
    name_to_path: dict[str, str] = {}
    raw_rust: list[tuple[str, str, str, list[str]]] = []

    for pkg in sorted(meta["packages"], key=lambda p: p["manifest_path"]):
        manifest_path = Path(pkg["manifest_path"]).resolve()
        pkg_dir = to_rel(manifest_path.parent)
        name = pkg["name"]
        lib_name = name
        for target in pkg.get("targets", []):
            if "lib" in target.get("kind", []):
                lib_name = target["name"]
                break
        lib_ident = lib_name.replace("-", "_")
        name_to_path[name] = pkg_dir
        normal_deps: list[str] = []
        for dep in pkg.get("dependencies", []):
            if dep.get("kind") in (None, "normal") and dep.get("path"):
                normal_deps.append(dep["name"])
        raw_rust.append((pkg_dir, name, lib_ident, normal_deps))

    # Standalone fuzz/Cargo.toml
    fuzz_manifest = ROOT / "fuzz" / "Cargo.toml"
    if fuzz_manifest.is_file():
        fuzz_data = tomllib.loads(read_text(fuzz_manifest))
        fuzz_name = fuzz_data["package"]["name"]
        fuzz_dir = "fuzz"
        name_to_path[fuzz_name] = fuzz_dir
        fuzz_deps: list[str] = []
        for dep_name, dep_spec in sorted(fuzz_data.get("dependencies", {}).items()):
            if isinstance(dep_spec, dict) and "path" in dep_spec:
                pkg_name = dep_spec.get("package", dep_name)
                fuzz_deps.append(pkg_name)
        raw_rust.append((fuzz_dir, fuzz_name, fuzz_name.replace("-", "_"), fuzz_deps))

    packages: dict[str, Package] = {}
    ident_to_path: dict[str, str] = {}

    for pkg_dir, name, lib_ident, dep_names in raw_rust:
        resolved_deps = sorted(
            {name_to_path[d] for d in dep_names if d in name_to_path and name_to_path[d] != pkg_dir}
        )
        packages[pkg_dir] = Package(
            path=pkg_dir,
            name=name,
            lib_ident=lib_ident,
            kind="rust",
            internal_deps=tuple(resolved_deps),
        )
        ident_to_path[lib_ident] = pkg_dir

    # npm/bayleaf package
    npm_manifest = ROOT / "npm" / "bayleaf" / "package.json"
    if npm_manifest.is_file():
        npm_data = json.loads(read_text(npm_manifest))
        npm_name = npm_data.get("name", "npm/bayleaf")
        packages["npm/bayleaf"] = Package(
            path="npm/bayleaf",
            name=npm_name,
            lib_ident=npm_name,
            kind="js",
            internal_deps=(),
        )

    return packages, ident_to_path


def list_package_sources(pkg: Package) -> list[str]:
    """List non-test source files inside a package, sorted deterministically."""
    pkg_root = ROOT / pkg.path
    sources: list[str] = []
    if pkg.kind == "rust":
        scan_dirs = [pkg_root / "src"]
        if pkg.path == "fuzz":
            scan_dirs = [pkg_root / "fuzz_targets"]
        for base in scan_dirs:
            if not base.is_dir():
                continue
            for dirpath, dirnames, filenames in os.walk(base):
                dirnames[:] = sorted(
                    d for d in dirnames if d not in SKIP_DIRS and not d.startswith(".")
                )
                for fname in sorted(filenames):
                    if not fname.endswith(".rs"):
                        continue
                    rel = to_rel(Path(dirpath) / fname)
                    rel_in_pkg = rel[len(pkg.path) + 1 :]
                    rel_dir = posixpath.dirname(rel_in_pkg)
                    if TEST_DIR_RE.search(rel_dir) or TEST_FILE_RE.search(fname):
                        continue
                    sources.append(rel)
    else:
        wasm_dir = pkg_root / "wasm"
        if wasm_dir.is_dir():
            for dirpath, dirnames, filenames in os.walk(wasm_dir):
                dirnames[:] = sorted(
                    d
                    for d in dirnames
                    if d not in SKIP_DIRS and d != "pkg" and not d.startswith(".")
                )
                for fname in sorted(filenames):
                    if posixpath.splitext(fname)[1] in JS_EXTS:
                        sources.append(to_rel(Path(dirpath) / fname))
    return sorted(sources)


def scan_js_gaps(npm_sources: list[str], all_files: set[str]) -> list[str]:
    """Find unresolved relative JS/TS imports in npm/bayleaf/wasm/."""
    gaps: list[str] = []
    for rel in npm_sources:
        text, strings = mask_js(read_text(ROOT / rel))
        breaks = [m.start() for m in re.finditer("\n", text)]
        found: list[tuple[int, str]] = []
        for pattern in JS_IMPORT_PATTERNS:
            for match in pattern.finditer(text):
                spec = strings[int(match.group(1))].split("?")[0]
                if not spec.startswith("."):
                    continue
                line = bisect_right(breaks, match.start(1) - 1) + 1
                base = posixpath.normpath(posixpath.join(posixpath.dirname(rel), spec))
                candidates = [base] + [base + e for e in JS_EXTS]
                stem, ext = posixpath.splitext(base)
                if ext in (".js", ".jsx", ".mjs", ".cjs"):
                    candidates += [stem + e for e in JS_EXTS]
                candidates += [posixpath.join(base, "index" + e) for e in JS_EXTS]
                if not any(c in all_files for c in candidates):
                    found.append((line, spec))
        for line, spec in sorted(set(found)):
            gaps.append(f"{rel}:{line} -> {spec}")
    return sorted(set(gaps))


def collect_repo_files() -> set[str]:
    proc = subprocess.run(
        ["git", "-C", str(ROOT), "ls-files", "-coz", "--exclude-standard"],
        capture_output=True,
        check=True,
    )
    raw = os.fsdecode(proc.stdout).split("\0")
    return {p for p in raw if p and (ROOT / p).is_file()}


def rust_file_target(
    rel: str,
    crate_dir: str,
    spec: str,
    ident_to_path: dict[str, str],
    all_files: set[str],
) -> str | None:
    parts = [p for p in spec.split("::") if p]
    if not parts:
        return None
    src_root = posixpath.join(crate_dir, "src")
    own = rel[len(src_root) + 1 :] if rel.startswith(src_root + "/") else ""
    module = posixpath.splitext(own)[0].split("/") if own else []
    if module and (module[-1] == "mod" or own in ("lib.rs", "main.rs")):
        module.pop()
    if own.startswith("bin/") and parts[0] == "crate":
        return None

    def pick_file(base_src: str, mod_parts: list[str]) -> str | None:
        base = posixpath.join(base_src, *mod_parts) if mod_parts else base_src
        if not mod_parts:
            cands = [posixpath.join(base, "lib.rs"), posixpath.join(base, "main.rs")]
        else:
            cands = [base + ".rs", posixpath.join(base, "mod.rs")]
        for cand in cands:
            if cand in all_files:
                return cand
        return None

    if parts[0] in ("self", "super"):
        while parts and parts[0] in ("self", "super"):
            if parts.pop(0) == "super" and module:
                module.pop()
        parts = module + parts
    elif parts[0] == "crate":
        parts = parts[1:]
    elif pick_file(src_root, module + parts[:1]):
        parts = module + parts
    elif parts[0] in ident_to_path:
        src_root = posixpath.join(ident_to_path[parts[0]], "src")
        parts = parts[1:]
    else:
        return None

    for length in range(len(parts), -1, -1):
        hit = pick_file(src_root, parts[:length])
        if hit:
            return hit
    return None


def analyze_rust_dir_cycles_and_refs(
    packages: dict[str, Package],
    pkg_sources: dict[str, list[str]],
    ident_to_path: dict[str, str],
    all_files: set[str],
) -> tuple[list[tuple[list[str], list[tuple[str, str, str]]]], dict[str, set[str]]]:
    """Check directory-level import cycles and collect referenced crate idents per package."""
    all_rust_sources = [rel for pkg in packages.values() if pkg.kind == "rust" for rel in pkg_sources[pkg.path]]
    source_dirs = {posixpath.dirname(rel) for rel in all_rust_sources}

    def dir_node(rel: str) -> str:
        stem = posixpath.splitext(rel)[0]
        if rel.endswith(".rs") and stem in source_dirs:
            return stem
        return posixpath.dirname(rel)

    dir_nodes = sorted({dir_node(rel) for rel in all_rust_sources})
    dir_witnesses: dict[tuple[str, str], set[tuple[str, int, str]]] = defaultdict(set)
    pkg_referenced_idents: dict[str, set[str]] = defaultdict(set)

    known_idents = set(ident_to_path.keys())
    heads = "|".join(["crate", "self", "super", *sorted(map(re.escape, known_idents))])
    inline_re = re.compile(rf"(?<![\w:])(?:{heads})(?:\s*::\s*\w+)+")
    ident_ref_re = re.compile(
        rf"\b(?:use|extern\s+crate)\s+({'|'.join(sorted(map(re.escape, known_idents)))})\b"
        rf"|\b({'|'.join(sorted(map(re.escape, known_idents)))})\s*::"
    )
    use_stmt_re = re.compile(r"\buse\s+([^;]+);")

    for pkg in sorted(packages.values(), key=lambda p: p.path):
        if pkg.kind != "rust":
            continue
        for rel in pkg_sources[pkg.path]:
            raw = read_text(ROOT / rel)
            masked = mask_rust(raw)
            prod = strip_cfg_test_items(masked)

            # Collect crate references for unused-dependency check (production code only)
            for m in ident_ref_re.finditer(prod):
                ident = m.group(1) or m.group(2)
                if ident:
                    pkg_referenced_idents[pkg.path].add(ident)

            # Collect directory-level imports (production code only)
            breaks = [m.start() for m in re.finditer("\n", prod)]
            found: list[tuple[int, str]] = []
            for use in use_stmt_re.finditer(prod):
                for tree in expand_use(use.group(1)):
                    found.append((use.start(), tree))
            body = use_stmt_re.sub(lambda m: re.sub(r"\S", " ", m.group(0)), prod)
            for match in inline_re.finditer(body):
                found.append((match.start(), re.sub(r"\s", "", match.group(0))))

            src_dir = dir_node(rel)
            for offset, spec in found:
                target = rust_file_target(rel, pkg.path, spec, ident_to_path, all_files)
                if target is None or target not in all_rust_sources:
                    continue
                dst_dir = dir_node(target)
                if dst_dir != src_dir:
                    line = bisect_right(breaks, offset - 1) + 1
                    dir_witnesses[(src_dir, dst_dir)].add((rel, line, spec))

    adj: dict[str, list[str]] = {n: [] for n in dir_nodes}
    for src, dst in sorted(dir_witnesses):
        adj[src].append(dst)

    cycles: list[tuple[list[str], list[tuple[str, str, str]]]] = []
    for scc in sorted(g for g in tarjan_sccs(dir_nodes, adj) if len(g) > 1):
        scc_set = set(scc)
        inner: list[tuple[str, str, str]] = []
        for s in scc:
            for d in adj[s]:
                if d in scc_set:
                    w_rel, w_line, w_spec = sorted(dir_witnesses[(s, d)])[0]
                    inner.append((s, d, f"{w_rel}:{w_line} ({w_spec})"))
        cycles.append((scc, inner))

    return cycles, pkg_referenced_idents


def transitive_reach(start: str, packages: dict[str, Package]) -> set[str]:
    seen: set[str] = set()
    queue: deque[str] = deque(packages[start].internal_deps)
    while queue:
        cur = queue.popleft()
        if cur in seen or cur == start:
            continue
        seen.add(cur)
        if cur in packages:
            queue.extend(packages[cur].internal_deps)
    return seen


def load_rules() -> tuple[list[dict[str, object]], dict[str, list[str]]]:
    data = json.loads(read_text(RULES_PATH))
    layers = data["layers"]
    forbidden = data.get("forbiddenTransitive", {})
    return layers, forbidden


def render_markdown(
    packages: dict[str, Package],
    layers: list[dict[str, object]],
    pkg_layer: dict[str, tuple[int, str]],
    pkg_sources: dict[str, list[str]],
    pkg_lines: dict[str, int],
    gaps: list[str],
    dir_cycles_count: int,
    unused_deps_count: int,
    inversions_count: int,
    unassigned_count: int,
    manifest_cycles_count: int,
) -> str:
    num_layers = len(layers)
    edges = sorted(
        (src, dst)
        for src in sorted(packages)
        for dst in packages[src].internal_deps
    )
    fan_in = Counter(dst for _, dst in edges)
    fan_out = Counter(src for src, _ in edges)

    lines: list[str] = [
        "# Package Layer Graph",
        "",
        "<!-- Auto-generated by scripts/package_graph.py from code and manifests. Do not edit by hand. -->",
        "",
        "Generated from `cargo metadata`, `fuzz/Cargo.toml`, `npm/bayleaf/package.json`,",
        "`layer-rules.json`, and source imports by `python3 scripts/package_graph.py --write`",
        "(`just graph`). Checked by `just graph-check` and CI.",
        "",
        "## Summary",
        "",
        "| Metric | Value |",
        "| --- | ---: |",
        f"| packages | {len(packages)} |",
        f"| edges | {len(edges)} |",
        f"| cycles | {manifest_cycles_count} |",
        f"| inversions | {inversions_count} |",
        f"| unassigned | {unassigned_count} |",
        f"| dir_cycles | {dir_cycles_count} |",
        f"| unused_deps | {unused_deps_count} |",
        "",
        "## Layers",
        "",
        "Edges must point strictly downward (`rank(consumer) > rank(provider)`).",
        "",
        "| Rank | Layer | Packages |",
        "| --- | --- | --- |",
    ]

    for idx, layer in enumerate(layers):
        rank = num_layers - 1 - idx
        name = str(layer["name"])
        pkgs = sorted(p for p, (r, _) in pkg_layer.items() if r == rank)
        pkg_text = ", ".join(f"`{p}`" for p in pkgs)
        lines.append(f"| L{rank} | `{name}` | {pkg_text} |")

    lines.extend(["", "## Dependency Graph", "", "```mermaid", "flowchart TD"])

    def node_id(pkg_path: str) -> str:
        return re.sub(r"[^a-zA-Z0-9_]", "_", pkg_path)

    for idx, layer in enumerate(layers):
        rank = num_layers - 1 - idx
        name = str(layer["name"])
        pkgs = sorted(p for p, (r, _) in pkg_layer.items() if r == rank)
        lines.append(f'    subgraph L{rank}["L{rank} {name}"]')
        for p in pkgs:
            label = p.removeprefix("crates/")
            lines.append(f'        {node_id(p)}["{label}"]')
        lines.append("    end")

    for src, dst in edges:
        lines.append(f"    {node_id(src)} --> {node_id(dst)}")

    lines.extend(
        [
            "```",
            "",
            "## Package Inventory",
            "",
            "| Package | Layer | Files | Lines | In | Out | Internal Deps |",
            "| --- | --- | ---: | ---: | ---: | ---: | --- |",
        ]
    )

    for p in sorted(packages, key=lambda x: (-pkg_layer[x][0], x)):
        rank, layer_name = pkg_layer[p]
        deps = packages[p].internal_deps
        deps_text = ", ".join(f"`{d.removeprefix('crates/')}`" for d in deps) if deps else "—"
        lines.append(
            f"| `{p}` | L{rank} `{layer_name}` | {len(pkg_sources[p])} | {pkg_lines[p]} "
            f"| {fan_in[p]} | {fan_out[p]} | {deps_text} |"
        )

    lines.extend(["", "## Documented Gaps", ""])
    if gaps:
        lines.append("Unresolved relative JS/TS imports discovered during scan:")
        lines.append("")
        for gap in gaps:
            lines.append(f"- `{gap}`")
    else:
        lines.append("None.")

    lines.extend(
        [
            "",
            "## Regeneration",
            "",
            "```sh",
            "just graph",
            "# or directly:",
            "python3 scripts/package_graph.py --write",
            "```",
            "",
        ]
    )

    return "\n".join(lines)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="regenerate docs/architecture/package-graph.md")
    mode.add_argument("--check", action="store_true", help="validate invariants and doc freshness")
    args = parser.parse_args(argv)

    packages, ident_to_path = discover_packages()
    layers, forbidden_transitive = load_rules()
    all_files = collect_repo_files()
    num_layers = len(layers)

    pkg_sources: dict[str, list[str]] = {}
    pkg_lines: dict[str, int] = {}
    for pkg in packages.values():
        srcs = list_package_sources(pkg)
        pkg_sources[pkg.path] = srcs
        pkg_lines[pkg.path] = sum(len(read_text(ROOT / s).splitlines()) for s in srcs)

    errors: list[str] = []

    # Invariant 1: Every package assigned to exactly one layer
    pkg_layer: dict[str, tuple[int, str]] = {}
    unassigned: list[str] = []
    for p in sorted(packages):
        matches: list[tuple[int, str]] = []
        for idx, layer in enumerate(layers):
            rank = num_layers - 1 - idx
            if p in layer["packages"]:
                matches.append((rank, str(layer["name"])))
        if len(matches) == 0:
            unassigned.append(p)
            errors.append(f"[unassigned] package {p} is not assigned to any layer in layer-rules.json")
        elif len(matches) > 1:
            names = ", ".join(f"L{r} {n}" for r, n in matches)
            errors.append(f"[duplicate-layer] package {p} assigned to multiple layers: {names}")
        else:
            pkg_layer[p] = matches[0]

    # Invariant 2: Strictly downward manifest layering + zero manifest cycles
    adj = {p: list(packages[p].internal_deps) for p in sorted(packages)}
    manifest_cycles = [g for g in tarjan_sccs(sorted(packages), adj) if len(g) > 1]
    for scc in manifest_cycles:
        errors.append(f"[manifest-cycle] cycle among packages: {', '.join(scc)}")

    inversions = 0
    for src in sorted(packages):
        for dst in packages[src].internal_deps:
            if src not in pkg_layer or dst not in pkg_layer:
                continue
            src_rank, src_name = pkg_layer[src]
            dst_rank, dst_name = pkg_layer[dst]
            if src_rank <= dst_rank:
                inversions += 1
                kind = "same-layer" if src_rank == dst_rank else "inversion"
                errors.append(
                    f"[{kind}] {src} (L{src_rank} {src_name}) -> {dst} (L{dst_rank} {dst_name})"
                )

    # Invariant 3: Zero directory-level import cycles across crates/tools/fuzz
    # Invariant 4: Zero unused or test-only internal [dependencies]
    dir_cycles, pkg_refs = analyze_rust_dir_cycles_and_refs(
        packages, pkg_sources, ident_to_path, all_files
    )
    for scc, inner in dir_cycles:
        witnesses = "; ".join(f"{s} -> {d} at {w}" for s, d, w in inner)
        errors.append(f"[dir-cycle] {' <-> '.join(scc)} ({witnesses})")

    unused_deps = 0
    for p in sorted(packages):
        pkg = packages[p]
        if pkg.kind != "rust":
            continue
        refs = pkg_refs.get(p, set())
        for dep_path in pkg.internal_deps:
            dep_ident = packages[dep_path].lib_ident
            if dep_ident not in refs:
                unused_deps += 1
                errors.append(
                    f"[unused-dep] {p} declares normal dependency {dep_path} ({dep_ident}) "
                    "not referenced in non-test source files"
                )

    # Invariants 5 & 6: Transitive isolation rules (WASM, fuzz, etc.)
    for source_pkg, forbidden_targets in sorted(forbidden_transitive.items()):
        if source_pkg not in packages:
            errors.append(f"[isolation-config] unknown package in forbiddenTransitive: {source_pkg}")
            continue
        reached = transitive_reach(source_pkg, packages)
        for target in sorted(forbidden_targets):
            if target in reached:
                errors.append(
                    f"[isolation] {source_pkg} transitively reaches forbidden package {target}"
                )

    gaps = scan_js_gaps(pkg_sources.get("npm/bayleaf", []), all_files)

    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        print(
            f"FAILED: {len(errors)} violation(s) "
            f"(packages={len(packages)}, dir_cycles={len(dir_cycles)}, "
            f"inversions={inversions}, unassigned={len(unassigned)}, unused_deps={unused_deps})",
            file=sys.stderr,
        )
        return 1

    rendered = render_markdown(
        packages=packages,
        layers=layers,
        pkg_layer=pkg_layer,
        pkg_sources=pkg_sources,
        pkg_lines=pkg_lines,
        gaps=gaps,
        dir_cycles_count=len(dir_cycles),
        unused_deps_count=unused_deps,
        inversions_count=inversions,
        unassigned_count=len(unassigned),
        manifest_cycles_count=len(manifest_cycles),
    )

    if args.write:
        OUTPUT_PATH.parent.mkdir(parents=True, exist_ok=True)
        OUTPUT_PATH.write_text(rendered, encoding="utf-8")
        print(f"Wrote {to_rel(OUTPUT_PATH)} ({len(packages)} packages, {sum(len(p.internal_deps) for p in packages.values())} edges)")
        return 0

    # Check mode (default)
    if not OUTPUT_PATH.is_file():
        print(f"ERROR: missing {to_rel(OUTPUT_PATH)}; run `just graph` to generate it.", file=sys.stderr)
        return 1
    existing = OUTPUT_PATH.read_text(encoding="utf-8")
    if existing != rendered:
        diff = difflib.unified_diff(
            existing.splitlines(keepends=True),
            rendered.splitlines(keepends=True),
            fromfile=f"{to_rel(OUTPUT_PATH)} (on disk)",
            tofile=f"{to_rel(OUTPUT_PATH)} (generated)",
        )
        sys.stderr.writelines(diff)
        print("ERROR: package-graph.md is out of date; run `just graph`.", file=sys.stderr)
        return 1

    total_edges = sum(len(p.internal_deps) for p in packages.values())
    print(
        f"OK: packages={len(packages)} edges={total_edges} cycles=0 inversions=0 "
        f"unassigned=0 dir_cycles=0 unused_deps=0 gaps={len(gaps)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
