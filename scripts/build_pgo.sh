#!/usr/bin/env bash
set -euo pipefail

# Build bayleaf with Profile-Guided Optimization (PGO) + fat LTO (configured in Cargo.toml).
# Falls back to a standard release build when cross-compiling or when llvm-profdata is unavailable.
#
# Usage:
#   ./scripts/build_pgo.sh [--target <triple>]

TARGET=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --target)
      TARGET="$2"
      shift 2
      ;;
    *)
      echo "Unknown argument: $1" >&2
      exit 1
      ;;
  esac
done

HOST_TRIPLE="$(rustc -vV | awk '/^host: / { print $2 }')"
TARGET_ARGS=()
TARGET_DIR="target/release"
if [[ -n "$TARGET" ]]; then
  TARGET_ARGS=(--target "$TARGET")
  TARGET_DIR="target/${TARGET}/release"
  if [[ "$TARGET" != "$HOST_TRIPLE" ]]; then
    echo "Cross-compiling ($HOST_TRIPLE -> $TARGET); falling back to standard release build (no PGO)."
    cargo build --release --bin bayleaf "${TARGET_ARGS[@]}"
    exit 0
  fi
fi

find_llvm_profdata() {
  local sysroot candidate
  sysroot="$(rustc --print sysroot)"
  for candidate in "$sysroot"/lib/rustlib/*/bin/llvm-profdata; do
    if [[ -x "$candidate" ]]; then
      printf '%s\n' "$candidate"
      return 0
    fi
  done
  if command -v llvm-profdata >/dev/null 2>&1; then
    command -v llvm-profdata
    return 0
  fi
  if command -v xcrun >/dev/null 2>&1 && xcrun --find llvm-profdata >/dev/null 2>&1; then
    xcrun --find llvm-profdata
    return 0
  fi
  return 1
}

if ! LLVM_PROFDATA="$(find_llvm_profdata)"; then
  echo "llvm-profdata not found (install with: rustup component add llvm-tools); falling back to standard release build." >&2
  cargo build --release --bin bayleaf "${TARGET_ARGS[@]}"
  exit 0
fi

if command -v sccache >/dev/null 2>&1; then
  export CMAKE_C_COMPILER_LAUNCHER=sccache
  export CMAKE_CXX_COMPILER_LAUNCHER=sccache
elif command -v ccache >/dev/null 2>&1; then
  export CMAKE_C_COMPILER_LAUNCHER=ccache
  export CMAKE_CXX_COMPILER_LAUNCHER=ccache
fi

PGO_DIR="$(mktemp -d "${TMPDIR:-/tmp}/bayleaf-pgo.XXXXXX")"
TRAIN_DIR="$(mktemp -d "${TMPDIR:-/tmp}/bayleaf-pgo-train.XXXXXX")"
cleanup() {
  rm -rf "$PGO_DIR" "$TRAIN_DIR"
}
trap cleanup EXIT

echo "=== PGO Stage 1: Building instrumented binary ==="
RUSTFLAGS="${RUSTFLAGS:-} -Cprofile-generate=$PGO_DIR" \
  cargo build --release --bin bayleaf "${TARGET_ARGS[@]}"

BAYLEAF_BIN="${TARGET_DIR}/bayleaf"

echo "=== PGO Stage 2: Collecting profiles on training workload ==="
cat >"$TRAIN_DIR/arith_seq.dfy" <<'EOF'
method SumUp(n: nat) returns (s: nat)
  ensures s == n * (n + 1) / 2
{
  s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant s == i * (i + 1) / 2
  {
    i := i + 1;
    s := s + i;
  }
}

function Reverse<T>(xs: seq<T>): seq<T> {
  if |xs| == 0 then [] else Reverse(xs[1..]) + [xs[0]]
}

lemma ReverseLen<T>(xs: seq<T>)
  ensures |Reverse(xs)| == |xs|
{}

lemma ReverseTwice<T>(xs: seq<T>)
  ensures Reverse(Reverse(xs)) == xs
{
  if |xs| > 0 {
    ReverseAppend(Reverse(xs[1..]), [xs[0]]);
  }
}

lemma ReverseAppend<T>(xs: seq<T>, ys: seq<T>)
  ensures Reverse(xs + ys) == Reverse(ys) + Reverse(xs)
{
  if |xs| == 0 {
    assert xs + ys == ys;
  } else {
    assert (xs + ys)[1..] == xs[1..] + ys;
  }
}
EOF

cat >"$TRAIN_DIR/datatypes_heap.dfy" <<'EOF'
datatype List<T> = Nil | Cons(head: T, tail: List<T>)

function Len<T>(xs: List<T>): nat {
  match xs {
    case Nil => 0
    case Cons(_, t) => 1 + Len(t)
  }
}

function Append<T>(xs: List<T>, ys: List<T>): List<T> {
  match xs {
    case Nil => ys
    case Cons(h, t) => Cons(h, Append(t, ys))
  }
}

lemma AppendLen<T>(xs: List<T>, ys: List<T>)
  ensures Len(Append(xs, ys)) == Len(xs) + Len(ys)
{}

class Counter {
  var value: int
  ghost predicate Valid() reads this { value >= 0 }
  constructor() ensures Valid() && value == 0 { value := 0; }
  method Inc() requires Valid() modifies this ensures Valid() && value == old(value) + 1 {
    value := value + 1;
  }
}

method Main() {
  var c := new Counter();
  c.Inc();
  assert c.value == 1;
}
EOF

cat >"$TRAIN_DIR/stdlib_use.dfy" <<'EOF'
import opened Std.Wrappers
method UseOption(x: int) returns (o: Option<int>) {
  o := if x >= 0 then Some(x) else None;
}
EOF

cat >"$TRAIN_DIR/failing.dfy" <<'EOF'
method Bad(x: int) returns (y: int)
  ensures y > x
{
  y := x;
}
EOF

export LLVM_PROFILE_FILE="$PGO_DIR/default_%p_%m.profraw"
"$BAYLEAF_BIN" resolve "$TRAIN_DIR/arith_seq.dfy" >/dev/null || true
"$BAYLEAF_BIN" verify --no-cache "$TRAIN_DIR/arith_seq.dfy" >/dev/null || true
"$BAYLEAF_BIN" verify --no-cache "$TRAIN_DIR/datatypes_heap.dfy" >/dev/null || true
"$BAYLEAF_BIN" verify --no-cache "$TRAIN_DIR/failing.dfy" >/dev/null || true
"$BAYLEAF_BIN" verify --no-cache --standard-libraries "$TRAIN_DIR/stdlib_use.dfy" >/dev/null || true
"$BAYLEAF_BIN" translate rs --enforce-determinism --output="$TRAIN_DIR/out.rs" "$TRAIN_DIR/datatypes_heap.dfy" >/dev/null || true
"$BAYLEAF_BIN" translate js --output="$TRAIN_DIR/out.js" "$TRAIN_DIR/datatypes_heap.dfy" >/dev/null || true

# Include upstream LitTest samples when available locally for richer profiles.
LIT_ROOT=".dafny-tests/Source/IntegrationTests/TestFiles/LitTests/LitTest"
if [[ -d "$LIT_ROOT" ]]; then
  for rel in \
    dafny1/BDD.dfy \
    dafny1/Celebrity.dfy \
    dafny1/Cubes.dfy \
    dafny1/FindZero.dfy \
    dafny1/ListReverse.dfy \
    dafny0/DTypes.dfy \
    dafny3/Inc.dfy \
    ghost/Aliasing.dfy
  do
    if [[ -f "$LIT_ROOT/$rel" ]]; then
      "$BAYLEAF_BIN" verify --no-cache --allow-warnings --allow-axioms --verification-time-limit:10 "$LIT_ROOT/$rel" >/dev/null 2>&1 || true
    fi
  done
fi

echo "=== PGO Stage 3: Merging profiles ==="
"$LLVM_PROFDATA" merge -o "$PGO_DIR/merged.profdata" "$PGO_DIR"

echo "=== PGO Stage 4: Building PGO-optimized release binary ==="
RUSTFLAGS="${RUSTFLAGS:-} -Cprofile-use=$PGO_DIR/merged.profdata" \
  cargo build --release --bin bayleaf "${TARGET_ARGS[@]}"

echo "PGO build complete: $BAYLEAF_BIN"
