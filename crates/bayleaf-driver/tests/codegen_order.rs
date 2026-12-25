//! The order in which compiled programs calculate, print and search. The expected outputs come from
//! programs that Dafny 4.11.0 compiled.

mod audit_support;

use std::time::{Duration, Instant};

use audit_support::{ALL, MANAGED, check, cli};
use bayleaf_core::ExitValue;

const TRACED: &str = r#"function A(n: int): int { n } by method { print "a", n, " "; return n; }
function B(n: nat): nat { n } by method { print "b", n, " "; return n; }
"#;

/// Dafny adds to the accumulator before it calculates the receiver and the arguments of the call.
#[test]
fn accumulator_before_receiver_and_arguments() {
    let src = r#"function R1(n: nat): int { if n == 0 then 0 else A(n) + R1(B(n) - 1) }
function R2(n: nat): int { if n == 0 then 0 else R2(B(n) - 1) + A(n) }
function R3(n: nat): int { if n == 0 then 9 else R3(B(n) - 1) - A(n) }
function R4(n: nat): seq<int> { if n == 0 then [A(7)] else R4(B(n) - 1) + [A(n)] }
function R5(n: nat): seq<int> { if n == 0 then [] else [A(n)] + R5(B(n) - 1) }
datatype D = D(k: int) {
  function N(): D { this } by method { print "n", k, " "; return this; }
  function S(n: nat, m: int): int { if n == 0 then k else A(n) + N().S(B(n) - 1, A(m + 1)) }
  function T(n: nat, m: int): int { if n == 0 then k else N().T(B(n) - 1, A(m + 1)) }
  method M(n: nat, m: int) returns (r: int) { if n == 0 { return k; } r := N().M(B(n) - 1, A(m + 1)); }
}
method Main() {
  print R1(2), "\n", R2(2), "\n", R3(2), "\n", R4(2), "\n", R5(2), "\n";
  var d := D(4); print d.S(2, 0), "\n", d.T(2, 0), "\n"; var x := d.M(2, 0); print x, "\n";
}
"#;
    let expected = "a2 b2 a1 b1 3
a2 b2 a1 b1 3
a2 b2 a1 b1 6
a2 b2 a1 b1 a7 [7, 1, 2]
a2 b2 a1 b1 [2, 1]
a2 n4 b2 a1 a1 n4 b1 a2 7
n4 b2 a1 n4 b1 a2 4
n4 b2 a1 n4 b1 a2 4
";
    check(ALL, &format!("{TRACED}{src}"), expected);
}

#[test]
fn print_shows_a_value_before_it_calculates_the_next_one() {
    let src = r#"function Stop(): int { 0 } by method { print "stop "; expect false, "end"; return 0; }
method Main() { print 1, A(2), "\n"; print A(1), A(2), [A(3)], "\n"; print "before ", Stop(), "\n"; }
"#;
    for target in ALL {
        let (exit, out) = audit_support::run_target(target, &[], &format!("{TRACED}{src}"));
        let shown = "1a2 2\na1 1a2 2a3 [3]\nbefore stop ";
        assert!(out.starts_with(shown), "target {target}: {out}");
        assert_eq!(exit, ExitValue::CompileError, "target {target}");
    }
}

#[test]
fn searches_over_all_integers() {
    let src = r#"method Main() {
  var x: int :| x * x == 49; var y: int :| y != 0; print x, " ", y, " ";
  var a: int, b: int :| a * a + b * b == 25 && a != b + 1; print a, " ", b, "\n";
}
"#;
    check(&["js", "go", "cs", "java"], src, "7 1 0 5\n");
    // Dafny's Python tries the negative number first.
    check(&["py"], src, "-7 -1 0 -5\n");
}

/// In `x > y > z`, Dafny finds no lower bound for `y`, because `z` has no value yet.
#[test]
fn searches_use_direct_bounds_only() {
    let src = r#"method Main() {
  var x, y, z: nat :| x + y + z == 50 && x > y > z && x % 2 == 1; print x, " ", y, " ", z, "\n";
  var a, b :| a + b == 9 && 0 < a < b; print a, " ", b, "\n";
  var c, d, e :| c + d + e == 12 && c < d < e && 0 <= c && e < 9; print c, " ", d, " ", e, "\n";
  var f, g :| f < g && 3 < f && g < 20 && f % 2 == 1; print f, " ", g, "\n";
  var h: nat, i: nat :| h > i && h + i == 7; print h, " ", i, "\n";
  print set c: int, d: int, e: int | 0 <= c < d <= e < 3 :: (c, d, e), "\n";
}
"#;
    let (exit, out) = audit_support::run_target("js", &[], src);
    let sets = "{(0, 1, 1), (0, 1, 2), (0, 2, 2), (1, 2, 2)}\n";
    let expected = format!("19 18 13\n1 8\n0 4 8\n5 6\n4 3\n{sets}");
    assert_eq!((exit, out), (ExitValue::Success, expected));
    let (src, _) = src.split_once("  print set").expect("the last statement");
    check(
        MANAGED,
        &format!("{src}}}\n"),
        "19 18 13\n1 8\n0 4 8\n5 6\n4 3\n",
    );
}

fn translation_time(functions: usize, dir: &std::path::Path) -> Duration {
    use std::fmt::Write as _;
    let mut src = "method Main() { print F0(3); }\n".to_owned();
    for i in 0..functions {
        let call = format!("n + F{i}(n - 1)");
        writeln!(
            src,
            "function F{i}(n: nat): int {{ if n == 0 then 0 else {call} }}"
        )
        .expect("write");
    }
    let file = dir.join("many.dfy");
    std::fs::write(&file, src).expect("write source");
    let (file, out) = (file.to_string_lossy(), dir.join("out"));
    let args = [
        "translate",
        "js",
        "--no-verify",
        &file,
        "-o",
        &out.to_string_lossy(),
    ];
    (0..2)
        .map(|_| {
            let start = Instant::now();
            assert_eq!(cli(&args, None).0, ExitValue::Success);
            start.elapsed()
        })
        .min()
        .expect("two runs")
}

/// With a cost that is quadratic in the number of functions, the factor is 13.
#[test]
fn the_time_for_accumulators_is_linear() {
    let dir = std::env::temp_dir().join(format!("bayleaf_order_{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create folder");
    let few = translation_time(5000, &dir);
    let many = translation_time(20000, &dir);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        many < few * 8,
        "{few:?} for 5000 functions, {many:?} for 20000"
    );
}
