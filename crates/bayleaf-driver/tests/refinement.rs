//! Programs with refining modules, with the output of Dafny for `verify`.

use std::fmt::Write as _;
use std::time::{Duration, Instant};

mod audit_support;

use audit_support::{ALL, MANAGED, check, cli};
use bayleaf_core::ExitValue;

struct Case {
    name: String,
    source: String,
    expected: String,
}

/// The cases of `topic` in the fixture.
fn cases(topic: &str) -> Vec<Case> {
    let mut cases: Vec<(String, Case)> = Vec::new();
    let mut in_output = false;
    for line in include_str!("fixtures/refinement.txt").lines() {
        if let Some((topic, name)) = line.strip_prefix("==== ").and_then(|l| l.split_once(' ')) {
            in_output = false;
            let case = Case {
                name: name.to_owned(),
                source: String::new(),
                expected: String::new(),
            };
            cases.push((topic.to_owned(), case));
        } else if line == "----" {
            in_output = true;
        } else if let Some((_, case)) = cases.last_mut() {
            let part = if in_output {
                &mut case.expected
            } else {
                &mut case.source
            };
            part.push_str(line);
            part.push('\n');
        }
    }
    let of_topic = cases.into_iter().filter(|(of, _)| of == topic);
    of_topic.map(|(_, case)| case).collect()
}

/// Compares the output of `verify` with that of Dafny for the cases of `topic`.
fn compare(topic: &str) {
    let cases = cases(topic);
    assert!(!cases.is_empty(), "no cases for {topic}");
    let mut failures = String::new();
    for case in &cases {
        let args = [
            "verify",
            "--stdin",
            "--no-cache",
            "--allow-warnings",
            "--show-snippets=false",
        ];
        let (_, out) = cli(&args, Some(&case.source));
        let lines: Vec<&str> = out.lines().filter(|l| !l.trim().is_empty()).collect();
        let expected: Vec<&str> = case.expected.lines().collect();
        if lines != expected {
            let _ = write!(
                failures,
                "==== {}\n{}\n---- Dafny\n{}\n",
                case.name,
                lines.join("\n"),
                expected.join("\n")
            );
        }
    }
    assert!(failures.is_empty(), "{failures}");
}

#[test]
fn members_use_the_declarations_of_their_own_module() {
    compare("copies");
}

#[test]
fn merges_are_checked() {
    compare("merge");
}

#[test]
fn iterators_are_merged() {
    compare("iterators");
}

#[test]
fn modules_are_replaced_once() {
    compare("replace");
}

#[test]
fn module_names_and_cycles_come_before_other_errors() {
    compare("modules");
}

/// The refined `F` terminates only in `A`: in `B` it calls itself through the new body of `G`.
#[test]
fn termination_is_checked_in_the_refining_module() {
    let src = "abstract module A {
  function G(n: nat): int
  function F(n: nat): int { G(n) }
}
module B refines A {
  function G(n: nat): int { F(n) + 1 }
  lemma False() ensures false { var x := F(0); }
}
";
    let (exit, out) = cli(&["verify", "--no-cache", "--stdin"], Some(src));
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert!(!out.contains("0 errors"), "{out}");
}

#[test]
fn run_copies_of_constants_and_functions() {
    let src = r#"abstract module A { const k: int function F(): int function G(): int { F() + k } method M() { print F(), G(); N(); } method N() { print "n"; } const z := F() * 2 }
module B refines A { const k: int := 5 function F(): int { 3 } method N ... { print "x"; } }
module D refines B { method W() { M(); } }
method Main() { B.M(); D.W(); print B.z, D.G(); }
"#;
    check(ALL, src, "38xn38xn68");
}

#[test]
fn run_copies_of_traits() {
    let src = r"abstract module A { trait T { function N(): int method Show() { print N(); } } method Use(t: T) { t.Show(); } }
module B refines A { class K extends T { constructor () {} function N(): int { 6 } } method Go() { var k := new K(); Use(k); } }
method Main() { B.Go(); }
";
    check(ALL, src, "6");
}

/// A class has the members that the refining trait adds.
#[test]
fn run_classes_of_refined_traits() {
    let src = r#"abstract module A {
  trait T { method N() { print "n"; } }
}
module B refines A {
  trait T ... {
    method M() { print "m"; }
    function F(): int { 7 }
    const k: int := 5
  }
  class C extends T {
    constructor () { }
    method P() { M(); N(); print F(), k; }
  }
}
method Main() {
  var c := new B.C();
  c.M(); c.N(); c.P();
  var t: B.T := c;
  t.M(); print t.F(), t.k;
}
"#;
    audit_support::check_with(
        ALL,
        &[
            "--type-system-refresh=false",
            "--general-newtypes=false",
            "--general-traits=legacy",
        ],
        src,
        "mnmn75m75",
    );
    let src = r#"abstract module A {
  trait T { method N() }
  class C extends T { constructor () { } method N() { print "n"; } }
}
module B refines A {
  trait T ... {
    method M() { print "m"; }
    method Q() modifies this
    var x: int
  }
  class C ... {
    method Q() modifies this { M(); x := 3; print x; }
  }
}
method Main() {
  var c := new B.C();
  c.Q(); c.N(); c.M();
}
"#;
    // Rust has no fields in traits, as in Dafny.
    audit_support::check_with(
        MANAGED,
        &[
            "--type-system-refresh=false",
            "--general-newtypes=false",
            "--general-traits=legacy",
        ],
        src,
        "m3nm",
    );
}

#[test]
fn run_copies_of_generic_types() {
    let src = r"abstract module A { type V(0) datatype Opt<T> = None | Some(v: T) { function Get(d: T): T { match this case None => d case Some(v) => v } } class Box<T(0)> { var o: Opt<T> constructor () { o := None; } method Put(t: T) modifies this { o := Some(t); } method Get(d: T) returns (r: T) { r := o.Get(d); } } method Go(v: V) returns (r: V) { var b := new Box<V>(); b.Put(v); r := b.Get(v); } }
module B refines A { type V = seq<int> }
method Main() { var r := B.Go([1,2]); print r; var b := new B.Box<int>(); var g := b.Get(5); print g; }
";
    check(ALL, src, "[1, 2]5");
}

#[test]
fn run_nested_modules_are_shared() {
    let src = r"abstract module A { function F(): int module I { datatype D = X | Y function G(): int { 3 } method W() { print G(), X; } } function H(): int { I.G() + F() } }
module B refines A { function F(): int { 1 } }
method Main() { B.I.W(); print B.H(); }
";
    check(ALL, src, "3I.D.X4");
}

#[test]
fn run_copies_of_lambdas() {
    let src = r"abstract module A { function F(x: int): int function Map(s: seq<int>): seq<int> { seq(|s|, i requires 0 <= i < |s| => F(s[i])) } method All(s: seq<int>) { print Map(s), set x | x in s :: F(x); var f := (x: int) => F(x) + 1; print f(3); } function {:tailrecursion} Sum(n: nat, a: int): int { if n == 0 then a else Sum(n - 1, a + F(n)) } }
module B refines A { function F(x: int): int { x * 2 } }
method Main() { B.All([1,2,3]); print B.Sum(5, 0); }
";
    check(ALL, src, "[2, 4, 6]{2, 4, 6}730");
}

#[test]
fn run_copies_with_other_imports() {
    let src = r#"module L { function G(): int { 4 } method P() { print "L"; } } module L2 { type T = int function V(): int { 9 } method P() { print "L2"; } }
abstract module P { type T function V(): T }  
abstract module A { import L import Z : P import opened O = L method M() { L.P(); P(); } method N() returns (t: Z.T) { t := Z.V(); } }
module P1 refines P { type T = int function V(): T { 8 } }
module B refines A { import Z = P1 }
method Main() { B.M(); var t := B.N(); print t; }
"#;
    check(ALL, src, "LL8");
}

#[test]
fn run_copies_of_types() {
    let src = r#"abstract module A { type T(0) function Name(t: T): string
  datatype D = C(t: T, n: int) | N { method Show() { match this { case C(t, n) => print Name(t), n; case N => print "N"; } } }
  class K { var t: T constructor (t: T) { this.t := t; } method Show() { print Name(t); } static method S() { print "S"; } }
  trait R { method Hi() { print "hi", W(); } function W(): int } class Q extends R { constructor () {} function W(): int { 7 } }
  newtype B8 = x: int | 0 <= x < 256 { method P() { print this as int + 1; } } type Sub = x: int | x < 9 witness 4
  method Run(t: T) { var d := C(t, 3); d.Show(); var e: D := N; e.Show(); var k := new K(t); k.Show(); K.S(); var q := new Q(); q.Hi(); var b: B8 := 5; b.P(); var s: Sub := 2; print s; } }
module B refines A { type T = int function Name(t: T): string { if t == 3 then "three" else "?" } }
module C refines A { datatype T = X | Y function Name(t: T): string { if t.X? then "ex" else "why" } }
method Main() { B.Run(3); C.Run(C.T.X); var d := B.C(3, 4); d.Show(); var e := C.C(C.Y, 5); e.Show(); print d, e; }
"#;
    check(
        ALL,
        src,
        "three3NthreeShi762ex3NexShi762three4why5B.D.C(3, 4)C.D.C(C.T.Y, 5)",
    );
}

#[test]
fn run_replaced_modules() {
    let src = r"replaceable module A { method M() returns (r: int) function F(): int }
module C replaces A { method M() returns (r: int) { r := 3; } function F(): int { 5 } }
module U { import A method T() { var x := A.M(); print x, A.F(); } }
method Main() { U.T(); }
";
    check(ALL, src, "35");
}

/// The best time for 16 times the declarations is below 120 times the best time for the first number.
/// In processor time, a linear cost gives a factor near 20, and a quadratic one gives 250. The limit
/// is far from both, because a busy machine slows down the long run more than the short one.
#[test]
fn time_is_linear_in_the_number_of_inherited_declarations() {
    struct TempFile(std::path::PathBuf);
    impl Drop for TempFile {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }
    let source = |count: usize| {
        let members: Vec<String> = (0..count)
            .map(|i| format!("  method M{i}() {{ print F{i}(); }}\n  function F{i}(): int\n"))
            .collect();
        let bodies: Vec<String> = (0..count)
            .map(|i| format!("  function F{i}(): int {{ {i} }}\n"))
            .collect();
        format!(
            "abstract module A {{\n{}}}\nmodule B refines A {{\n{}}}\nmethod Main() {{}}\n",
            members.concat(),
            bodies.concat()
        )
    };
    let sources = [250, 4000].map(source);
    let guard =
        TempFile(std::env::temp_dir().join(format!("bayleaf_inherited_{}.js", std::process::id())));
    let out = guard.0.to_string_lossy();
    let mut best = [Duration::MAX; 2];
    for _ in 0..10 {
        for (source, best) in sources.iter().zip(&mut best) {
            let args = ["translate", "js", "--no-verify", "--stdin", "-o", &out];
            let start = Instant::now();
            let (exit, _) = cli(&args, Some(source));
            assert_eq!(exit, ExitValue::Success);
            *best = start.elapsed().min(*best);
        }
        if best[1] < best[0] * 120 {
            break;
        }
    }
    let [few, many] = best;
    assert!(
        many < few * 120,
        "{few:?}, and {many:?} for 16 times as many"
    );
}

/// Dafny reports the end of a body at its opening brace.
#[test]
fn postconditions_fail_at_the_opening_brace_of_the_body() {
    let src = "abstract module A {
  method P(x: int) returns (y: int)
  {
    y := x;
  }
}
module B refines A {
  method P(x: int) returns (y: int)
    ensures y > 0
}
method Q(x: int) returns (y: int)
  ensures y > 0
{
  y := x;
}
";
    let (exit, out) = cli(&["verify", "--no-cache", "--stdin"], Some(src));
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    let message = "Error: a postcondition could not be proved on this return path";
    for place in ["<stdin>(3,2)", "<stdin>(13,0)"] {
        assert!(out.contains(&format!("{place}: {message}")), "{out}");
    }
}

/// Dafny does not check again that an inherited default value terminates.
#[test]
fn inherited_default_values_are_not_checked_again() {
    for src in [
        "abstract module A { function F(): int function H(x: int := F()): int { x } }
module B refines A { function F(): int { H() } }",
        "abstract module A { function F(): int datatype D = X(x: int := F()) }
module B refines A { function F(): int { X().x } }",
        "abstract module A { function F(): int function H(x: int := F()): int { x } }
module B refines A { function F(): int { H(H()) } }",
    ] {
        let (_, out) = cli(&["verify", "--no-cache", "--stdin"], Some(src));
        assert!(out.contains("verified, 0 errors"), "{src}\n{out}");
    }
    let own = "abstract module A { function F(): int function H(x: int := F()): int { x } }
module B refines A { function F(): int { H(F()) } }";
    let (_, out) = cli(&["verify", "--no-cache", "--stdin"], Some(own));
    assert!(out.contains("verified, 1 error"), "{out}");
}

/// The check of the override uses the function of a trait that no other member of B mentions.
#[test]
fn an_own_type_overrides_an_inherited_function() {
    let module = "abstract module A { trait T { function F(): int ensures F() >= 0 } }";
    let flags = ["--type-system-refresh=true", "--general-traits=datatype"];
    for (ty, flags) in [
        ("class D extends T", &flags[..0]),
        ("datatype D extends T = X", &flags[..]),
    ] {
        let src = format!(
            "{module} module B refines A {{ {ty} {{ function F(): int ensures F() >= 0 {{ 1 }} }} }}"
        );
        let mut args = vec!["verify", "--no-cache", "--stdin"];
        args.extend(flags);
        let (_, out) = cli(&args, Some(&src));
        assert!(out.contains("verified, 0 errors"), "{src}\n{out}");
    }
}
