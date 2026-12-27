//! The types of variables and type arguments. Each table is one program. The marked lines are those
//! where Dafny 4.11.0 gives an error.

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

fn check(src: &str) {
    let opts = parse_cli_args([
        "verify",
        "--no-cache",
        "--type-system-refresh=false",
        "--general-newtypes=false",
        "--general-traits=legacy",
        "--stdin",
    ])
    .expect("parse verify args");
    let mut out = Vec::new();
    run_with_options(&opts, Some(src.to_owned()), &mut out);
    let out = String::from_utf8_lossy(&out);
    let mut got: Vec<usize> = (out.lines())
        .filter_map(|line| {
            let (place, _) = line.split_once("): Error")?;
            place.rsplit_once('(')?.1.split_once(',')?.0.parse().ok()
        })
        .collect();
    got.sort_unstable();
    got.dedup();
    let want: Vec<usize> = (src.lines().zip(1..))
        .filter(|(line, _)| line.ends_with("// error"))
        .map(|(_, number)| number)
        .collect();
    assert_eq!(got, want, "{out}");
}

/// A local variable that starts with a number.
#[test]
fn a_local_number_gets_its_type_from_its_values() {
    check(
        r"function F(x: nat): int { 0 }
function Id<T>(x: T): T { x }
datatype O<T> = N0 | S0(v: T)
method P(x: nat) { }
method I() returns (r: int) { r := 1; }
method M0(n: int) { var i := 0; P(i); i := n; }
method M1(n: int) { var i := 0; P(i); i := n; assert i >= 0; } // error
method M2(n: int) { var i := 0; P(i); i := I(); }
method M3(n: int) { var i := 0; var k := F(i); i := -1; }
method M4(n: int) { var i := 0; if n > 0 { i := n; } var k: nat := i; i := n; }
method M5(n: int) { var i := 0; P(i); while * { i := *; } P(i); } // error
method M6(n: int, k: nat) { var i := 0; i := k; i := n; }
method M7(n: int, k: nat) { var i := 0; i := k; while * { i := *; } P(i); } // error
method M8(n: int, k: nat) { var i := k; i := n; }
method M9(n: int, k: nat) { var i := 0; if n > 0 { i := k; } else { i := -1; } } // error
method M10(n: int, k: nat) { var i := 0; i := k; i := i - 1; } // error
method M11(n: int, k: nat) { var i := 0; i := i + k; i := i - 1; }
method M12(n: int, s: seq<nat>) requires |s| > 1 { var i := 0; i := s[0]; i := i - 1; } // error
method M13(n: int, s: seq<nat>) requires |s| > 1 { var i := 0; i := |s|; i := i - 1; i := -1; }
method M14(n: int, s: seq<nat>) requires |s| > 1 { var i := 0; i := F(1); i := -1; }
method M15(n: int, k: nat) { var i := -1; i := k; i := -1; } // error
method M16(n: int, k: nat) { var i, j := 0, k; i := k; i := -1; } // error
method M17(n: int, k: nat) { var i; i := k; i := -1; } // error
method M18(n: int, k: nat) { var i; i := 0; i := k; i := -1; } // error
method M19(n: int, k: nat) { var i := 1; i := if n > 1 then k else 2; i := -1; }
",
    );
}

/// The uses of a local variable that starts with a number.
#[test]
fn a_local_number_gets_a_subset_type_only_in_a_display() {
    check(
        r"type E = x: int | x % 2 == 0
datatype O<T> = N0 | S0(v: T)
class Gen<T> { var v: T constructor(x: T) { v := x; } }
function Id<T>(x: T): T { x }
function F(x: nat): int { x }
method Put<T>(x: T) returns (r: T) ensures r == x { r := x; }
method M0() { var y := 4; var k := Id<nat>(y); var z := y; z := *; assert z >= 0; } // error
method M1() { var y := 4; var k := Id<nat>(y); var z := y; z := -1; }
method M2() { var y := 4; var k: seq<nat> := [y]; var z := y; z := *; assert z >= 0; }
method M3() { var y := 4; var k: set<nat> := {y}; var z := y; z := *; assert z >= 0; }
method M4() { var y := 4; var k: map<int, nat> := map[1 := y]; var z := y; z := *; assert z >= 0; }
method M5() { var y := 4; var k: map<nat, int> := map[y := 1]; var z := y; z := *; assert z >= 0; }
method M6() { var y := 4; var k: O<nat> := S0(y); var z := y; z := *; assert z >= 0; } // error
method M7() { var y := 4; var k := O<nat>.S0(y); var z := y; z := *; assert z >= 0; } // error
method M8() { var y := 4; var k := new Gen<nat>(y); var z := y; z := *; assert z >= 0; } // error
method M9() { var y := 4; var k := Put<nat>(y); var z := y; z := *; assert z >= 0; } // error
method M10() { var y := 4; var k: nat := Id(y); var z := y; z := *; assert z >= 0; } // error
method M11() { var y := 4; var k: nat := if y > 2 then y else 3; var z := y; z := *; assert z >= 0; } // error
method M12() { var y := 4; var k: nat := (y); var z := y; z := *; assert z >= 0; } // error
method M13() { var y := 4; var k := F(y) + Id<E>(y); var z := y; z := *; assert z >= 0; } // error
method M14() { var y := 4; var k := new nat[2]; k[0] := y; var z := y; z := *; assert z >= 0; } // error
method M15(s: seq<nat>) requires |s| > 2 { var y := 4; var k := s[1 := y]; var z := y; z := *; assert z >= 0; }
method M16(s: seq<nat>) { var y := 4; var k := s + [y]; var z := y; z := *; assert z >= 0; }
method M17(s: seq<nat>) { var y := 4; var k := y in s; var z := y; z := *; assert z >= 0; } // error
method M18(f: nat -> int) { var y := 4; var k := f(y); var z := y; z := *; assert z >= 0; } // error
method M19(s: seq<nat>) { var y := 4; var k: (nat, int) := (y, 2); var z := y; z := *; assert z >= 0; } // error
method M20(s: map<nat, int>) { var y := 4; if y in s { var k := s[y]; } var z := y; z := *; assert z >= 0; }
method M21(s: map<nat, int>) { var y := 4; if 4 in s { var k := s[y]; } var z := y; z := *; assert z >= 0; }
method M22(s: map<nat, int>) { var y := 4; var k := s[y := 2]; var z := y; z := *; assert z >= 0; }
method M23(s: map<nat, int>) { var y := 4; var k := s[2 := y]; var z := y; z := *; assert z >= 0; } // error
method M24(s: map<nat, nat>) { var y := 4; var k := s[2 := y]; var z := y; z := *; assert z >= 0; }
method M25(s: map<nat, nat>) { var y := 4; var k := s + map[2 := y]; var z := y; z := *; assert z >= 0; }
method M26(s: set<nat>) { var y := 4; var k := {y} + s; var z := y; z := *; assert z >= 0; }
method M27(s: multiset<nat>) { var y := 4; var k := s[y]; var z := y; z := *; assert z >= 0; }
method M28(s: O<nat>) { var y := 4; var k := S0(y); if k == s { } var z := y; z := *; assert z >= 0; } // error
method M29(s: O<nat>) requires s.S0? { var y := 4; var k := s.(v := y); var z := y; z := *; assert z >= 0; } // error
method M30(s: seq<nat>) { var y := 4; if s == [y] { } var z := y; z := *; assert z >= 0; } // error
method M31(k: nat) { var y := 4; if k == y { } var z := y; z := *; assert z >= 0; } // error
method M32(f: nat --> int) { var y := 4; ghost var b := f.requires(y); var z := y; z := *; assert z >= 0; } // error
method M33(k: nat) returns (r: seq<nat>) { var y := 4; r := [y]; var z := y; z := *; assert z >= 0; }
method M34(k: nat) returns (r: seq<nat>) { var y := 4; if k > 2 { return [y]; } var z := y; z := *; assert z >= 0; } // error
method M35(k: nat) returns (r: nat) { var y := 4; r := 1; if k > 2 { return y; } var z := y; z := *; assert z >= 0; } // error
",
    );
}

/// The uses of a variable of an assign-such-that statement.
#[test]
fn the_uses_of_a_variable_give_its_type() {
    check(
        r"type E = x: int | x % 2 == 0
datatype O<T> = N0 | S0(v: T)
class Gen<T> { var v: T constructor(x: T) { v := x; } }
function Id<T>(x: T): T { x }
function F(x: nat): int { x }
method Put<T>(x: T) returns (r: T) ensures r == x { r := x; }
method M0() { var y :| y == 4; var k := Id<nat>(y); var z := y; z := *; assert z >= 0; }
method M1() { var y :| y == 4; var k := Id<nat>(y); var z := y; z := -1; } // error
method M2() { var y :| y == 4; var k: seq<nat> := [y]; var z := y; z := *; assert z >= 0; }
method M3() { var y :| y == 4; var k: set<nat> := {y}; var z := y; z := *; assert z >= 0; }
method M4() { var y :| y == 4; var k: map<int, nat> := map[1 := y]; var z := y; z := *; assert z >= 0; }
method M5() { var y :| y == 4; var k: map<nat, int> := map[y := 1]; var z := y; z := *; assert z >= 0; }
method M6() { var y :| y == 4; var k: O<nat> := S0(y); var z := y; z := *; assert z >= 0; }
method M7() { var y :| y == 4; var k := O<nat>.S0(y); var z := y; z := *; assert z >= 0; }
method M8() { var y :| y == 4; var k := new Gen<nat>(y); var z := y; z := *; assert z >= 0; }
method M9() { var y :| y == 4; var k := Put<nat>(y); var z := y; z := *; assert z >= 0; }
method M10() { var y :| y == 4; var k: nat := Id(y); var z := y; z := *; assert z >= 0; } // error
method M11() { var y :| y == 4; var k: nat := if y > 2 then y else 3; var z := y; z := *; assert z >= 0; } // error
method M12() { var y :| y == 4; var k: nat := (y); var z := y; z := *; assert z >= 0; }
method M13() { var y :| y == 4; var k := F(y) + Id<E>(y); var z := y; z := *; assert z >= 0; } // error
method M14() { var y :| y == 4; var k := new nat[2]; k[0] := y; var z := y; z := *; assert z >= 0; }
method M15(s: seq<nat>) requires |s| > 2 { var y :| y == 4; var k := s[1 := y]; var z := y; z := *; assert z >= 0; }
method M16(s: seq<nat>) { var y :| y == 4; var k := s + [y]; var z := y; z := *; assert z >= 0; }
method M17(s: seq<nat>) { var y :| y == 4; var k := y in s; var z := y; z := *; assert z >= 0; } // error
method M18(f: nat -> int) { var y :| y == 4; var k := f(y); var z := y; z := *; assert z >= 0; }
method M19(s: seq<nat>) { var y :| y == 4; var k: (nat, int) := (y, 2); var z := y; z := *; assert z >= 0; }
method M20(s: map<nat, int>) { var y :| y == 4; if y in s { var k := s[y]; } var z := y; z := *; assert z >= 0; }
method M21(s: map<nat, int>) { var y :| y == 4; if 4 in s { var k := s[y]; } var z := y; z := *; assert z >= 0; }
method M22(s: map<nat, int>) { var y :| y == 4; var k := s[y := 2]; var z := y; z := *; assert z >= 0; }
method M23(s: map<nat, int>) { var y :| y == 4; var k := s[2 := y]; var z := y; z := *; assert z >= 0; } // error
method M24(s: map<nat, nat>) { var y :| y == 4; var k := s[2 := y]; var z := y; z := *; assert z >= 0; }
method M25(s: map<nat, nat>) { var y :| y == 4; var k := s + map[2 := y]; var z := y; z := *; assert z >= 0; }
method M26(s: set<nat>) { var y :| y == 4; var k := {y} + s; var z := y; z := *; assert z >= 0; }
method M27(s: multiset<nat>) { var y :| y == 4; var k := s[y]; var z := y; z := *; assert z >= 0; }
method M28(s: O<nat>) { var y :| y == 4; var k := S0(y); if k == s { } var z := y; z := *; assert z >= 0; } // error
method M29(s: O<nat>) requires s.S0? { var y :| y == 4; var k := s.(v := y); var z := y; z := *; assert z >= 0; }
method M30(s: seq<nat>) { var y :| y == 4; if s == [y] { } var z := y; z := *; assert z >= 0; } // error
method M31(k: nat) { var y :| y == 4; if k == y { } var z := y; z := *; assert z >= 0; } // error
method M32(f: nat --> int) { var y :| y == 4; ghost var b := f.requires(y); var z := y; z := *; assert z >= 0; }
method M33(k: nat) returns (r: seq<nat>) { var y :| y == 4; r := [y]; var z := y; z := *; assert z >= 0; }
method M34(k: nat) returns (r: seq<nat>) { var y :| y == 4; if k > 2 { return [y]; } var z := y; z := *; assert z >= 0; } // error
method M35(k: nat) returns (r: nat) { var y :| y == 4; r := 1; if k > 2 { return y; } var z := y; z := *; assert z >= 0; }
",
    );
}

/// The arguments of `f.requires` and `f.reads`.
#[test]
fn the_arguments_of_a_precondition_have_the_parameter_types() {
    check(
        r"type E = x: int | x % 2 == 0
function Nn(f: nat -> nat): int { f(0) }
function Hp(x: nat): int requires x > 3 { x }
method M0(g: (nat -> int) -> int, x: int --> int) { assert g.requires(x); } // error
method M1(g: nat -> int) { assert g.requires(-1); } // error
method M2(g: nat --> int, y: int) requires g.requires(y) { } // error
method M3(g: nat --> int, y: int) requires y >= 0 && g.requires(y) { var z := g(y); }
method M4(g: nat ~> int, y: int) { ghost var b := g.requires(3); ghost var r := g.reads(y); } // error
method M5(g: nat ~> int, y: int) requires g.requires(3) { ghost var r := g.reads(3); }
method M6(g: (int, E) --> int, y: int) { ghost var b := g.requires(y, y); ghost var c := g.requires(y, 2 * y); } // error
method M7() { assert Hp.requires(4); assert Hp.requires(-1) || true; } // error
method M8(g: nat --> int) ensures forall x: int :: g.requires(x) ==> x >= 0 { } // error
method M9(g: nat --> int) ensures forall x :: g.requires(x) ==> x >= 0 { }
function M10(g: nat --> int, x: int): int requires g.requires(x) { g(x) } // error
method M11(s: seq<int>) requires |s| > 0 { var f := (i: nat) requires i < |s| => s[i]; assert f.requires(0); assert !f.requires(-1); } // error
",
    );
}

/// Type arguments that the arguments of a method or a constructor give.
#[test]
fn the_arguments_of_a_method_give_its_type_arguments() {
    check(
        r"class C0 { }
class D0 { }
function Ap<A, B>(f: A -> B, x: A): B { f(x) }
function Ap2<A, B>(x: A, f: A -> B): B { f(x) }
function Two<A>(x: A, y: A): A { x }
function Mp<A, B>(f: A -> B, s: seq<A>): seq<B>
method Am<A, B>(f: A -> B, x: A) { }
method Tm<A>(x: A, y: A) returns (r: A) { r := y; }
function Cn(o: C0): int { 0 }
function Cq(o: C0?): int { 0 }
function Nat(x: nat): nat { x }
method M0(c: C0, cq: C0?) { var q := Ap(Cn, null); }
method M1(c: C0, cq: C0?) { var q := Ap2(null, Cn); } // error
method M2(c: C0, cq: C0?) { var q := Ap2(c, Cn); q := Ap(Cn, c); }
method M3(c: C0, cq: C0?) { var q := Ap2(cq, Cn); } // error
method M4(c: C0, cq: C0?) { var q := Ap(Cq, c); q := Ap(Cq, null); q := Ap2(null, Cq); }
method M6(c: C0, cq: C0?) { Am(Cn, cq); } // error
method M7(c: C0, cq: C0?) { var r := Two(null, c); r := Two(c, null); }
method M8(c: C0, cq: C0?) { var r := Tm(c, null); }
method M9(c: C0, cq: C0?) { var r := Tm(null, c); r := null; }
method M12(c: C0, cq: C0?) { var r := Mp(Cn, [cq]); } // error
method M13(s: seq<int>) { Am(Nat, |s|); } // error
method M14(s: seq<int>, n: nat) { Am(Nat, n + 1); } // error
method M15(s: seq<int>, n: nat) { Am(Nat, n); Am(Nat, 3); var r := Mp(Nat, [1, 2]); r := Mp(Nat, [n]); }
method M16(s: seq<int>, n: nat) { var r := Mp(Nat, [|s|]); } // error
method M17(s: seq<int>, n: nat) { var r := Mp(Nat, [n + 1]); } // error
method M18(s: seq<int>, n: nat) { var r := Two(n, |s|); var t: nat := r; var u := Two(n, n + 1); var v: nat := u; }
",
    );
}

/// Type arguments that one argument gives.
#[test]
fn one_argument_gives_a_type_argument() {
    check(
        r"class Gen<T> { var v: T constructor(x: T) { v := x; } method Set(x: T) modifies this { v := x; } }
function Pk<T>(x: T, y: T): T { x }
function Id<T>(x: T): T { x }
method Put<T>(x: T) returns (r: T) ensures r == x { r := x; }
datatype O<T> = N0 | S0(v: T)
method M1(n: nat, q: seq<nat>) { var r := new Gen(n + 1); r := new Gen<int>(-1); }
method M4(n: nat, q: seq<nat>) { var r := new Gen(1); r := new Gen<nat>(1); }
method M5(n: nat, q: seq<nat>) { var r := new Gen(n); r := new Gen<nat>(1); }
method M6(n: nat, q: seq<nat>) { var r := Put(n + 1); r := *; assert r >= 0; } // error
method M7(n: nat, q: seq<nat>) { var r := Put(n); r := *; assert r >= 0; }
method M8(n: nat, q: seq<nat>) { var r := Put(|q|); r := *; assert r >= 0; } // error
method M9(n: nat, q: seq<nat>) { var r := Put(1); r := *; assert r >= 0; } // error
method M10(n: nat, q: seq<nat>) { var r := Put([n + 1]); r := *; assert |r| > 0 ==> r[0] >= 0; } // error
method M11(n: nat, q: seq<nat>) { var r := Put([n]); r := *; assert |r| > 0 ==> r[0] >= 0; }
method M12(n: nat, q: seq<nat>) { var r := Id(n + 1); r := *; assert r >= 0; } // error
method M13(n: nat, q: seq<nat>) { var r := new Gen(n + 1); r.Set(-1); }
method M14(n: nat, q: seq<nat>) { var r := S0(n + 1); r := *; assert r.S0? ==> r.v >= 0; } // error
method M15(n: nat, q: seq<nat>) { var r: nat := Put(n + 1); var t: Gen<nat> := new Gen(n + 1); }
",
    );
}
