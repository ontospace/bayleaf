//! What the `reads` clause of a function, lambda or method lets it call. The answers are those of
//! Dafny 4.11.0.

// The functions are tables of Dafny programs, and `{:axiom}` is an attribute of Dafny.
#![allow(clippy::too_many_lines, clippy::literal_string_with_formatting_args)]

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

const DECLARATIONS: &str = "class K { var z: int var n: K? constructor () {} function F(): int reads this { z } static function S(k: K): int reads k { k.z } function All(): int reads * { 0 } predicate P() reads this { z > 0 } method M() returns (r: int) reads this ensures true { r := z; } }
function Id(x: int): int { x }
function Set(s: set<K>): int reads s { 0 }
function Two(a: K, b: K): int reads a, b { 0 }
function Arr(a: array<int>): int reads a { 0 }
function Gen<T(!new)>(s: set<T>): int reads set x: K | x in {} { 0 }
trait Tr extends object { var t: int function V(): int reads this }
class C extends Tr { constructor () {} function V(): int reads this { t } }";

/// The messages of the errors for `code` after the declarations, without the advice.
fn errors(code: &str, option: &str) -> Vec<String> {
    let args = [
        "verify",
        "--no-cache",
        "--allow-warnings",
        "--stdin",
        option,
    ];
    let opts = parse_cli_args(args).expect("parse opts");
    let mut out = Vec::new();
    // Without the option, a method cannot have a `reads` clause.
    let declarations = if option.ends_with(":false") {
        DECLARATIONS.replace(
            "method M() returns (r: int) reads this",
            "method M() returns (r: int)",
        )
    } else {
        DECLARATIONS.to_owned()
    };
    run_with_options(&opts, Some(format!("{declarations}\n{code}")), &mut out);
    let output = String::from_utf8(out).expect("text");
    let mut errors: Vec<String> = output
        .lines()
        .filter_map(|line| line.split_once(": Error: "))
        .map(|(_, message)| message.split(';').next().unwrap_or(message).to_owned())
        .collect();
    errors.sort();
    errors
}

fn same_as_dafny(option: &str, table: &[(&str, &[&str])]) {
    for (code, expected) in table {
        let mut expected = expected.to_vec();
        expected.sort_unstable();
        assert_eq!(errors(code, option), expected, "{code}");
    }
}

#[test]
fn a_function_can_only_call_what_its_reads_clause_permits() {
    same_as_dafny(
        "--reads-clauses-on-methods:true",
        &[
            (
                "function G(k: K): int { k.F() }",
                &["insufficient reads clause to invoke function"],
            ),
            ("function G(k: K): int reads k { k.F() }", &[]),
            (
                "function G(k: K): int reads {} { k.F() }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function G(k: K): int { K.S(k) }",
                &["insufficient reads clause to invoke function"],
            ),
            ("function G(k: K): int reads k { K.S(k) }", &[]),
            (
                "function G(k: K, l: K): int reads l { k.F() }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function G(k: K, l: K): int requires k == l reads l { k.F() }",
                &[],
            ),
            ("function G(s: set<K>): int reads s { Set(s) }", &[]),
            (
                "function G(s: set<K>, t: set<K>): int requires s <= t reads t { Set(s) }",
                &[],
            ),
            (
                "function G(s: set<K>, t: set<K>): int reads t { Set(s) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function G(a: K, b: K): int reads {a, b} { Two(a, b) }",
                &[],
            ),
            (
                "function G(a: K, b: K): int reads a { Two(a, b) }",
                &["insufficient reads clause to invoke function"],
            ),
            ("function G(a: array<int>): int reads a { Arr(a) }", &[]),
            (
                "function G(a: array<int>): int { Arr(a) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function G(k: K): int reads k { k.All() }",
                &["insufficient reads clause to invoke function"],
            ),
            ("function G(k: K): int reads * { k.All() }", &[]),
            ("function G(k: K): int reads * { k.F() }", &[]),
            ("function G(k: K): int { Id(3) }", &[]),
            (
                "function G(k: K, n: nat): int { if n == 0 then 0 else H(k, n - 1) } function H(k: K, n: nat): int reads k decreases n { if n == 0 then k.z else G(k, n - 1) }",
                &[
                    "cannot prove termination",
                    "decreases clause could not be proved to decrease",
                ],
            ),
            (
                "function G(n: nat): int { if n == 0 then 0 else H(n - 1) } function H(n: nat): int { if n == 0 then 0 else G(n - 1) }",
                &[],
            ),
            (
                "function G(k: K): int requires k.P() { 0 }",
                &["insufficient reads clause to invoke function"],
            ),
            ("function G(k: K): int requires k.P() reads k { 0 }", &[]),
            ("function G(k: K): int ensures k.P() || true { 0 }", &[]),
            (
                "function {:axiom} G(k: K): int ensures k.P() || true",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function Sel(k: K): set<K> reads k { {k} } function G(k: K): int reads Sel(k) { 0 }",
                &[],
            ),
            (
                "function Sel(k: K): set<K> reads k { {k} } function G(k: K): int reads k, Sel(k) { 0 }",
                &[],
            ),
            (
                "function Nz(k: K): nat reads k { 3 } function G(k: K): int decreases Nz(k) { 0 }",
                &[],
            ),
            (
                "function G(k: K): int -> int { x => k.F() }",
                &["insufficient reads clause to invoke function"],
            ),
            ("function G(k: K): int ~> int { x reads k => k.F() }", &[]),
            (
                "function G(): K ~> int { (k: K) => k.F() }",
                &["insufficient reads clause to invoke function"],
            ),
            ("function G(): K ~> int { (k: K) reads k => k.F() }", &[]),
            (
                "method G(k: K) { var f := (x: int) => k.F(); }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "method G(k: K) { var f := (x: int) reads k => k.F(); }",
                &[],
            ),
            (
                "function G(k: K): int reads k { k.F() } by method { return k.F(); }",
                &[],
            ),
            (
                "function G(k: K): int { 0 } by method { var x := k.F(); return 0; }",
                &["insufficient reads clause to invoke function"],
            ),
            ("function G(t: Tr): int reads t { t.V() }", &[]),
            (
                "function G(t: Tr): int { t.V() }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "class D extends Tr { constructor () {} function V(): int reads this { W() } function W(): int reads this { t } }",
                &[],
            ),
            ("lemma G(k: K) { var x := k.F(); }", &[]),
            ("twostate function G(k: K): int reads k { old(k.F()) }", &[]),
            ("twostate function G(k: K): int { old(k.F()) }", &[]),
            (
                "function G(k: K): int { var x := k.F(); 0 }",
                &["insufficient reads clause to invoke function"],
            ),
            ("function G(k: K): int { if false then k.F() else 0 }", &[]),
            (
                "function G(s: set<K>): bool { forall k <- s :: k.P() }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function G(s: set<K>): bool reads s { forall k <- s :: k.P() }",
                &[],
            ),
            (
                "function G(k: K): int reads k, k.n { if k.n == null then 0 else k.n.F() }",
                &[],
            ),
            (
                "function G(k: K): int reads k { if k.n == null then 0 else k.n.F() }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function Ap(f: int ~> int, x: int): int requires f.requires(x) reads f.reads(x) { f(x) } function G(f: int ~> int): int requires f.requires(3) reads f.reads(3) { Ap(f, 3) }",
                &[],
            ),
            (
                "function Ap(f: int ~> int, x: int): int requires f.requires(x) reads f.reads(x) { f(x) } function G(f: int ~> int): int requires f.requires(3) { Ap(f, 3) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function Fr(f: int -> set<K>): int reads f { 0 } function G(f: int -> set<K>): int reads f { Fr(f) }",
                &[],
            ),
            (
                "function Fr(f: int -> set<K>): int reads f { 0 } function G(f: int -> set<K>): int { Fr(f) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function Sg<T>(s: seq<T>, k: K): int reads k { 0 } function G<U>(s: seq<U>, k: K): int reads k { Sg(s, k) }",
                &[],
            ),
            (
                "function Sg<T>(s: seq<T>, k: K): int reads k { 0 } function G<U>(s: seq<U>, k: K): int { Sg(s, k) }",
                &["insufficient reads clause to invoke function"],
            ),
            ("function G(k: K): () ~> int { k.F }", &[]),
            (
                "class Q { const k: K const s: int := k.F() constructor () { k := new K(); } }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "type T = k: K | k.P() witness *",
                &["insufficient reads clause to invoke function"],
            ),
            ("const c: int := Id(3)", &[]),
            (
                "function G(k: K, x: int := k.F()): int { 0 }",
                &["insufficient reads clause to invoke function"],
            ),
            ("function G(k: K, x: int := k.F()): int reads k { 0 }", &[]),
            ("method G(k: K, x: int := k.F()) { }", &[]),
            (
                "iterator G(k: K) yields (y: int) reads k { y := k.F(); }",
                &[],
            ),
            ("iterator G(k: K) yields (y: int) { y := k.F(); }", &[]),
            (
                "function G(k: K): seq<int> { seq(3, i => k.F()) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function G(k: K): seq<int> reads k { seq(3, i reads k => k.F()) }",
                &[],
            ),
            (
                "function G(s: set<K>): set<int> { set k <- s :: k.F() }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function G(s: set<K>): map<K, int> reads s { map k <- s :: k.F() }",
                &[],
            ),
            (
                "function G(k: K?): int reads k { if k == null then 0 else k.F() }",
                &[],
            ),
            (
                "least predicate G(k: K) { k.P() }",
                &["insufficient reads clause to invoke function"],
            ),
            ("least predicate G(k: K) reads k { k.P() }", &[]),
            (
                "function G(k: K): int { assert k.F() == k.F(); 0 }",
                &[
                    "insufficient reads clause to invoke function",
                    "insufficient reads clause to invoke function",
                ],
            ),
            (
                "function G(k: K): int { assert k.F() == k.F() by { } 0 }",
                &[
                    "insufficient reads clause to invoke function",
                    "insufficient reads clause to invoke function",
                ],
            ),
            (
                "function Fz(k: K): int reads k`z { k.z } function G(k: K): int reads k`z { Fz(k) }",
                &[],
            ),
            (
                "function Fz(k: K): int reads k`z { k.z } function G(k: K): int reads k`n { Fz(k) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function Fz(k: K): int reads k`z { k.z } function G(k: K): int reads k { Fz(k) }",
                &[],
            ),
            (
                "function G(k: K): int reads k`z { k.F() }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function G(k: K): int reads k`n { k.z }",
                &["insufficient reads clause to read field"],
            ),
            (
                "function Fz(s: set<K>): int reads s`z { 0 } function G(s: set<K>): int reads s`z { Fz(s) }",
                &[],
            ),
            (
                "function Fz(s: set<K>): int reads s { 0 } function G(s: set<K>): int reads s`z { Fz(s) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function Fs(s: seq<K>): int reads s { 0 } function G(s: seq<K>): int reads s { Fs(s) }",
                &[],
            ),
            (
                "function Fs(s: seq<K>): int reads s { 0 } function G(s: seq<K>): int requires |s| > 2 reads s { Fs(s[1..]) }",
                &[],
            ),
            (
                "function Fs(s: seq<K>): int reads s { 0 } function G(s: seq<K>): int { Fs(s) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function G(s: seq<K>): int requires |s| > 2 reads s { s[1].F() }",
                &[],
            ),
            (
                "function Fs(s: multiset<K>): int reads s { 0 } function G(s: multiset<K>): int reads s { Fs(s) }",
                &[],
            ),
            (
                "function Fs(s: multiset<K>): int reads s { 0 } function G(s: multiset<K>): int { Fs(s) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function Fn(k: K?): int reads k { 0 } function G(): int { Fn(null) }",
                &[],
            ),
            (
                "class R { ghost var Repr: set<object> constructor () {} ghost predicate Valid() reads this, Repr { true } ghost function Use(): int requires Valid() reads this, Repr { 0 } ghost function Two(): int requires Valid() reads this, Repr { Use() } ghost function Three(): int reads this requires Valid() { 0 } }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "class Bx<T> { var v: T constructor (t: T) { v := t; } function Get(): T reads this { v } } function G<U>(b: Bx<U>): U { b.Get() } function H<U>(b: Bx<U>): U reads b { b.Get() }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "class Bx<T> { var v: T constructor (t: T) { v := t; } } function Al<T>(s: set<Bx<T>>): int reads set b | b in s :: b { 0 } function G<U>(s: set<Bx<U>>): int reads s { Al(s) } function H<U>(s: set<Bx<U>>): int { Al(s) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "trait TT extends object { function R(): set<object> reads this function V(): int reads this, R() } function G(t: TT): int reads t, t.R() { t.V() } function H(t: TT): int reads t { t.V() }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "datatype L = N | Co(k: K, t: L) function Ks(l: L): set<K> { match l case N => {} case Co(k, t) => {k} + Ks(t) } function Sum(l: L): int reads Ks(l) { match l case N => 0 case Co(k, t) => k.F() + Sum(t) }",
                &[],
            ),
            (
                "function G(k: K): () ~> int { () reads k => (var f := () => 3; k.F() + f()) }",
                &[],
            ),
            (
                "method G(s: set<K>) reads {} { forall k <- s ensures true { var x := k.F(); } }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "function G(k: K): int reads k { 0 } by method { var x := k.F(); return 0; }",
                &[],
            ),
            ("twostate function G(k: K): int reads k { k.F() }", &[]),
            (
                "twostate function G(k: K): int { k.F() }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "class Q { const k: K const s: int := Id(3) constructor () { k := new K(); } }",
                &[],
            ),
            (
                "twostate function G(k: K): bool reads k { unchanged(k) }",
                &[],
            ),
        ],
    );
}

#[test]
fn a_method_with_a_reads_clause_can_only_call_what_it_permits() {
    same_as_dafny(
        "--reads-clauses-on-methods:true",
        &[
            ("method G(k: K) returns (r: int) { r := k.F(); }", &[]),
            (
                "method G(k: K, l: K) returns (r: int) reads l { r := k.F(); }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "method G(k: K) returns (r: int) reads k { r := k.F(); }",
                &[],
            ),
            (
                "method G(k: K) returns (r: int) reads {} { r := k.F(); }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "method G(k: K, l: K) returns (r: int) reads l { r := k.z; }",
                &["insufficient reads clause to read field"],
            ),
            (
                "method G(k: K, l: K) returns (r: int) reads l { r := k.M(); }",
                &["insufficient reads clause to call"],
            ),
            (
                "method G(k: K) returns (r: int) reads k { r := k.M(); }",
                &[],
            ),
            (
                "method G() returns (r: int) reads {} { var k := new K(); r := k.F(); }",
                &["insufficient reads clause to call"],
            ),
            (
                "method G(k: K, l: K) requires k.P() reads l { }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "method G(k: K, l: K) ensures k.P() || true reads l { }",
                &[],
            ),
            (
                "method G(k: K, l: K) reads l { while false invariant k.P() || true { } }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "method G(k: K, l: K) reads l { assert k.P() || true; }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "method G(k: K, l: K) reads l { ghost var x := k.F(); }",
                &["insufficient reads clause to invoke function"],
            ),
            ("lemma L(k: K) { } method G(k: K) reads {} { L(k); }", &[]),
            (
                "lemma L(k: K) requires k.P() { } method G(k: K) reads {} requires false { L(k); }",
                &[],
            ),
            (
                "method G(k: K) returns (r: int) reads * { r := k.F(); }",
                &[],
            ),
            (
                "method G(k: K, l: K) returns (r: int) modifies k reads k, l.n { k.z := 3; k.n := null; r := k.F(); }",
                &["insufficient reads clause to read field"],
            ),
            (
                "method G(k: K) returns (r: int) reads {} decreases k.F() { }",
                &[
                    "out-parameter 'r', which is subject to definite-assignment rules, could not be proved to be initialized at this return point",
                ],
            ),
            (
                "function Sel(k: K): set<K> reads k { {k} } method G(k: K) reads {} modifies Sel(k) { }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "method G() returns (r: int) reads {} { var a := new int[3]; r := Arr(a); }",
                &[],
            ),
            (
                "method G(a: array<int>) returns (r: int) requires a.Length > 0 reads {} { r := a[0]; }",
                &["insufficient reads clause to read array element"],
            ),
            (
                "method G(k: K, x: int := k.F()) reads {} { }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "method G(k: K) reads {} { print k.F(); }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "method N(k: K) { } method G(k: K) reads k { N(k); }",
                &["insufficient reads clause to call"],
            ),
            (
                "method N(k: K) reads {} { } method G(k: K) reads k { N(k); }",
                &[],
            ),
            (
                "method G(k: K) reads {} { var i := 0; while i < 3 { i := i + 1; var x := k.F(); } }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "method G(f: int ~> int) returns (r: int) requires f.requires(3) reads f.reads(3) { r := f(3); }",
                &[],
            ),
        ],
    );
}

/// The `reads` clause of the function is a clause of the method only with the option.
#[test]
fn a_by_method_body_has_a_reads_clause_only_with_the_option() {
    same_as_dafny(
        "--reads-clauses-on-methods:false",
        &[(
            "class Cell { var z: int } function G(c: Cell): int { 0 } by method { var x := c.z; return 0; }",
            &[],
        )],
    );
}

/// The clauses of one kind are all known in the checks of what they read.
#[test]
fn reads_checks_come_after_the_clauses_of_the_same_kind() {
    const CLASS: &str = "class Rep { ghost var Repr: set<object> \
        ghost predicate Valid() reads this, Repr { this in Repr } ";
    let own = |member: &str| format!("{CLASS}{member} }}");
    let valid_function = own("function F(): int requires Valid() reads Repr { 0 }");
    let valid_method = own("method M() requires Valid() reads Repr { }");
    let not_self_framing = own("function H(): int reads Repr { 0 }");
    let field = "insufficient reads clause to read field";
    let call = "insufficient reads clause to invoke function";
    let node = "class Node { var n: Node? var z: int predicate V() reads this { z > 0 } } ";
    let lambda = |value: &str| format!("{node}function A(): Node ~> int {{ {value} }}");
    same_as_dafny(
        "--reads-clauses-on-methods:true",
        &[
            (&valid_function, &[]),
            (&valid_method, &[]),
            (&not_self_framing, &[field]),
            (&lambda("(x: Node) reads x, x.n => x.z"), &[]),
            (&lambda("(x: Node) reads x.n => 0"), &[field]),
            (&lambda("(x: Node) requires x.V() reads x => x.z"), &[]),
            (&lambda("(x: Node) requires x.V() => 1"), &[call]),
        ],
    );
}

/// `f.requires(x)` and `f.reads(x)` read the same as `f(x)`, also with parentheses. Only with
/// parentheses, Dafny does not know that a `-->` reads nothing.
#[test]
fn the_members_of_a_function_value_read_the_same_as_its_call() {
    same_as_dafny(
        "--reads-clauses-on-methods:false",
        &[
            (
                "ghost function A1(f: int ~> int, a: int): bool { (f.requires)(a) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "ghost function A2(f: int ~> int, a: int): bool { f.requires(a) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "ghost function A3(f: int ~> int, a: int): bool requires f.requires(a) reads f.reads(a) { (f.requires)(a) }",
                &[],
            ),
            (
                "ghost function A5(f: int --> int, a: int): bool { (f.requires)(a) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "lemma L(f: int ~> int, a: int) requires (f.requires)(a) ensures f.requires(a) { }",
                &[],
            ),
            (
                "ghost function A6(f: int ~> int, a: int): set<object?> { (f.reads)(a) }",
                &[
                    "function precondition could not be proved",
                    "insufficient reads clause to invoke function",
                ],
            ),
            (
                "ghost function A7(f: int ~> int, a: int): set<object?> requires f.requires(a) reads f.reads(a) { (f.reads)(a) }",
                &[],
            ),
            (
                "ghost function A8(f: int -> int, a: int): set<object?> { (f.reads)(a) }",
                &[],
            ),
            (
                "ghost function B1(f: int ~> int): bool requires f.requires(1) { true }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "ghost function B2(f: int ~> int): bool reads f.reads(1) requires f.requires(1) { true }",
                &[],
            ),
            (
                "ghost function B3(f: int --> int): bool requires f.requires(1) { true }",
                &[],
            ),
            (
                "ghost function B4(f: int ~> int): bool ensures B4(f) ==> f.requires(1) { false }",
                &[],
            ),
            (
                "ghost function B5(f: int ~> int): bool reads * requires f.requires(1) { true }",
                &[],
            ),
            ("lemma B6(f: int ~> int) requires f.requires(1) { }", &[]),
            (
                "ghost function B7(f: () ~> int): bool requires f.requires() { true }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "ghost function B8(f: (int, int) ~> int): bool requires f.requires(1, 2) { true }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "ghost const B9: int := (var f: int ~> int := x => x; if f.requires(1) then 1 else 0)",
                &[],
            ),
            (
                "type B10 = f: int ~> int | f.requires(1) witness *",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "ghost function A1(f: int --> int, a: int): bool { f.requires(a) }",
                &[],
            ),
            (
                "ghost function A2(f: int --> int, a: int): bool { (f.requires)(a) }",
                &["insufficient reads clause to invoke function"],
            ),
            (
                "ghost function A3(f: int --> int, a: int): bool requires (f.requires)(a) { true }",
                &[],
            ),
            (
                "ghost function A4(f: int --> int, a: int): bool requires f.requires(a) { (f.requires)(a) }",
                &[],
            ),
            (
                "ghost function A5(f: int --> int, a: int): bool { f.reads(a) == {} }",
                &[],
            ),
            (
                "ghost function A6(f: int --> int, a: int): bool { (f.reads)(a) == {} }",
                &["function precondition could not be proved"],
            ),
            (
                "ghost function A7(f: int --> int, a: int): bool requires f.requires(a) { f.reads(a) == {} }",
                &[],
            ),
            (
                "ghost function A8(f: int --> int, a: int): bool requires f.requires(a) { (f.reads)(a) == {} }",
                &[],
            ),
            (
                "ghost function A9(f: int -> int, a: int): bool { (f.requires)(a) }",
                &[],
            ),
            (
                "ghost function B1(f: int -> int, a: int): bool { f.reads(a) == {} }",
                &[],
            ),
            (
                "ghost function B2(f: int --> int, a: int): bool { f.requires(a) && f.requires(a + 1) }",
                &[],
            ),
            (
                "ghost function B3(f: int --> int, a: int): bool requires f.requires(a) { f.requires(a + 1) }",
                &[],
            ),
            (
                "ghost function B4(f: int --> int, a: int): bool { f.requires(a) ==> f(a) == f(a) }",
                &[],
            ),
            (
                "ghost function B5(f: int --> int, a: int): bool requires f.requires(a) ==> true { true }",
                &[],
            ),
            (
                "ghost function B6(f: int --> int, a: int): bool { assert f.reads(a) == {} by { assume {:axiom} f.requires(a); } true }",
                &[],
            ),
        ],
    );
}

/// An argument of type `-->` reads nothing, whatever the form of the `reads` clause is.
#[test]
fn arguments_that_read_nothing_need_no_reads_clause() {
    const CALLEES: &str = "function Ap(f: int ~> int, x: int): int \
        reads f.reads(x) requires f.requires(x) { f(x) } \
        function Both(f: int ~> int, x: int): int \
        reads f.reads(x), f.reads(x + 1) requires f.requires(x) && f.requires(x + 1) { f(x) } \
        function Union(f: int ~> int, x: int): int \
        requires f.requires(x) reads set o | o in f.reads(x) { f(x) } ";
    let call = "insufficient reads clause to invoke function";
    for (code, expected) in [
        (
            "function A(f: int --> int): int requires f.requires(2) { Ap(f, 2) }",
            &[][..],
        ),
        (
            "function B(f: int --> int): int requires f.requires(2) && f.requires(3) { Both(f, 2) }",
            &[],
        ),
        (
            "function U(f: int --> int): int requires f.requires(2) { Union(f, 2) }",
            &[],
        ),
        (
            "function D(f: int ~> int): int requires f.requires(2) && f.reads(2) == {} { Ap(f, 2) }",
            &[],
        ),
        (
            "function E(f: int ~> int): int reads f.reads(2) requires f.requires(2) { Ap(f, 2) }",
            &[],
        ),
        (
            "function F(f: int ~> int): int reads f.reads(1) requires f.requires(2) { Ap(f, 2) }",
            &["function precondition could not be proved", call],
        ),
    ] {
        let program = format!("{CALLEES}{code}");
        same_as_dafny("--reads-clauses-on-methods:false", &[(&program, expected)]);
    }
}

/// A failed check is a fact for the later checks, but not if it is in the condition of a statement.
#[test]
fn a_reads_check_hides_the_same_check_after_it() {
    let read = "insufficient reads clause to invoke function";
    for (code, expected) in [
        ("method A(c: K) reads {} { if c.F() == c.F() { } }", 1),
        (
            "method P(i: int, j: int) { } method A(c: K) reads {} { P(c.F(), c.F()); }",
            1,
        ),
        ("method A(c: K) reads {} { var x := c.F() + c.F(); }", 1),
        ("method A(c: K) reads {} { assert c.F() == c.F(); }", 2),
        ("method A(c: K) reads {} { print c.F() + c.F(); }", 2),
        ("method A(c: K) reads {} { expect c.F() == c.F(); }", 2),
        (
            "method A(c: K) reads {} { assert c.F() == 1; assert c.F() == 1; }",
            2,
        ),
        (
            "function A(c: K): int { if c.F() == c.F() then 1 else 2 }",
            1,
        ),
        (
            "lemma Q(i: int, j: int) { } function A(c: K): int { Q(c.F(), c.F()); 1 }",
            1,
        ),
        ("function A(c: K): int { var x := c.F() + c.F(); x }", 1),
        (
            "function A(c: K): int { assume {:axiom} c.F() == c.F(); 1 }",
            2,
        ),
        ("function A(c: K): int { assert c.F() == c.F(); c.F() }", 3),
        (
            "function A(f: int ~> int): int requires f.requires(1) { f(1) + f(1) }",
            1,
        ),
        ("function A(c: K): int requires c.F() == c.F() { c.F() }", 1),
    ] {
        let errors = errors(code, "--reads-clauses-on-methods");
        let count = errors.iter().filter(|e| *e == read).count();
        assert_eq!(count, expected, "{code}\n{errors:#?}");
    }
}

/// A fact about a bound variable, such as "the argument is allocated", stays below its binder. As a
/// fact about all objects it would contradict `new`. Dafny reports the postcondition in each row.
#[test]
fn no_fact_about_a_bound_variable_leaves_its_scope() {
    const CLASS: &str =
        "class C { var v: int constructor () { } function F(): int reads this { v } }
function S(c: C): int reads c { c.v }
method K(f: C ~> int) { }";
    for program in [
        "method M() ensures false { ghost var f := (x: C) reads x => S(x); var c := new C(); }",
        "method M() ensures false { ghost var f := (x: C) reads x => x.F(); var c := new C(); }",
        "method M() ensures false { ghost var f := (x: C) reads x requires S(x) > 0 => 1; var c := new C(); }",
        "method M() ensures false { ghost var f := (x: C) reads if S(x) > 0 then {x} else {x} => 1; var c := new C(); }",
        "method M() ensures false { K((x: C) reads x => S(x)); var c := new C(); }",
        "method M() ensures false { ghost var s := iset x: C | S(x) > 0; var c := new C(); }",
        "method M() ensures false { ghost var s := iset x: C | true :: S(x); var c := new C(); }",
        "method M(t: set<C>) ensures false { ghost var s := set x: C | x in t && S(x) > 0 :: S(x); var c := new C(); }",
        "method M(t: set<C>) ensures false { ghost var s := map x: C | x in t :: S(x); var c := new C(); }",
        "method M() ensures false { ghost var s := imap x: C | S(x) > 0 :: S(x); var c := new C(); }",
        "method M(t: seq<C>) ensures false { ghost var s := seq(|t|, i requires 0 <= i < |t| reads t => S(t[i])); var c := new C(); }",
        "method M() ensures false { ghost var s := seq(3, i => ((x: C) reads x => S(x))); var c := new C(); }",
        "method M() ensures false { ghost var b := forall x: C :: S(x) == S(x); var c := new C(); }",
        "method M() ensures false { ghost var b := exists x: C :: S(x) == 1; var c := new C(); }",
        "method M() ensures false { forall x: C ensures S(x) == S(x) { } var c := new C(); }",
        "method M() ensures false { forall x: C | S(x) > 0 ensures x.F() > 0 { } var c := new C(); }",
        "method M(d: C) ensures false { ghost var b := var x: C :| S(x) == S(x); S(x); var c := new C(); }",
        "method M(d: C) ensures false { ghost var x: C :| S(x) == S(x); var c := new C(); }",
        "method M(g: C ~> int) requires forall x: C :: g.requires(x) ensures false { ghost var f := (x: C) reads g.reads(x) => g(x); var c := new C(); }",
        "method M(g: C ~> int) requires forall x: C :: g.requires(x) ensures false { ghost var f := (x: C) reads g.reads(x), x => g(x) + S(x); var c := new C(); }",
        "function G(): int ensures false { var f := (x: C) reads x => S(x); 1 }",
        "iterator I() ensures false { ghost var f := (x: C) reads x => S(x); var c := new C(); }",
    ] {
        let opts = parse_cli_args(["verify", "--no-cache", "--allow-warnings", "--stdin"])
            .expect("parse opts");
        let mut out = Vec::new();
        run_with_options(&opts, Some(format!("{CLASS}\n{program}")), &mut out);
        let output = String::from_utf8(out).expect("text");
        assert!(
            output.contains("Error: a postcondition could not be proved on this return path"),
            "{program}\n{output}"
        );
    }
}

/// The object and the arguments are checked also if the function does not read the heap.
#[test]
fn a_call_without_a_heap_has_the_checks_of_its_values() {
    const CLASS: &str = "class O { constructor () { } ghost predicate Q() { true } static ghost predicate P(c: O) { true } static ghost predicate R(s: seq<O>) { true } }";
    for (code, expected) in [
        (
            "method B() { label L: var c := new O(); ghost var z := old@L(O.P(c)); }",
            vec![
                "argument could not be proved to be allocated in the state in which the function is invoked",
            ],
        ),
        (
            "method B() { var c := new O(); ghost var z := old(O.P(c)); }",
            vec![
                "argument could not be proved to be allocated in the state in which the function is invoked",
            ],
        ),
        (
            "method B() { var c := new O(); ghost var z := old(c.Q()); }",
            vec![
                "receiver argument could not be proved to be allocated in the state in which the function is invoked",
            ],
        ),
        (
            "method B(c: O) { ghost var z := old(O.P(c)) && old(c.Q()); }",
            vec![],
        ),
        (
            "method B() { var c := new O(); ghost var z := old(O.R([c])); }",
            vec![
                "argument could not be proved to be allocated in the state in which the function is invoked",
            ],
        ),
        (
            "method B(c: O?) { ghost var z := c.Q(); }",
            vec!["target object could not be proved to be non-null"],
        ),
        (
            "method B(c: O?) { ghost var z := old(c.Q()); }",
            vec!["target object could not be proved to be non-null"],
        ),
        (
            "method B() { var c := new O(); ghost var z := O.P(c) && c.Q(); }",
            vec![],
        ),
    ] {
        let program = format!("{CLASS}\n{code}");
        assert_eq!(
            errors(&program, "--reads-clauses-on-methods:false"),
            expected,
            "{code}"
        );
    }
}

/// A check that always holds needs no query, but its procedure counts and is in the log.
#[test]
fn checks_that_always_hold_count() {
    for (program, names) in [
        (
            "class C { var v: int function V(): int reads this { v } function T(): int reads this { V() } }",
            vec!["C.V", "C.T"],
        ),
        (
            "class C { var v: int function V(): int reads this { v } function F(): int reads * { V() } }",
            vec!["C.V", "C.F"],
        ),
        (
            "class C { var v: int function F(): int reads * { v } }",
            vec!["C.F"],
        ),
        (
            "class C { var v: int function V(): int reads this { v } function G(): int reads this { V() } function H(c: C): int reads c, this { c.V() } }",
            vec!["C.V", "C.G", "C.H"],
        ),
        // There is no check for `reads {}`.
        (
            "class C { function Z(): int reads {} { 1 } function Y(): int reads this { Z() } function W(): int reads this`w { w } var w: int }",
            vec!["C.W"],
        ),
    ] {
        let opts = parse_cli_args(["verify", "--no-cache", "--stdin", "--log-format", "text"])
            .expect("parse opts");
        let mut out = Vec::new();
        run_with_options(&opts, Some(program.to_owned()), &mut out);
        let output = String::from_utf8(out).expect("text");
        let logged: Vec<&str> = (output.lines())
            .filter_map(|line| {
                line.strip_prefix("Results for ")?
                    .strip_suffix(" (well-formedness)")
            })
            .collect();
        assert_eq!(logged, names, "{program}\n{output}");
        assert!(
            output.contains(&format!("{} verified, 0 errors", names.len())),
            "{program}\n{output}"
        );
    }
}

/// The lines with an error of Dafny 4.11.0 for a file in the folder of the fixtures.
fn lines_with_errors(name: &str) -> Vec<u32> {
    let folder = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    let file = folder.join(name).to_string_lossy().into_owned();
    let args = ["verify", "--no-cache", "--show-snippets:false", &file];
    let opts = parse_cli_args(args.map(str::to_owned)).expect("parse opts");
    let mut out = Vec::new();
    run_with_options(&opts, None, &mut out);
    let output = String::from_utf8(out).expect("text");
    let mut lines: Vec<u32> = (output.lines())
        .filter(|line| line.contains(": Error: "))
        .filter_map(|line| line.split_once(".dfy(")?.1.split_once(',')?.0.parse().ok())
        .collect();
    lines.sort_unstable();
    lines.dedup();
    lines
}

/// A function of type `->` or `-->` keeps what its type says where it becomes a value of type `~>`.
#[test]
fn a_wider_arrow_type_keeps_the_facts_of_the_function() {
    let expected = [35, 36, 38, 40, 41, 42, 43];
    assert_eq!(lines_with_errors("function_values_widened.dfy"), expected);
}

/// The reads checks of a precondition know all that Dafny assumes on the path to the check.
#[test]
fn reads_checks_of_a_precondition_know_the_clause() {
    let expected = [
        6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 25, 28, 30, 31,
    ];
    assert_eq!(
        lines_with_errors("function_values_in_clauses.dfy"),
        expected
    );
}

/// Pure type constraints inside a binder must not fold into the guard of later `#canCall` checks.
#[test]
fn type_facts_do_not_block_can_call_in_lambda_requires() {
    const SRC: &str = r"datatype List<A> = Nil | Cons(head: A, tail: List<A>)
datatype Tree<A> = Branch(val: A, trees: List<Tree<A>>)
ghost function ListData(xs: List): set
  ensures forall x :: x in ListData(xs) ==> x < xs
{
  match xs
  case Nil => {}
  case Cons(x, xs) => {x} + ListData(xs)
}
ghost function TreeData(t0: Tree): set
  ensures forall t :: t in TreeData(t0) ==> t < t0
{
  var Branch(x, ts) := t0;
  {x} + set t, y | t in ListData(ts) && y in TreeData(t) :: y
}
ghost predicate PreY<A, B>(f: A --> B, s: set<A>) {
  forall x :: x in s ==> f.requires(x)
}
function MapY<A, B>(xs: List<A>, f: A --> B): List<B>
  requires PreY(f, ListData(xs))
  decreases xs
{
  match xs
  case Nil => Nil
  case Cons(x, xs) => Cons(f(x), MapY(xs, f))
}
function TreeMapY<A, B>(t0: Tree<A>, f: A --> B): Tree<B>
  requires PreY(f, TreeData(t0))
  decreases t0
{
  var Branch(x, ts) := t0;
  Branch(f(x), MapY(ts, t requires t in ListData(ts) && PreY(f, TreeData(t)) => TreeMapY(t, f)))
}
";
    let opts = parse_cli_args([
        "verify",
        "--no-cache",
        "--allow-warnings",
        "--verification-time-limit",
        "10",
        "--stdin",
    ])
    .expect("parse opts");
    let mut out = Vec::new();
    let code = run_with_options(&opts, Some(SRC.to_owned()), &mut out);
    let output = String::from_utf8(out).expect("text");
    assert_eq!(code, bayleaf_core::ExitValue::Success, "{output}");
    assert!(
        output.contains("5 verified, 0 errors"),
        "expected 5 verified, 0 errors:\n{output}"
    );
}
