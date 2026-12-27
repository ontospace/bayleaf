//! Traits whose values are not references. All texts and positions are the output of Dafny 4.11.0.

mod support;

use support::check;

#[test]
fn a_value_of_such_a_trait_is_not_an_object() {
    check(
        true,
        &[
            (
                "method N(a: array<int>, b: array2<bool>, s: seq<int>) modifies a, b { a[0] := true; b[0, 0] := 1; a[0] := s; }",
                &[
                    "1,78: boolean literal used as if it had type int",
                    "1,95: integer literal used as if it had type bool",
                    "1,99: type does not agree with element type int (got seq<int>)",
                ],
            ),
            (
                "trait T { } method N(t: T, a: array<object>) modifies a { a[0] := t; }",
                &["1,59: type does not agree with element type object (got T)"],
            ),
            (
                "trait T { } class C extends T { constructor() { } } method N(t: T, c: C, o: object) { var k: object := c; var u: T := c; var l := if true then o else c; var s := [o, c]; var x := {t, c}; var y := if true then t else c; }",
                &[
                    "1,174: set argument type must support equality (got T)",
                    "1,179: set argument type must support equality (got T)",
                ],
            ),
            (
                "trait T { } class C extends T { constructor() { } } class D extends T { constructor() { } } method N(c: C, d: D) { var y := if true then c else d; var z := [c, d]; }",
                &[],
            ),
            (
                "trait T { method M() modifies this { } function F(): int reads this { 1 } }",
                &[
                    "1,30: a modifies-clause expression must denote an object, a single field location like o`x or a`[i] of type (object, field)  (with `--referrers`), or a set/iset/multiset/seq of objects or single field locations (with `--referrers`) (instead got T)",
                    "1,63: a reads-clause expression must denote an object, a single field location like o`x or a`[i] of type (object, field)  (with `--referrers`), a set/iset/multiset/seq of objects or single field locations (with `--referrers`), or a function to a set/iset/multiset/seq of objects or single field locations (with `--referrers`) (instead got T)",
                ],
            ),
            (
                "trait T { } method M(t: T, s: set<T>) modifies t { } method N(t: T, s: set<T>) modifies s { } function F(t: T): int reads t { 1 }",
                &[
                    "1,47: a modifies-clause expression must denote an object, a single field location like o`x or a`[i] of type (object, field)  (with `--referrers`), or a set/iset/multiset/seq of objects or single field locations (with `--referrers`) (instead got T)",
                    "1,88: a modifies-clause expression must denote an object, a single field location like o`x or a`[i] of type (object, field)  (with `--referrers`), or a set/iset/multiset/seq of objects or single field locations (with `--referrers`) (instead got set<T>)",
                    "1,122: a reads-clause expression must denote an object, a single field location like o`x or a`[i] of type (object, field)  (with `--referrers`), a set/iset/multiset/seq of objects or single field locations (with `--referrers`), or a function to a set/iset/multiset/seq of objects or single field locations (with `--referrers`) (instead got T)",
                ],
            ),
            (
                "trait T { } method P(o: object) { } method N(t: T) returns (r: object) { P(t); var o: object := t; r := t; }",
                &[
                    "1,75: incorrect argument type for method in-parameter 'o' (expected object, found T)",
                    "1,93: RHS (of type T) not assignable to LHS (of type object)",
                    "1,101: RHS (of type T) not assignable to LHS (of type object)",
                ],
            ),
        ],
    );
}
