//! Ghost values in compiled code. All texts and positions are the output of Dafny 4.11.0.

mod support;

use support::check;

#[test]
fn ghost_witnesses_are_not_compiled() {
    check(
        false,
        &[
        (
            "type G<A,B> = f: A -> B | true witness (W<A,B>)
ghost function W<A,B>(a: A): B",
            &["1,40: a ghost function is allowed only in specification contexts"],
        ),
        (
            "type G<A,B> = f: A -> B | true ghost witness (W<A,B>)
ghost function W<A,B>(a: A): B",
            &["1,17: formal type parameter 'A' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'A' as '-A' or '!A')"],
        ),
        (
            "type G<A(0),B(0)> = f: A -> B | true ghost witness (W<A,B>)
ghost function W<A,B>(a: A): B
method M() { var x: nat := true; }",
            &["3,24: RHS (of type bool) not assignable to LHS (of type nat)"],
        ),
        (
            "type G<!A,B> = f: A -> B | true witness (W<A,B>)
ghost function W<A,B>(a: A): B",
            &["1,41: a ghost function is allowed only in specification contexts"],
        ),
        (
            "ghost function W(a: int): int { a }
method M() { var f := W; print f; var g: int -> int := W; }
datatype D = D(x: int) { ghost function F(): int { 1 } ghost const c: int }
method N(d: D) { var f := d.F; var x := d.c; print [d.F]; }
const h: int -> int := W
newtype Q = x: int | true witness (W)(0)
function G(): int -> int { W }",
            &["2,31: ghost variables such as f are allowed only in specification contexts. f was inferred to be ghost based on its declaration or initialization.", "4,54: a ghost function is allowed only in specification contexts", "5,23: a ghost function is allowed only in specification contexts", "6,35: a ghost function is allowed only in specification contexts", "7,27: a ghost function is allowed only in specification contexts"],
        ),
        (
            "ghost function W(a: int): int { a }
ghost const c := 1
type A = x: int | true witness W(0)
type B = x: int | true witness c
type D = x: int | true ghost witness c
newtype E = x: int | true witness c
newtype F = x: int | true witness W(1)
newtype G = x: int | true ghost witness W(1)
type H = x: int | true witness (if forall y: int :: y >= y then 1 else 2)
type I<T> = x: int | true witness (var s: iset<int> := iset y: int {:trigger W(y)} | y == W(y) :: 1; 1)
type J = x: ORDINAL | true witness (0 as ORDINAL)
type K = x: int | true witness (var z :| z > 3; z)",
            &["3,32: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)", "4,31: a ghost const field is allowed only in specification contexts", "6,34: a ghost const field is allowed only in specification contexts", "7,35: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)", "9,35: quantifiers in non-ghost contexts must be compilable, but Dafny's heuristics can't figure out how to produce or compile a bounded set of values for 'y'"],
        ),
        ],
    );
}

#[test]
fn uses_of_ghost_members_are_reported_at_the_member() {
    check(
        false,
        &[
        (
            "ghost predicate P(x: int) { true }
least predicate L(x: int) { true }
twostate predicate T(x: int) { true }
twostate function TF(x: int): int { 1 }
function G(ghost x: int): int { 1 }
predicate GP(ghost x: int) { true }
method M() { print P; print P(1); print L; print L(1); print L#[1](1); print TF(1); print T(1); print G; print GP; print TF; }",
            &["7,19: a ghost predicate is allowed only in specification contexts", "7,29: a call to a ghost predicate is allowed only in specification contexts (consider declaring the predicate without the 'ghost' keyword)", "7,40: a least predicate is allowed only in specification contexts", "7,50: a call to a least predicate is allowed only in specification contexts", "7,66: a call to a prefix predicate is allowed only in specification contexts", "7,79: a call to a twostate function is allowed only in specification contexts", "7,91: a call to a twostate predicate is allowed only in specification contexts", "7,102: a function with ghost parameters can be used as a value only in specification contexts", "7,111: a predicate with ghost parameters can be used as a value only in specification contexts", "7,121: a twostate function is allowed only in specification contexts"],
        ),
        (
            "class C { ghost var g: int  var h: int ghost const k: int := 1 static ghost const s: int := 2 ghost function F(): int { 1 } ghost predicate P() { true } static ghost function S(): int { 1 } }
method M(c: C) { print c.g; print c.h; print c.k; print C.s; print c.F; print c.F(); print c.P; print c.P(); print C.S; print C.S(); }",
            &["2,25: a ghost field is allowed only in specification contexts", "2,47: a ghost const field is allowed only in specification contexts", "2,58: a ghost const field is allowed only in specification contexts", "2,69: a ghost function is allowed only in specification contexts", "2,81: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)", "2,93: a ghost predicate is allowed only in specification contexts", "2,105: a call to a ghost predicate is allowed only in specification contexts (consider declaring the predicate without the 'ghost' keyword)", "2,117: a ghost function is allowed only in specification contexts", "2,129: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)"],
        ),
        (
            "datatype D = A(ghost x: int, y: int) | ghost B(z: int) | C { ghost const k: int := 1 ghost function F(): int { 1 } }
method M(d: D) requires d.A? { print d.x; print d.y; print d.k; print d.F; print d.F(); print d.B?; print d.A?; print (ghost 1, 2).0; }
method N(d: D) { print d.z; }
method O(d: D) { print B(1); print D.B(2); }
trait T { ghost var tv: int ghost const tc: int ghost function TF(): int }
method Q(t: T) { print t.tv, t.tc, t.TF, t.TF(); }
newtype W = int { ghost const wc: int := 1 ghost function WF(): int { 1 } }
method R(w: W) { print w.wc, w.WF, w.WF(); }",
            &["2,39: a ghost field is allowed only in specification contexts", "2,61: a ghost const field is allowed only in specification contexts", "2,72: a ghost function is allowed only in specification contexts", "2,84: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)", "2,96: a ghost discriminator is allowed only in specification contexts", "2,131: a ghost field is allowed only in specification contexts", "3,25: field 'z' can be used only in specification contexts", "4,23: ghost constructor is allowed only in specification contexts", "4,37: ghost constructor is allowed only in specification contexts", "6,25: a ghost field is allowed only in specification contexts", "6,31: a ghost const field is allowed only in specification contexts", "6,37: a ghost function is allowed only in specification contexts", "6,45: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)", "8,25: a ghost const field is allowed only in specification contexts", "8,31: a ghost function is allowed only in specification contexts", "8,39: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)"],
        ),
        (
            "function G<T>(ghost x: T): int { 1 }
ghost function H<T>(x: T): int { 1 }
class C<U> { static ghost function S<T>(x: T): int { 1 } ghost function F<T>(x: T): int { 1 } }
method M(c: C<int>) { print H<int>; print H<int>(1); print H(1); print C<int>.S<bool>; print C<int>.S<bool>(true); print c.F<int>; print c.F<int>(2); print c . F ( 3 ); print H(x := 1); print (H)(1); print (c).F((1)); }",
            &["4,28: a ghost function is allowed only in specification contexts", "4,48: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)", "4,60: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)", "4,78: a ghost function is allowed only in specification contexts", "4,107: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)", "4,123: a ghost function is allowed only in specification contexts", "4,145: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)", "4,162: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)", "4,176: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)", "4,193: a ghost function is allowed only in specification contexts", "4,211: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)"],
        ),
        ],
    );
}

#[test]
fn ghost_guards_make_their_statements_ghost() {
    check(
        false,
        &[
        (
            "ghost predicate P(x: int) { true }
method M(z: int) { if P(z) { } if P(z) { ghost var x := 1; } while P(z) decreases z { } if { case P(z) => } match P(z) { case true => case false => } }",
            &[],
        ),
        (
            "ghost predicate P(x: int) { true }
method M(z: int) returns (r: int) { if P(z) { r := 1; } }",
            &["2,48: assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context; e.g., it may be guarded by a specification-only expression"],
        ),
        (
            "ghost predicate P(x: int) { true }
method M(z: int) returns (r: int) { if y :| 0 <= y < 9 && P(y) { r := 1; } if y :| 0 <= y < 9 && P(y) { } }",
            &["2,67: assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context; e.g., it may be guarded by a specification-only expression"],
        ),
        (
            "ghost predicate P(x: int) { true }
method M(s: set<int>) returns (r: int) requires s != {} { var p := var e :| e in s && P(e); true; r := if p then 1 else 2; }",
            &[],
        ),
        (
            "ghost predicate P(x: int) { true }
method M(s: set<int>) returns (r: int) requires s != {} { var p := var e :| e in s && P(e); e; r := p; }",
            &["2,100: ghost variables such as p are allowed only in specification contexts. p was inferred to be ghost based on its declaration or initialization."],
        ),
        (
            "ghost predicate P(x: int) { true }
method M(s: set<int>) returns (r: int) requires s != {} { var e :| e in s && P(e); r := e; r :| r in s && P(r); }",
            &["2,62: non-ghost variable cannot be assigned a value that depends on a ghost", "2,91: non-ghost variable cannot be assigned a value that depends on a ghost"],
        ),
        (
            "ghost predicate P(x: int) { true }
method M(s: set<int>) returns (r: int) requires s != {} { r := var e :| e in s && P(e); 1; print var e :| e in s && P(e); 1; }",
            &["2,83: a call to a ghost predicate is allowed only in specification contexts (consider declaring the predicate without the 'ghost' keyword)", "2,117: a call to a ghost predicate is allowed only in specification contexts (consider declaring the predicate without the 'ghost' keyword)"],
        ),
        (
            "method M() { var (y) := (ghost 123); ghost var g := y; }",
            &[],
        ),
        (
            "method M() { var (y, z) := (ghost 123, 4); ghost var g := y; var h := z; var k := y; }",
            &[],
        ),
        (
            "datatype D = D(ghost x: int, y: int)
method M(d: D) { var D(a, b) := d; ghost var g := a; var h := b; h := a; match d { case D(p, q) => h := q; h := p; } h := match d case D(p, q) => p; }",
            &["2,70: ghost variables such as a are allowed only in specification contexts. a was inferred to be ghost based on its declaration or initialization.", "2,112: ghost variables such as p are allowed only in specification contexts. p was inferred to be ghost based on its declaration or initialization.", "2,146: ghost variables such as p are allowed only in specification contexts. p was inferred to be ghost based on its declaration or initialization."],
        ),
        (
            "datatype D = D(ghost x: int)
method M(d: D) { var D(a) := d; var h := a; var i := var D(a) := d; a; print i; match d { case D(1) => case D(_) => } }",
            &["2,77: ghost variables such as i are allowed only in specification contexts. i was inferred to be ghost based on its declaration or initialization."],
        ),
        (
            "ghost predicate P(x: int) { true }
class C { var f: int ghost var g: int }
method M(s: set<int>, c: C, a: array<int>) requires s != {} && a.Length > 0 modifies c, a { var e, f :| e in s && P(f); ghost var h :| P(h); c.f :| P(c.f); a[0] :| P(a[0]); c.g :| P(c.g); c.g, c.f :| P(c.g + c.f); var ghost_ : int; print e; }",
            &["3,143: an assign-such-that statement (without an 'assume' clause) currently only supports local-variable LHSs", "3,157: an assign-such-that statement (without an 'assume' clause) currently only supports local-variable LHSs", "3,175: an assign-such-that statement (without an 'assume' clause) currently only supports local-variable LHSs", "3,190: an assign-such-that statement (without an 'assume' clause) currently only supports local-variable LHSs", "3,195: an assign-such-that statement (without an 'assume' clause) currently only supports local-variable LHSs"],
        ),
        ],
    );
}
