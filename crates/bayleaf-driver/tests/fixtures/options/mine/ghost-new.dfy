class C { var x: int constructor () { } constructor K() ensures true constructor J() { } }
ghost method M1() returns (c: C) { c := new C.J(); }
ghost method M2() returns (c: C) { c := new C(); }
ghost method M3() { var c := new C.K(); }
ghost method M4() { var c := new C.J(); }
ghost method M5() returns (c: C) { var d := new C(); c := d; }
ghost method M6() returns (c: C) { if true { c := new C(); } }
lemma M7() returns (c: C) { c := new C(); }
