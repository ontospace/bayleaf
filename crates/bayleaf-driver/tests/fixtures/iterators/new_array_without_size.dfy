method A() { var a := new array<int>; }
method B() { var a := new array<seq<int>>; assert a.Length >= 0; }
method C() { var a: array<int> := new array<int>; }
method D() { var a := new array2<int>; }
method E() { var a := new array<int>(); }
method F() { var a := new array?<int>; }
method H() { var a := new array2<int>(3); }
