method Equality() {
  var c := (2, ghost 5);
  print MkP(c, c);
}

datatype P<T(==)> = MkP(0: T, 1: T)
