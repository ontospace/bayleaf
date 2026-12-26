module L {
  predicate P(a: bool, b: bool) {
      a &&
    b ==>
    a
  }
}
predicate Q(a: bool, b: bool) {
      a &&
    b ==>
    a
}
