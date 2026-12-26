datatype DT<T(0)> = Make {
  static const b := 30
  static function G(): int { 3 }
}
module M { datatype DT<T(0)> = Make {
  static const b := 30
  static function G(): int { 3 }
}
}
method Test0() {
  var y := DT.b;
  var u := M.DT.b;
}
