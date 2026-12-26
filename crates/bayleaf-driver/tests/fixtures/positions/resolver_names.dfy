module A {
  export X provides M
  method M() { }
}
module B {
  import A
}
module C {
  import A`Z
}
module D {
  trait P { static method Q() { } }
  class C extends P { static method Q() { } }
}
module E {
  method M() {
    label L: while true { break K; continue K; }
    label N: { continue N; }
  }
}
