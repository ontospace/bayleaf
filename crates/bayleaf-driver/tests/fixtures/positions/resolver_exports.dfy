module A {
  export X provides M
  export X provides N
  method M() { }
  method N() { }
  method {:rlimit 10} {:resource_limit 10000} O() { }
}
