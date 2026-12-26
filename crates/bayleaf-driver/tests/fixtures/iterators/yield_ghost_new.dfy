class A { constructor () {} }
iterator I() yields (ghost y: A?) { yield new A(); }
iterator J() yields (ghost y: A?, x: A?) { yield null, null; }
iterator K() yields (y: A?) { yield new A(); }
