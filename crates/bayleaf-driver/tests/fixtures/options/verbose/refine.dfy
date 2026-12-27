abstract module Base { type T function f(): int method m() }
module Der refines Base { module T { } method f() { } ghost method m() { } type U<A(==)> }
newtype N = x | x == x
