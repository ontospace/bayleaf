//! Link the same arithmetic engine as the Dafny oracle while retaining
//! the checked SMT-LIB loader from the current Rust bindings.

fn main() {
    z3_src::build().print_cargo_metadata();
}
