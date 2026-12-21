use std::env;
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    bayleaf_driver::exit_when_verify_done();
    let exit = bayleaf_driver::run(args);
    ExitCode::from(exit as u8)
}
