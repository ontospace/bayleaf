use std::env;
use std::io::{self, Write as _};
use std::process::ExitCode;

use bayleaf_core::config::CliError;
use bayleaf_core::{Command, parse_cli_args};

fn report_cli_error(err: &CliError) -> ExitCode {
    let _ = io::stdout().lock().write_all(err.message.as_bytes());
    ExitCode::from(err.exit as u8)
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let opts = match parse_cli_args(&args) {
        Ok(o) => o,
        Err(e) => return report_cli_error(&e),
    };

    if opts.command == Command::Server {
        if let Err(err) = opts.validate() {
            return report_cli_error(&err);
        }
        return ExitCode::from(bayleaf_lsp::run_stdio_server(&opts) as u8);
    }

    let mut stdout = io::stdout().lock();
    bayleaf_driver::exit_when_verify_done();
    let exit = bayleaf_driver::run_with_options(&opts, None, &mut stdout);
    ExitCode::from(exit as u8)
}
