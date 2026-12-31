use std::env;
use std::io;
use std::process::ExitCode;

use bayleaf_core::config::CliError;
use bayleaf_core::{Command, ExitValue, parse_cli_args};
use bayleaf_driver::{DEEP_NESTING_STACK_BYTES, allow_deep_nesting};

fn report_cli_error(err: &CliError) -> ExitCode {
    let exit = bayleaf_driver::report_cli_error(err, &mut io::stdout().lock());
    ExitCode::from(exit as u8)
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

    // Fast paths: handle --version, --help, and warm program-cache hits on the main thread
    // without allocating a DEEP_NESTING_STACK_BYTES thread.
    if matches!(
        opts.command,
        Command::Version | Command::Help | Command::Smt
    ) {
        let exit = bayleaf_driver::run_with_options(&opts, None, &mut io::stdout().lock());
        return ExitCode::from(exit as u8);
    }

    bayleaf_driver::exit_when_verify_done();
    let miss = if opts.command == Command::Verify {
        match bayleaf_driver::check_program_cache(&opts, &mut io::stdout().lock()) {
            bayleaf_driver::ProgramCacheCheck::Hit(exit) => return ExitCode::from(exit as u8),
            bayleaf_driver::ProgramCacheCheck::Miss(miss) => Some(miss),
        }
    } else {
        None
    };
    allow_deep_nesting();
    let run = move || {
        let mut out = io::stdout().lock();
        if let Some(miss) = miss {
            bayleaf_driver::run_after_program_cache_miss(miss, &mut out)
        } else {
            bayleaf_driver::run_with_options(&opts, None, &mut out)
        }
    };
    let thread = (std::thread::Builder::new())
        .name("main".to_owned())
        .stack_size(DEEP_NESTING_STACK_BYTES)
        .spawn(run);
    match thread.map(std::thread::JoinHandle::join) {
        Ok(Ok(exit)) => ExitCode::from(exit as u8),
        Ok(Err(panic)) => std::panic::resume_unwind(panic),
        Err(err) => {
            eprintln!("Error: could not start the main thread: {err}");
            ExitCode::from(ExitValue::PreprocessingError as u8)
        }
    }
}
