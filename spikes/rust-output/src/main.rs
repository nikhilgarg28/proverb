//! Fixture printer for the experiment in README.md. Run inputs.py first for
//! the real compiler checks, then output.py for packaging, formatting and
//! testing. This binary alone checks names and types only.

mod bridge;
mod code;
mod items;
mod names;
mod packages;
mod types;
mod world;

use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let done = match args.as_slice() {
        [package, out] => world::load_package(package.as_ref(), true)
            .and_then(|world| packages::write(&world, out.as_ref())),
        _ => {
            eprintln!("usage: readable-rust <package> <folder for the Rust>");
            return ExitCode::from(2);
        }
    };
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{}: {e}", args[0]);
            ExitCode::FAILURE
        }
    }
}
