//! Prints an accepted Proverb program as Rust source.
//!
//!     to-rust program.prvb > program.rs
//!
//! The program must pass every check the compiler has; only then do its
//! contracts hold, and only then may its proofs be left out. What Rust has
//! no form for is an error that names the construct and its line. The
//! layout is left to `rustfmt`.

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
        [program] => std::fs::read_to_string(program)
            .map_err(|e| e.to_string())
            .and_then(|text| world::load(&text))
            .and_then(|world| items::program(&world))
            .map(|rust| print!("{rust}")),
        [package, out] => world::load_package(package.as_ref(), true)
            .and_then(|world| packages::write(&world, out.as_ref())),
        _ => {
            eprintln!("usage: readable-rust <program.prvb>\n       readable-rust <package> <folder for the Rust>");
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
