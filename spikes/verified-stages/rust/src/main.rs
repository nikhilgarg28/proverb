//! Prints an accepted Proverb program as Rust source.
//!
//!     to-rust program.prvb > program.rs
//!
//! The program must pass every check the compiler has; only then do its
//! contracts hold, and only then may its proofs be left out. What Rust has
//! no form for is an error that names the construct and its line. The
//! layout is left to `rustfmt`.

mod code;
mod items;
mod names;
mod types;
mod world;

use std::process::ExitCode;

fn main() -> ExitCode {
    let Some(path) = std::env::args().nth(1) else {
        eprintln!("usage: to-rust <program.prvb>");
        return ExitCode::from(2);
    };
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("{path}: {e}");
            return ExitCode::FAILURE;
        }
    };
    match world::load(&text).and_then(|world| items::program(&world)) {
        Ok(rust) => {
            print!("{rust}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{path}: {e}");
            ExitCode::FAILURE
        }
    }
}
