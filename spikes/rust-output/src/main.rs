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
    // These fixtures use line comments in both languages. Keep duplicate
    // occurrences distinct and avoid counting strings containing "//".
    if args.first().is_some_and(|a| a == "--comments") {
        for (i, path) in args.iter().skip(1).enumerate() {
            let text = std::fs::read_to_string(path).expect("comment audit input");
            for span in proverb_syntax::lex::lex(&text).comments {
                let line = text[..span.start as usize].matches('\n').count() + 1;
                let comment = &text[span.start as usize..span.end as usize];
                println!("COMMENT\t{i}\t{line}\t{comment}");
            }
        }
        return ExitCode::SUCCESS;
    }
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
