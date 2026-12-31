//! The Rust half of a crate whose modules may be written in Proverb.
//!
//!     to-rust outline <crate> foo.prvb
//!         The types and signatures of `foo`, with bodies that never return,
//!         so that Rust can read the crate before `foo` is checked. Parses only.
//!     to-rust module <crate>::foo program.prvb
//!         `foo` as Rust. The program holds `foo` and what `facade.py` says of
//!         the Rust code it uses, and must pass every check the compiler has.
//!     to-rust modules <crate>::foo,<crate>::bar program.prvb
//!         The same for several modules.
//!
//! What Rust has no form for is an error that names the construct and its
//! line. The layout is left to `rustfmt`.

/// The whole check of a resolved program, which `proverb-testkit` has but
/// doesn't export.
#[path = "../../../../compiler/crates/testkit/src/checked.rs"]
#[allow(dead_code)]
mod checked;
mod closures;
mod code;
mod items;
mod names;
mod outline;
mod types;
mod world;

/// What `closures.rs` includes names this module of the `proverb` command. It
/// keeps the places of tests, of which there are none here.
mod testing {
    #[derive(Clone)]
    pub struct Wrapper;

    impl Wrapper {
        pub fn remap(&mut self, _: &[u32], _: &dyn Fn(u32) -> u32) {}
    }

    pub type FileWrappers = std::sync::Arc<Vec<Wrapper>>;
}

use std::process::ExitCode;

fn main() -> ExitCode {
    // the checker recurses deeply
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(run)
        .expect("a thread")
        .join()
        .unwrap_or(ExitCode::FAILURE)
}

fn run() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [command, name, path] = args.as_slice() else {
        eprintln!("usage: to-rust outline|module|modules <name> <file.prvb>");
        return ExitCode::from(2);
    };
    let rust = std::fs::read_to_string(path)
        .map_err(|e| e.to_string())
        .and_then(|text| match command.as_str() {
            "outline" => outline::outline(name, &text),
            "module" => world::load(&text).and_then(|world| items::module(&world, name)),
            // after one check, each with its name before it
            "modules" => world::load(&text).and_then(|world| {
                let print = |name| Ok(format!("//@ {name}\n{}", items::module(&world, name)?));
                name.split(',').map(print).collect()
            }),
            _ => Err(format!("no command `{command}`")),
        });
    match rust {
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
