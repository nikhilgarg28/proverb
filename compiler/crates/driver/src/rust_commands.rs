//! `proverb cargo` and `proverb bridge`: commands about the Rust crates of a program.

use crate::build_options::{Mode, Options};
use crate::exit::ExitCode;
use crate::manifest::Resolution;
use crate::pipeline::{self, Result};
use crate::rust_bridge::Bridge;

const CARGO: &str = "\
usage: proverb cargo tree [<option of cargo>..]
       proverb cargo update [<option of cargo>..]

Run Cargo's own command on the Rust crates of the package in this folder, with
the Cargo that Proverb uses. `update` changes the `[cargo]` table of Proverb.lock.";

const BRIDGE: &str = "\
usage: proverb bridge show <path> [--manifest-path PATH] [--target <triple>] [--offline]

Print what Proverb code sees of a Rust crate that the package lists, or of a
module or item in it, such as `regex` or `regex::Regex`. Whatever has no form in
Proverb is listed with the reason.";

/// The commands of Cargo that make sense for crates that Proverb.toml lists.
/// The others edit a manifest or build one.
const COMMANDS: [&str; 2] = ["tree", "update"];

fn asks_for_help(args: &[String]) -> bool {
    matches!(args.first().map(String::as_str), Some("--help" | "-h"))
}

fn wrong(message: &str, usage: &str) -> ExitCode {
    eprintln!("error: {message}\n{usage}");
    ExitCode::from(2)
}

/// Load the package, and do something with its bridge.
fn with_bridge(options: &Options, act: impl FnOnce(&Bridge) -> Result<ExitCode>) -> ExitCode {
    let done = match Resolution::load(options) {
        Ok(Some(resolution)) => match &resolution.rust {
            Some(bridge) => act(bridge),
            None => {
                eprintln!("error: this package has no Rust crates, in `[dependencies.rust]`");
                return ExitCode::FAILURE;
            }
        },
        Ok(None) => {
            eprintln!("error: this command needs Proverb.toml");
            return ExitCode::FAILURE;
        }
        Err(error) => Err(error),
    };
    done.unwrap_or_else(|error| {
        pipeline::render_failure(&error, options);
        ExitCode::FAILURE
    })
}

pub fn cargo(args: &[String]) -> ExitCode {
    if asks_for_help(args) {
        println!("{CARGO}");
        return ExitCode::SUCCESS;
    }
    let Some(command) = args
        .first()
        .filter(|name| COMMANDS.contains(&name.as_str()))
    else {
        return wrong("`proverb cargo` takes `tree` or `update`", CARGO);
    };
    if args.iter().any(|arg| arg.starts_with("--manifest-path")) {
        return wrong("`proverb cargo` is for the package in this folder", CARGO);
    }
    let mut options = match Options::parse(Mode::Check, &[]) {
        Ok(options) => options,
        Err(error) => return wrong(&error, CARGO),
    };
    let mut ran = false;
    let code = with_bridge(&options, |bridge| {
        let status = bridge.run_cargo(args)?;
        ran = status.success();
        let code = status.code().and_then(|code| u8::try_from(code).ok());
        Ok(ExitCode::from(code.unwrap_or(1)))
    });
    if !ran || command != "update" {
        return code;
    }
    // Resolving again takes what Cargo locked into Proverb.lock.
    options.cargo_updated = true;
    with_bridge(&options, |_| Ok(ExitCode::SUCCESS))
}

pub fn bridge(args: &[String]) -> ExitCode {
    if asks_for_help(args) {
        println!("{BRIDGE}");
        return ExitCode::SUCCESS;
    }
    let (Some("show"), Some(path)) = (args.first().map(String::as_str), args.get(1)) else {
        return wrong("`proverb bridge show` needs a Rust path", BRIDGE);
    };
    if asks_for_help(&args[1..]) {
        println!("{BRIDGE}");
        return ExitCode::SUCCESS;
    }
    let options = match Options::parse(Mode::Check, &args[2..]) {
        Ok(options) => options,
        Err(error) => return wrong(&error, BRIDGE),
    };
    with_bridge(&options, |bridge| {
        print!("{}", bridge.show(path)?);
        Ok(ExitCode::SUCCESS)
    })
}
