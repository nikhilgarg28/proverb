//! The `prvb` command. So far it reads source and says what is wrong with
//! its syntax; each later stage of the compiler adds a command that prints
//! what that stage makes.

use proverb_syntax::{Source, parse, render_json, render_text};
use std::process::ExitCode;

const USAGE: &str = "\
usage: prvb <command>

  parse [--tree] [--json] <file>..   check the syntax of source files
                                     --tree prints each file's syntax tree
                                     --json prints each error as one line of JSON
  explain <code>                     what an error code means and how to fix it
";

/// The pages of `diagnostics/`, by code.
const PAGES: &[(&str, &str)] = &include!(concat!(env!("OUT_DIR"), "/pages.rs"));

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("parse") => parse_files(&args[1..]),
        Some("explain") => explain(args.get(1)),
        _ => {
            eprint!("{USAGE}");
            ExitCode::from(2)
        }
    }
}

fn parse_files(args: &[String]) -> ExitCode {
    let tree = args.iter().any(|a| a == "--tree");
    let json = args.iter().any(|a| a == "--json");
    let files: Vec<&String> = args.iter().filter(|a| !a.starts_with("--")).collect();
    if files.is_empty() {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    }
    let mut errors = 0;
    for file in files {
        let text = match std::fs::read_to_string(file) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("error: cannot read {file}: {e}");
                errors += 1;
                continue;
            }
        };
        let parsed = parse(&text);
        if tree {
            print!("{}", parsed.tree.dump(&text));
        }
        let source = Source::new(file, &text);
        for d in &parsed.diags {
            if json {
                println!("{}", render_json(&source, d));
            } else {
                eprintln!("{}", render_text(&source, d));
            }
        }
        errors += parsed.diags.len();
    }
    if errors > 0 {
        if !json {
            eprintln!("{errors} error{}", if errors == 1 { "" } else { "s" });
        }
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

fn explain(code: Option<&String>) -> ExitCode {
    let Some(code) = code else {
        eprint!("{USAGE}");
        return ExitCode::from(2);
    };
    match PAGES.iter().find(|(c, _)| c.eq_ignore_ascii_case(code)) {
        Some((_, page)) => {
            print!("{page}");
            ExitCode::SUCCESS
        }
        None => {
            eprintln!("error: there is no error code `{code}`; codes are written like P0010");
            ExitCode::FAILURE
        }
    }
}
