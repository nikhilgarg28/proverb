//! The toolchain's checked standard library (`core.syntax.decls`), as
//! `proverb_sysroot` keeps it: made once per compiler source and stored, so
//! no build checks the standard library again. A build that finds none
//! stored for this compiler makes it first.

use crate::pipeline::{Failure, Result};
use proverb_sysroot::Library;
use std::process::ExitCode;
use std::sync::Arc;

/// The checked standard library for this target.
pub fn load(target: proverb_target::Target) -> Result<Arc<Library>> {
    load_observed(target, &proverb_sysroot::Startup::default())
}

pub fn load_observed(
    target: proverb_target::Target,
    trace: &proverb_sysroot::Startup<'_>,
) -> Result<Arc<Library>> {
    proverb_sysroot::ensure_observed(
        target,
        &mut |warning| eprintln!("warning: {warning}"),
        trace,
    )
    .map_err(|e| {
        Failure::new(
            903,
            format!("the toolchain's standard library cannot be made: {e}"),
            "Please report this compiler bug with the program.",
        )
    })
}

/// `proverb std build`: make and store the libraries for every supported
/// target, replacing any stored ones. A build makes a missing library by
/// itself; this is for preparing a toolchain directory ahead of use.
pub fn command(args: &[String]) -> ExitCode {
    if args.first().map(String::as_str) != Some("build") || args.len() > 1 {
        eprintln!("usage: proverb std build");
        return ExitCode::from(2);
    }
    for target in proverb_sysroot::TARGETS {
        match proverb_sysroot::rebuild(target) {
            Ok((path, size)) => eprintln!("Built {} ({} KiB)", path.display(), size / 1024),
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::FAILURE;
            }
        }
    }
    ExitCode::SUCCESS
}
