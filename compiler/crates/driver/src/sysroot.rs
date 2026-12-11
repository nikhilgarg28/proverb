//! The toolchain's checked standard library (`core.syntax.decls`), as
//! `proverb_sysroot` keeps it: made once per compiler source and stored, so
//! no build checks the standard library again. A build that finds none
//! stored for this compiler makes it first.

use crate::pipeline::{Failure, Result};
use proverb_sysroot::Library;
use std::process::ExitCode;
use std::sync::Arc;

/// The checked standard library for a target with pointers of `width` bits.
pub fn load(width: u32) -> Result<Arc<Library>> {
    proverb_sysroot::ensure(width, &mut |warning| eprintln!("warning: {warning}")).map_err(|e| {
        Failure::new(
            903,
            format!("the toolchain's standard library cannot be made: {e}"),
            "Report this compiler bug. Build without --chapter13 meanwhile.",
        )
    })
}

/// `proverb std build`: make and store the libraries for every pointer
/// width, replacing any stored ones. A build makes a missing library by
/// itself; this is for preparing a toolchain directory ahead of use.
pub fn command(args: &[String]) -> ExitCode {
    if args.first().map(String::as_str) != Some("build") || args.len() > 1 {
        eprintln!("usage: proverb std build");
        return ExitCode::from(2);
    }
    for width in proverb_sysroot::WIDTHS {
        match proverb_sysroot::rebuild(width) {
            Ok((path, size)) => eprintln!("Built {} ({} KiB)", path.display(), size / 1024),
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::FAILURE;
            }
        }
    }
    ExitCode::SUCCESS
}
