//! The toolchain's checked standard library (`core.syntax.decls`), as
//! `proverb_sysroot` keeps it: made once per compiler source and stored, so
//! no build checks the standard library again. A build that finds none
//! stored for this compiler makes it first.

use crate::pipeline::{Failure, Result};
use proverb_sysroot::{Layout, Library};
use std::process::ExitCode;
use std::sync::Arc;

/// The checked standard library for a target with pointers of `width` bits,
/// laid out as the build resolved it.
pub fn load(width: u32, layout: Layout) -> Result<Arc<Library>> {
    proverb_sysroot::ensure(width, layout, &mut |warning| {
        eprintln!("warning: {warning}")
    })
    .map_err(|e| {
        Failure::new(
            903,
            format!("the toolchain's standard library cannot be made: {e}"),
            "Report this compiler bug. Build without --chapter13 meanwhile.",
        )
    })
}

/// `proverb std build`: make and store the libraries for every pointer
/// width and layout, replacing any stored ones. A build makes a missing library by
/// itself; this is for preparing a toolchain directory ahead of use.
pub fn command(args: &[String]) -> ExitCode {
    if args.first().map(String::as_str) != Some("build") || args.len() > 1 {
        eprintln!("usage: proverb std build");
        return ExitCode::from(2);
    }
    for width in proverb_sysroot::WIDTHS {
        for layout in Layout::ALL {
            match proverb_sysroot::rebuild(width, layout) {
                Ok((path, size)) => eprintln!("Built {} ({} KiB)", path.display(), size / 1024),
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::FAILURE;
                }
            }
        }
    }
    ExitCode::SUCCESS
}
