//! The source of the standard library (`mod.std`), as the compiler was
//! built with it: every `.prvb` file under `std/`, with its path from
//! there, in the order of the paths.

include!(concat!(env!("OUT_DIR"), "/files.rs"));
