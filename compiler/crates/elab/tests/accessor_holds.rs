//! Accessor calls on the chapter 13 path (`elab.accessor-extent`): a place
//! an accessor yields is read through a hold released at once; any other
//! use of it is refused, so no path ends with a hold open
//! (`core.check.hold.exit`).

use proverb_elab::from_source::chapter13_program;
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;

const PAIR: &str = "
struct Pair { a: u32, b: u32 }

fn left(p: &Pair) -> &u32 {
    p.a
}

fn take(_x: &u32) -> u32 { 0 }
";

/// Why the program does not elaborate, or `None` when it does (the
/// source-run `accessor-read` checks and runs such a program).
fn stop(main: &str) -> Option<String> {
    let text = format!("{PAIR}\n{main}");
    let resolved = resolve(PackageSource::from_example(&text));
    let checked = check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    match chapter13_program(
        &mut proverb_core::chapter13::new_store(),
        &resolved,
        &checked,
        64,
    ) {
        Ok(_) => None,
        Err(s) => Some(s.why),
    }
}

#[test]
fn a_read_through_an_accessor_is_held_and_released() {
    assert_eq!(
        stop("fn main() -> u32 { let p = Pair { a: 7, b: 9 }; left(&p) }"),
        None
    );
    assert_eq!(
        stop("fn main() -> u32 { let p = Pair { a: 7, b: 9 }; return left(&p); }"),
        None
    );
}

#[test]
fn a_place_an_accessor_yields_used_otherwise_is_refused() {
    // borrowed into a call: the hold would span the call
    let why = stop("fn main() -> u32 { let p = Pair { a: 7, b: 9 }; take(&left(&p)) }");
    assert!(
        why.as_deref()
            .is_some_and(|w| w.contains("used other than by a read")),
        "{why:?}"
    );
}
