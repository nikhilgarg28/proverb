//! The error codes of this crate. Each has a page in `diagnostics/`.

use proverb_syntax::{Code, Diagnostic, Span};

pub const NOT_YET: Code = Code(300);
pub const CORE_REJECTED: Code = Code(301);
pub const ASSIGNED_TWICE: Code = Code(302);
pub const NOT_ASSIGNED: Code = Code(303);
pub const USED_OPEN: Code = Code(304);
pub const MOVED_ON_ONE_PATH: Code = Code(305);
pub const NOT_WHOLE_AT_RETURN: Code = Code(306);

/// Every code this crate reports.
pub const ALL: &[Code] = &[
    NOT_YET,
    CORE_REJECTED,
    ASSIGNED_TWICE,
    NOT_ASSIGNED,
    USED_OPEN,
    MOVED_ON_ONE_PATH,
    NOT_WHOLE_AT_RETURN,
];

/// A construct elaboration does not cover yet. `what` names it in the
/// message, `label` at the place.
pub(crate) fn not_yet(at: Span, label: &str, what: &str) -> Diagnostic {
    Diagnostic::new(
        NOT_YET,
        format!("the compiler cannot translate {what} to the core yet"),
        at,
        label.to_string(),
    )
    .note("elaboration covers plain programs so far: fixed-width integers (`u32` arithmetic), `bool`, structs and enums of them, functions, `let`, `if`, `match` by value, loops, the fields of a struct place, `assert`, and contracts and `prove` over arithmetic")
    .note("the function is left out of the core program; the rest is still checked")
}

/// The core checker rejected the program elaborated from a program the
/// front end accepted.
pub(crate) fn core_rejected(at: Span, error: &str) -> Diagnostic {
    Diagnostic::new(
        CORE_REJECTED,
        format!("the core checker rejects this program: {error}"),
        at,
        "in this function",
    )
    .note("the front end does not check ownership or prove contracts yet, so a use after a move, a linear value left unused or a fact that cannot be proved is found in the core, without a place in the source")
}

/// A local declared with no value, and not `mut`, given one again
/// (`values.local`). `first`: where it may have been given one before.
pub(crate) fn assigned_twice(
    name: &str,
    at: Span,
    first: Option<Span>,
    in_loop: bool,
) -> Diagnostic {
    let mut d = Diagnostic::new(
        ASSIGNED_TWICE,
        format!("`{name}` is assigned twice and is not declared `mut`"),
        at,
        if in_loop {
            "given one on each pass of the loop"
        } else {
            "given one again here"
        },
    );
    if let Some(first) = first {
        d = d.also(first, "given one here first");
    }
    d.note("a local declared with no value is given one once, on every path, unless it is declared `mut`")
        .help(format!("declare it `let mut {name};`, or give it its value where it is declared"))
}

/// A local declared with no value, read where it may have none
/// (`values.local`). `some`: an assignment that gives it one on some paths.
pub(crate) fn not_assigned(name: &str, at: Span, some: Option<Span>) -> Diagnostic {
    let d = Diagnostic::new(
        NOT_ASSIGNED,
        format!("`{name}` is read before it is assigned on every path"),
        at,
        "read here",
    );
    match some {
        Some(s) => d
            .also(s, "given one here, but not on every path to the read")
            .help("give it a value on every path before it is read"),
        None => d.help("give it a value before it is read"),
    }
}

/// `values.open.close`: a place used as a whole while a field of it is
/// moved out.
pub(crate) fn used_open(x: &str, f: &str, at: Span, moved: Span) -> Diagnostic {
    Diagnostic::new(
        USED_OPEN,
        format!("`{x}` is used as a whole while `{x}.{f}` is moved out"),
        at,
        format!("`{x}` used as a whole here"),
    )
    .also(moved, format!("`{x}.{f}` is moved out here"))
    .note("using a place as a whole, by passing, borrowing, returning or replacing it, needs every field to hold a value")
    .help(format!("give `{x}.{f}` a value before this use"))
}

/// `values.open.join`: a field moved out on one path and not on another.
/// `again`: the paths are a loop's entry and the way back to its start.
pub(crate) fn moved_on_one_path(
    x: &str,
    f: &str,
    moved: Span,
    at: Span,
    again: bool,
) -> Diagnostic {
    let (message, label) = if again {
        (
            format!(
                "`{x}.{f}` is moved out by the loop's body, and the loop starts again without it"
            ),
            "the loop goes back to its start here",
        )
    } else {
        (
            format!("`{x}.{f}` is moved out on one path and not on another"),
            "the paths meet here",
        )
    };
    let help = if again {
        format!("give `{x}.{f}` a value again before the loop goes back to its start")
    } else {
        format!("move `{x}.{f}` on every path, or give it a value again before the paths meet")
    };
    Diagnostic::new(MOVED_ON_ONE_PATH, message, moved, format!("`{x}.{f}` is moved out here"))
        .also(at, label)
        .note("where paths meet, a place is in the same state on each: there are no run-time flags to say whether a field still holds a value")
        .help(help)
}

/// `values.open.borrowed`: a place held by `&mut` not whole when the
/// function returns.
pub(crate) fn not_whole_at_return(x: &str, f: &str, moved: Span, at: Span) -> Diagnostic {
    Diagnostic::new(
        NOT_WHOLE_AT_RETURN,
        format!("`{x}` is held by `&mut`, and `{x}.{f}` is moved out when the function returns"),
        at,
        "the function returns here",
    )
    .also(moved, format!("`{x}.{f}` is moved out here"))
    .note("a place held by `&mut` belongs to the caller, who gets it back whole")
    .help(format!("give `{x}.{f}` a value before returning"))
}
