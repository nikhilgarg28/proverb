//! The error codes of this crate. Each has a page in `diagnostics/`.

use proverb_syntax::{Code, Diagnostic, Span};

pub const NOT_YET: Code = Code(300);
pub const CORE_REJECTED: Code = Code(301);
pub const ASSIGNED_TWICE: Code = Code(302);
pub const NOT_ASSIGNED: Code = Code(303);

/// Every code this crate reports.
pub const ALL: &[Code] = &[NOT_YET, CORE_REJECTED, ASSIGNED_TWICE, NOT_ASSIGNED];

/// A construct elaboration does not cover yet. `what` names it in the
/// message, `label` at the place.
pub(crate) fn not_yet(at: Span, label: &str, what: &str) -> Diagnostic {
    Diagnostic::new(
        NOT_YET,
        format!("the compiler cannot translate {what} to the core yet"),
        at,
        label.to_string(),
    )
    .note("elaboration covers plain programs so far: `u32`, `bool`, structs and enums of them, functions, `let`, `if`, `match` by value, loops, `assert`, and contracts and `prove` over arithmetic")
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
