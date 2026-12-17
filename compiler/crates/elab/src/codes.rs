//! The error codes of this crate. Each has a page in `diagnostics/`.

use proverb_syntax::{Code, Diagnostic, Span};

pub const PERMISSION_NOT_IN_SCOPE: Code = Code(224);
pub const CHARTER_STEP_TERM: Code = Code(230);
pub const GROWING_RECURSION: Code = Code(237);
pub const NOT_YET: Code = Code(300);
/// What P0300 asks of the programmer: it marks a limit of the compiler,
/// never an error in the program.
pub const NOT_YET_HELP: &str = "This is a limitation of the compiler, not an error in the program. Please report it with a small example.";
/// A compiler bug (`design/diagnostics.md`, "Errors that are the
/// compiler's fault"): never blames the program.
pub const COMPILER_BUG: Code = Code(907);
pub const COMPILER_BUG_HELP: &str = "This is a bug in the compiler, not an error in the program. Please report it with the program.";
pub const CORE_REJECTED: Code = Code(301);
pub const ASSIGNED_TWICE: Code = Code(302);
pub const NOT_ASSIGNED: Code = Code(303);
pub const USED_OPEN: Code = Code(304);
pub const MOVED_ON_ONE_PATH: Code = Code(305);
pub const NOT_WHOLE_AT_RETURN: Code = Code(306);
pub const OVERLAPS_ALIAS: Code = Code(307);
pub const MOVED_FROM_SHARED: Code = Code(308);
pub const ALIAS_NOT_WHOLE: Code = Code(309);
pub const USED_MOVED: Code = Code(310);
pub const UNCONSUMED_LINEAR: Code = Code(311);
pub const PROOF_NOT_FOUND: Code = Code(312);
// P0319 is retired: type checking reports an opening its declaration may
// not make as P0250 first. The old logical path still names it until it
// is deleted.
pub const UNFOLD_ACCESS: Code = Code(319);
pub const DISCARD_REQUIRED: Code = Code(320);
pub const UNDETERMINED_NEED: Code = Code(321);
pub const PERMISSION_ON_ONE_PATH: Code = Code(322);
/// `ops.match.exhaustive`: a `match` with no arms on a proof of a
/// proposition other than `False` (types reports the run-time cases)
pub const NOT_EXHAUSTIVE: Code = Code(214);
/// `logic.decide`: `decide!` of a proposition with no decider
pub const NO_DECIDER: Code = Code(325);
/// `core.check.generic-logic`, `logic.fn.total`: a logical definition
/// that depends on itself through other definitions
pub const LOGICAL_CYCLE: Code = Code(326);

/// RFC 0080 `logic.transport`: `o by h` where a proof `h` is not of an
/// equality
pub const NOT_AN_EQUALITY: Code = Code(267);

/// Only the Chapter 13 path emits these. Its diagnostic examples run
/// in xtask and the CLI suite, outside the default pipeline UI tests.
pub const CHAPTER13_ONLY: &[Code] = &[
    GROWING_RECURSION,
    UNCONSUMED_LINEAR,
    NO_DECIDER,
    LOGICAL_CYCLE,
    NOT_AN_EQUALITY,
];

/// Every code emitted by this stage of the default pipeline.
pub const ALL: &[Code] = &[
    PERMISSION_NOT_IN_SCOPE,
    CHARTER_STEP_TERM,
    NOT_YET,
    CORE_REJECTED,
    ASSIGNED_TWICE,
    NOT_ASSIGNED,
    USED_OPEN,
    MOVED_ON_ONE_PATH,
    NOT_WHOLE_AT_RETURN,
    OVERLAPS_ALIAS,
    MOVED_FROM_SHARED,
    ALIAS_NOT_WHOLE,
    USED_MOVED,
    PROOF_NOT_FOUND,
    DISCARD_REQUIRED,
    UNDETERMINED_NEED,
    PERMISSION_ON_ONE_PATH,
];

/// A construct elaboration does not cover yet. `what` names it in the
/// message, `label` at the place.
pub(crate) fn not_yet(at: Span, label: &str, what: &str) -> Diagnostic {
    Diagnostic::new(
        NOT_YET,
        format!("the compiler cannot translate {what} yet"),
        at,
        label.to_string(),
    )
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

/// `values.alias.exclusive`: a place used, not through the alias, while an
/// alias of a place it overlaps lasts. `used`: the place as written at the
/// use; `name` and `shown`: the alias and its place; `change`: the use
/// changes the place.
pub(crate) fn overlaps_alias(
    used: &str,
    name: &str,
    shown: &str,
    mode: proverb_types::Mode,
    change: bool,
    at: Span,
    bound: Span,
) -> Diagnostic {
    let shared = mode == proverb_types::Mode::Shr;
    let message = if shared {
        format!("`{used}` is changed while `{name}`, an alias of `{shown}` by `&`, lasts")
    } else if change {
        format!("`{used}` is changed while `{name}`, an alias of `{shown}`, lasts")
    } else {
        format!("`{used}` is used while `{name}`, an alias of `{shown}`, lasts")
    };
    let note = if shared {
        "while an alias by `&` lasts, what it names may be read and not changed, as an argument by `&` is held for a call"
    } else {
        "while an alias by `&mut` lasts, what it names is used only through it, as an argument by `&mut` is held for a call"
    };
    Diagnostic::new(
        OVERLAPS_ALIAS,
        message,
        at,
        if change { "changed here" } else { "used here" },
    )
    .also(bound, format!("`{name}` lasts from here to the end of its block"))
    .note(note)
    .help(if shared {
        format!("change `{used}` after the block of `{name}` ends, or put `{name}` in a block of its own")
    } else {
        format!("use it through `{name}`, or put `{name}` in a block of its own that ends before this")
    })
}

/// A value moved out of a place held by `&`: through an alias by `&`, or
/// out of a parameter taken by `&`. `held`: what holds it, in words.
pub(crate) fn moved_from_shared(
    used: &str,
    held: &str,
    at: Span,
    bound: Option<Span>,
) -> Diagnostic {
    let mut d = Diagnostic::new(
        MOVED_FROM_SHARED,
        format!("`{used}` is moved out of a place held by `&`"),
        at,
        "moved out here",
    );
    if let Some(b) = bound {
        d = d.also(b, "borrowed by `&` here");
    }
    d.note(format!("it is reached through {held}; what is held by `&` is given back as it was, so nothing is moved out of it"))
        .help("copy the value if its type is `Copy`, pass it on by `&`, or hold the place by `&mut`")
}

/// `values.alias.whole`: the place of a `&mut` alias not whole where the
/// alias ends, at the end of its block (`end`) or where control leaves it.
pub(crate) fn alias_not_whole(
    name: &str,
    shown: &str,
    moved: &str,
    from: Span,
    at: Span,
    end: bool,
    bound: Span,
) -> Diagnostic {
    let (message, label) = if end {
        (
            format!("`{moved}` is moved out where `{name}`, an alias of `{shown}`, ends"),
            "the alias's block ends here",
        )
    } else {
        (
            format!(
                "`{moved}` is moved out where control leaves the block of `{name}`, an alias of `{shown}`"
            ),
            "control leaves the block here",
        )
    };
    Diagnostic::new(ALIAS_NOT_WHOLE, message, at, label)
        .also(from, format!("`{moved}` is moved out here"))
        .also(bound, format!("`{name}` holds `{shown}` by `&mut` from here"))
        .note("a place held by `&mut` holds a value again before the borrow ends, as an argument by `&mut` does when the call returns")
        .help(format!("give `{moved}` a value before the block of `{name}` ends or is left"))
}

/// A place used, or borrowed, after the value it held was moved out of it,
/// before it is given one again.
pub(crate) fn used_moved(x: &str, at: Span, moved: Span) -> Diagnostic {
    Diagnostic::new(
        USED_MOVED,
        format!("`{x}` is used after its value is moved out"),
        at,
        "used here",
    )
    .also(moved, "moved out here")
    .note("a place whose value is moved out holds nothing until it is given one again")
    .help(format!(
        "give `{x}` a value before this use, or copy the value if its type is `Copy`"
    ))
}

/// A logical proof hole for which no checked candidate was found.
pub(crate) fn logical_proof(at: Span, goal: &str, declared: Span) -> Diagnostic {
    Diagnostic::new(PROOF_NOT_FOUND, format!("cannot prove `{goal}`"), at, "this hole needs a proof")
        .also(declared, "the result requires this proof")
        .note("the current search tries the proof parameters, computation, reflexivity and conjunction; none proves this result")
        .help("pass a proof of the required fact or write a proof that establishes the stated result")
}

pub(crate) fn nonzero_proof(at: Span, divisor: &str) -> Diagnostic {
    Diagnostic::new(PROOF_NOT_FOUND, format!("cannot prove `{divisor} != 0`"), at, "this divisor must be nonzero")
        .note("the facts available at this division do not establish that the divisor is nonzero")
        .help(format!("require `{divisor} != 0` with `needs`, or establish it in a branch or with a proof before dividing"))
}

pub(crate) fn runtime_proof(at: Span, goal: &str) -> Diagnostic {
    Diagnostic::new(PROOF_NOT_FOUND, format!("cannot prove `{goal}`"), at, "this fact is required here")
        .note("the available facts do not establish this goal; a called function supplies only the guarantees in its public signature")
        .help("supply the missing fact in a contract or establish it before this proof statement")
}

/// A runtime body's typed certificate cannot establish its declared guarantee.
pub(crate) fn postcondition_proof(at: Span, goal: &str, body: Span) -> Diagnostic {
    Diagnostic::new(PROOF_NOT_FOUND, format!("cannot establish `{goal}`"), at,
        "this guarantee must hold on every return path")
        .also(body, "checked against the values returned by this body")
        .note("the current search uses declared logical laws, checked callee guarantees, branch conditions, computation, reflexivity and conjunction; these do not establish this guarantee")
        .help("check the returned value and the declared guarantee")
}

pub(crate) fn loop_kept_proof(
    at: Span,
    name: &str,
    declaration: Span,
    template: &str,
) -> Diagnostic {
    Diagnostic::new(PROOF_NOT_FOUND,format!("`{name}` does not establish its loop template"),at,"this loop needs current evidence on entry and every path back to its head")
        .also(declaration,format!("`{template}` must describe the current values"))
        .note(format!("the stored proof `{name}` still describes earlier values; facts learned later do not update it"))
        .help(format!("establish the template and assign `{name} = _;` before entering or continuing the loop"))
}

pub(crate) fn returned_postcondition(at: Span, contract: Span, goal: &str) -> Diagnostic {
    Diagnostic::new(
        PROOF_NOT_FOUND,
        format!("cannot establish `{goal}`"),
        at,
        "this returned value does not establish the guarantee",
    )
    .also(contract, "this guarantee is required on return")
    .note("the facts available at this return do not establish the declared guarantee")
    .help("check the returned value and the declared guarantee")
}

/// A logical body cannot establish its own evidence through dispatch.
pub(crate) fn logical_cycle(at: Span) -> Diagnostic {
    Diagnostic::new(PROOF_NOT_FOUND,"logical definition depends on itself",at,"this logical dependency forms a cycle")
        .note("a trait's logical implementation must be established before a helper can use its witness")
        .help("prove the required law independently, without calling a helper or default that requires this same implementation")
}

/// A proved shift has a finite count; losing high bits is not an error.
pub(crate) fn shift_proof(at: Span, count: &str, bits: u32) -> Diagnostic {
    Diagnostic::new(PROOF_NOT_FOUND, format!("cannot prove `{count} < {bits}`"), at, format!("this shift count must be less than {bits}"))
        .note("the facts available at this shift do not establish the required count bound")
        .help(format!("require `{count} < {bits}` with `needs`, or establish it in a branch or with `assert({count} < {bits})`"))
}

pub(crate) fn remainder_proof(at: Span, divisor: &str) -> Diagnostic {
    Diagnostic::new(PROOF_NOT_FOUND, format!("cannot prove `{divisor} != 0`"), at, "this divisor must be nonzero")
        .note("the facts available at this remainder do not establish that the divisor is nonzero")
        .help(format!("require `{divisor} != 0` with `needs`, or establish it in a branch or with `assert({divisor} != 0)`"))
}

/// Signed remainder has a proof obligation, unlike checked signed division.
pub(crate) fn signed_remainder_proof(at: Span) -> Diagnostic {
    Diagnostic::new(PROOF_NOT_FOUND, "cannot exclude signed remainder overflow", at, "the dividend may be its type's minimum and the divisor may be -1")
        .note("signed remainder requires a proof excluding this pair, even though its mathematical result is zero")
        .help("establish that the dividend is not its type's minimum, or that the divisor is not -1, using a contract, branch or assert")
}
