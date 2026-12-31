//! The error codes of this crate. Each has a page in `diagnostics/`.

use proverb_syntax::Code;

pub const PERMISSION_NOT_IN_SCOPE: Code = Code(224);
pub use proverb_types::codes::GROWING_RECURSION;
pub const NOT_YET: Code = Code(300);
/// What P0300 asks of the programmer: it marks a limit of the compiler,
/// never an error in the program.
pub const NOT_YET_HELP: &str = "This is a limitation of the compiler, not an error in the program. Please report it with a small example.";
/// A compiler bug (`design/diagnostics.md`, "Errors that are the
/// compiler's fault"): never blames the program.
pub const COMPILER_BUG: Code = Code(907);
pub const COMPILER_BUG_HELP: &str = "This is a bug in the compiler, not an error in the program. Please report it with the program.";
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

/// `const.eval.order`: a constant that needs its own value. The type checker
/// reports it where the constants of known types say so.
pub const CONSTANT_CIRCLE: Code = Code(337);
/// `logic.strategy.run`: a strategy that is stopped, or that reaches a
/// value or a body that is not known
pub const STRATEGY_NOT_RUN: Code = Code(328);
/// `logic.prop.decl.mutual`: propositions declared in terms of each other
/// (types reports the other misplaced uses)
pub const RECURSIVE_PROP: Code = Code(239);

/// RFC 0080 `logic.transport`: `o by h` where a proof `h` is not of an
/// equality
pub const NOT_AN_EQUALITY: Code = Code(267);

/// A `using` block is left where it holds no permission for its scope's
/// `exit` (`ops.using.deed`).
pub const NO_PERMISSION_AT_EXIT: Code = Code(316);

/// `types.snapshot.recursive`: a fact about a value of a type that contains
/// itself in a way proofs cannot follow
pub const NO_SNAPSHOT: Code = Code(291);

/// `mach.type.arg`: generic code is given a type with a value that holds
/// typed records among its arguments
pub const NAMES_RECORDS: Code = Code(336);

/// `mem.block.uninit`: a program that lends the bytes of a mem block that has
/// none. Erasure reports the other programs that are not built.
pub const NOT_BUILT: Code = Code(901);

/// Every code elaboration reports.
pub const ALL: &[Code] = &[
    TYPE_LEVEL,
    NOT_BUILT,
    PERMISSION_NOT_IN_SCOPE,
    NO_PERMISSION_AT_EXIT,
    GROWING_RECURSION,
    NOT_YET,
    COMPILER_BUG,
    ASSIGNED_TWICE,
    NOT_ASSIGNED,
    USED_OPEN,
    MOVED_ON_ONE_PATH,
    NOT_WHOLE_AT_RETURN,
    OVERLAPS_ALIAS,
    MOVED_FROM_SHARED,
    ALIAS_NOT_WHOLE,
    USED_MOVED,
    UNCONSUMED_LINEAR,
    PROOF_NOT_FOUND,
    UNDETERMINED_NEED,
    PERMISSION_ON_ONE_PATH,
    NOT_EXHAUSTIVE,
    NO_DECIDER,
    LOGICAL_CYCLE,
    STRATEGY_NOT_RUN,
    RECURSIVE_PROP,
    NOT_AN_EQUALITY,
    NO_SNAPSHOT,
    NAMES_RECORDS,
];

/// A type argument above the level accepted by its declaration.
pub const TYPE_LEVEL: Code = Code(336);
