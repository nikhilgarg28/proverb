//! The error codes of this crate. Each has a page in `diagnostics/`.

use proverb_syntax::Code;

/// A macro that needs a part of RFC 0006 this compiler does not have yet.
pub const NOT_YET: Code = Code(400);
pub const NO_SUCH_MACRO: Code = Code(401);
pub const BAD_ARGUMENTS: Code = Code(402);
pub const MACRO_NOT_VALUE: Code = Code(403);
pub const WRONG_POSITION: Code = Code(404);
pub const RESULT_UNNAMED: Code = Code(405);
pub const BAD_TEMPLATE: Code = Code(406);
pub const RESERVED_CHARACTER: Code = Code(407);
pub const TOO_DEEP: Code = Code(408);
pub const TEMPLATE_UNTYPED: Code = Code(409);

/// Codes this crate reports that belong to resolution: a macro declared
/// twice, and a name the module `macros` does not declare.
pub const DECLARED_TWICE: Code = Code(101);
pub const UNRESOLVED: Code = Code(100);

/// Every code of this crate's range that it reports.
pub const ALL: &[Code] = &[
    NOT_YET,
    NO_SUCH_MACRO,
    BAD_ARGUMENTS,
    MACRO_NOT_VALUE,
    WRONG_POSITION,
    RESULT_UNNAMED,
    BAD_TEMPLATE,
    RESERVED_CHARACTER,
    TOO_DEEP,
    TEMPLATE_UNTYPED,
];
