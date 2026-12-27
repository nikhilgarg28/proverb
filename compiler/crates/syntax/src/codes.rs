//! The error codes of this crate. Each has a page in `diagnostics/`.

use crate::diag::Code;

pub const NOT_PROVERB_TEXT: Code = Code(1);
pub const UNCLOSED_LITERAL: Code = Code(2);
pub const BAD_ESCAPE: Code = Code(3);
pub const BAD_NUMBER: Code = Code(4);
pub const QUOTED_LIFETIME: Code = Code(5);
pub const BAD_CHARACTER: Code = Code(6);
pub const BAD_FORMAT: Code = Code(7);
pub const BAD_FRONTMATTER: Code = Code(8);
pub const EXPECTED: Code = Code(10);
pub const UNCLOSED_BRACKET: Code = Code(11);
pub const STRAY_CLOSER: Code = Code(12);
pub const MISSING_SEMI: Code = Code(13);
pub const CHAINED_COMPARISON: Code = Code(14);
pub const TURBOFISH: Code = Code(15);
pub const WORD_FROM_RUST: Code = Code(16);
pub const OLD_SPELLING: Code = Code(17);
pub const BAD_CONFIGURATION: Code = Code(18);
pub const CHAINED_RANGE: Code = Code(19);
pub const UNKNOWN_ATTRIBUTE: Code = Code(20);
pub const PROOF_ENDS: Code = Code(21);
pub const BINDING_PLACE: Code = Code(22);
pub const SIGNATURE_GATE: Code = Code(23);
/// A `repr` that does not fit its declaration (`layout.repr.align`).
pub const REPR: Code = Code(296);
/// A misplaced or repeated `#[check]` (`bytes.class.derive`).
pub const BYTE_DERIVE: Code = Code(297);

/// Every code this crate reports.
pub const ALL: &[Code] = &[
    NOT_PROVERB_TEXT,
    UNCLOSED_LITERAL,
    BAD_ESCAPE,
    BAD_NUMBER,
    QUOTED_LIFETIME,
    BAD_CHARACTER,
    BAD_FORMAT,
    BAD_FRONTMATTER,
    EXPECTED,
    UNCLOSED_BRACKET,
    STRAY_CLOSER,
    MISSING_SEMI,
    CHAINED_COMPARISON,
    TURBOFISH,
    WORD_FROM_RUST,
    OLD_SPELLING,
    BAD_CONFIGURATION,
    CHAINED_RANGE,
    UNKNOWN_ATTRIBUTE,
    PROOF_ENDS,
    BINDING_PLACE,
    SIGNATURE_GATE,
    REPR,
    BYTE_DERIVE,
];
