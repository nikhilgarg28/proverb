//! The error codes of this crate. Each has a page in `diagnostics/`.

use proverb_syntax::Code;

pub const UNRESOLVED: Code = Code(100);
pub const DECLARED_TWICE: Code = Code(101);
pub const NOT_VISIBLE: Code = Code(102);
pub const BAD_IMPORT: Code = Code(103);
pub const IMPORT_CLASH: Code = Code(104);
pub const SIGNATURE_EXPOSES: Code = Code(105);
pub const FIELD_WIDER: Code = Code(106);
pub const PACKAGE_CYCLE: Code = Code(107);
pub const NOT_A_VALUE: Code = Code(108);
pub const INCOHERENT_IMPL: Code = Code(109);
pub const NAMED_STD: Code = Code(110);
pub const BODY_TO_COME: Code = Code(111);

pub const INTERFACE_MEMBER: Code = Code(112);
pub const GLOB_IMPORT: Code = Code(113);

pub const UNDECIDED_QUALIFIER: Code = Code(114);
pub const TRUSTED_DECLARATION: Code = Code(115);
pub const MISPLACED_DEFAULT: Code = Code(116);
pub const PATTERN_BINDINGS: Code = Code(119);
pub const MISPLACED_CONDITION_NAME: Code = Code(120);

/// The warnings of this crate (`Wnnnn`), which reject nothing.
pub const UNUSED_IMPORT: Code = Code::warning(1);

/// Every code this crate reports.
pub const ALL: &[Code] = &[
    UNRESOLVED,
    DECLARED_TWICE,
    NOT_VISIBLE,
    BAD_IMPORT,
    IMPORT_CLASH,
    SIGNATURE_EXPOSES,
    FIELD_WIDER,
    PACKAGE_CYCLE,
    NOT_A_VALUE,
    INCOHERENT_IMPL,
    NAMED_STD,
    BODY_TO_COME,
    INTERFACE_MEMBER,
    GLOB_IMPORT,
    UNDECIDED_QUALIFIER,
    TRUSTED_DECLARATION,
    PATTERN_BINDINGS,
    MISPLACED_DEFAULT,
    MISPLACED_CONDITION_NAME,
    UNUSED_IMPORT,
];
