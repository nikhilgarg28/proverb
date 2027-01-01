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
/// A trait value type or a closure's type written wrongly
/// (`syntax.any.type`).
pub const TRAIT_VALUE_FORM: Code = Code(129);
/// Names for hidden types in a pattern written wrongly
/// (`syntax.any.pattern`, `gen.any.destructure.fresh`).
pub const HIDDEN_NAMES: Code = Code(130);
/// `const` on a type other than `Ptr`, or outside a C import block
/// (`trust.import.types`).
pub const CONST_MARK: Code = Code(131);
/// A constant or a static in a block that names what the function around it
/// decides, or a `static mut` there (`const.local`).
pub const LOCAL_CONSTANT: Code = Code(132);
/// An `import` of a language the compiler has no provider for
/// (`mod.import.language`).
pub const NO_PROVIDER: Code = Code(133);

/// Module specs (RFC 0051), one code per rule of chapter 51.
pub const SPEC_ITEMS: Code = Code(121);
pub const SPEC_CLOSED: Code = Code(122);
pub const SPEC_FINAL: Code = Code(123);
pub const SPEC_RESTATE: Code = Code(124);
/// P0120 is RFC 0042's misplaced condition name.
pub const SPEC_PAIRING: Code = Code(125);
pub const SPEC_PRIVATE: Code = Code(126);
pub const SPEC_COMPLETE: Code = Code(127);
/// A crate with a module that has no implementation is built, tested, run
/// or used as a dependency (`mod.spec.complete`).
pub const INCOMPLETE_CRATE: Code = Code(128);
/// A construct the compiler does not support yet. The elaborator owns the code.
pub const NOT_YET: Code = Code(300);

/// The warnings of this crate (`Wnnnn`), which reject nothing.
pub const UNUSED_IMPORT: Code = Code::warning(1);
/// A module whose spec has open items and no implementation
/// (`mod.spec.complete`).
pub const INCOMPLETE_MODULE: Code = Code::warning(6);
/// A label of asm code that nothing names (`asm.label`).
pub const UNUSED_LABEL: Code = Code::warning(7);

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
    SPEC_PAIRING,
    SPEC_ITEMS,
    SPEC_CLOSED,
    SPEC_FINAL,
    SPEC_RESTATE,
    SPEC_PRIVATE,
    SPEC_COMPLETE,
    INCOMPLETE_CRATE,
    MISPLACED_CONDITION_NAME,
    TRAIT_VALUE_FORM,
    HIDDEN_NAMES,
    CONST_MARK,
    LOCAL_CONSTANT,
    NO_PROVIDER,
    UNUSED_IMPORT,
    INCOMPLETE_MODULE,
    UNUSED_LABEL,
];
