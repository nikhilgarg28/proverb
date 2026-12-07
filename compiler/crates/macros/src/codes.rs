//! The error codes of this crate. Each has a page in `diagnostics/`.

use proverb_syntax::Code;

/// A macro that needs a part of RFC 0016 this compiler does not have yet.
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

pub const DECLARED_TWICE: Code = Code(410);
pub const NOT_IN_MACROS: Code = Code(411);
/// Evaluating a macro's ordinary code for a use failed.
pub const EVALUATION: Code = Code(412);
/// A macro's code calls what may not run while a program is compiled.
pub const INELIGIBLE: Code = Code(413);
/// A derive macro, or a derive of a trait, that is not as `macro.derive`
/// says.
pub const DERIVE: Code = Code(414);
/// A name a macro generates that is already declared or generated.
pub const COLLISION: Code = Code(415);
/// A macro whose code needs a name no macro that can run generates.
pub const NOT_READY: Code = Code(416);
/// An attribute of a part that is not as `macro.attr` says.
pub const ATTR: Code = Code(417);
/// A type declared or used as `Literal` that is not one.
pub const LITERAL: Code = Code(418);
/// Macro code that does with a macro value what its rules forbid, found
/// where the macro is declared.
pub const MACRO_CODE: Code = Code(419);
/// A macro named as one of the compiler's bang forms.
pub const BANG_FORM_NAME: Code = Code(420);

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
    DECLARED_TWICE,
    NOT_IN_MACROS,
    EVALUATION,
    DERIVE,
    COLLISION,
    NOT_READY,
    ATTR,
    LITERAL,
    MACRO_CODE,
    BANG_FORM_NAME,
    // INELIGIBLE needs a static or a `trusted` function in the macro's
    // code, which elaboration does not translate yet: no case reaches it
];
