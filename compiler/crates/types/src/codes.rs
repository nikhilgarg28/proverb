//! The error codes of this crate. Each has a page in `diagnostics/`.

use proverb_syntax::Code;

pub const MISMATCH: Code = Code(200);
pub const WRONG_COUNT: Code = Code(201);
pub const WRONG_MODE: Code = Code(202);
pub const NO_MEMBER: Code = Code(203);
pub const MEMBER_NOT_VISIBLE: Code = Code(204);
pub const STRUCT_FIELDS: Code = Code(205);
pub const NO_OPERATOR: Code = Code(206);
pub const LITERAL_RANGE: Code = Code(207);
// P0208, a number whose type nothing fixed, is retired: such a number is
// an `i32` or an `f64` (`types.primitive`).
pub const NOT_A_VALUE: Code = Code(209);
pub const NOT_MUTABLE: Code = Code(210);
pub const BORROW_AS_VALUE: Code = Code(211);
pub const OUTSIDE_LOOP: Code = Code(212);
pub const LOGICAL_IN_RUNTIME: Code = Code(213);
pub const NOT_EXHAUSTIVE: Code = Code(214);
pub const COPY_FIELD: Code = Code(215);
pub const LINEAR_FIELD: Code = Code(216);
pub const MODE_IN_TYPE: Code = Code(217);
pub const ALIAS_CYCLE: Code = Code(218);
pub const METHOD_CLASH: Code = Code(219);
pub const NOT_A_PLACE: Code = Code(220);

pub const FOREIGN_ENTRY: Code = Code(221);
pub const FOREIGN_TYPE: Code = Code(222);
pub const CLASS_IMPLEMENTED: Code = Code(223);

pub const USING_KEY_ESCAPE: Code = Code(234);
pub const IMPL_OVERLAP: Code = Code(235);
pub const UNFOUNDED_QUERY: Code = Code(236);
pub const BLANKET_IMPL: Code = Code(238);
pub const GENERIC_REQUIREMENT: Code = Code(225);
/// a function whose name cannot give a function pointer (`fn.pointer.from`)
pub const FN_POINTER: Code = Code(226);
/// a C function called with nothing `trusted` to vouch for it
/// (`trust.abi.call`)
pub const UNTRUSTED_FOREIGN: Code = Code(231);
/// `by` after an operation that owes no proof (`ops.by.ops`)
pub const NO_PROOF_SLOT: Code = Code(323);
/// a proof term about an operand with no name in logic (`ops.by.operands`)
pub const UNNAMED_OPERAND: Code = Code(324);
pub const DERIVE_ARGUMENT: Code = Code(240);
pub const UNREACHABLE: Code = Code(241);
pub const EMPTY_RANGE: Code = Code(242);
pub const GUARD_CHANGES: Code = Code(243);
pub const NAMED_BRANCH: Code = Code(244);
pub const LINEAR_UNBOUND: Code = Code(245);
/// a pattern `matches!` does not take in logical code (`logic.matches`)
pub const LOGICAL_PATTERN: Code = Code(246);
pub const TRAIT_REQUIRES_ITSELF: Code = Code(247);
pub const INFINITE_SIZE: Code = Code(248);
pub const UNFOLD_NOT_OPENABLE: Code = Code(249);
pub const UNFOLD_ACCESS: Code = Code(250);
/// a macro called as a function, or `name!(..)` of what is not a macro
/// (`macro.use.call`, `macro.fn`)
pub const MACRO_USE_FORM: Code = Code(270);
/// a template, a splice or a type of `std::macros` outside a `macro fn`
/// (`macro.fn`)
pub const MACRO_CODE_OUTSIDE: Code = Code(271);
/// a form of macro the compiler does not build yet
pub const MACRO_NOT_BUILT: Code = Code(272);
/// `return` or `?` in a template (`macro.template`)
pub const MACRO_TEMPLATE_LEAVES: Code = Code(273);
/// a variable of a macro's code named in a template without `$`, or a
/// variable a template declares named in the macro's code
/// (`macro.template.splice`, `macro.value.identity`)
pub const MACRO_VARIABLE_SIDE: Code = Code(274);
/// a value placed in a template that is not code and not a literal
/// (`macro.template.splice`)
pub const MACRO_NOT_PLACEABLE: Code = Code(275);
/// a template where the type expected is not code (`macro.template`)
pub const MACRO_TEMPLATE_TYPE: Code = Code(276);
/// `$for`, or `$if` without `else`, where one value is expected
/// (`macro.template.fill`)
pub const MACRO_FILL_POSITION: Code = Code(277);
/// a compile-time-only function called in code that runs when the
/// program runs (`macro.fn`)
pub const MACRO_COMPILE_TIME_CALL: Code = Code(278);
/// a macro's own code that computes with a type parameter of the macro
/// (`macro.value.type`)
pub const MACRO_OPAQUE_TYPE: Code = Code(279);
/// `#[derive(m)]` of a macro that does not declare, or does not take
/// this kind of item (`macro.use.attribute`)
pub const MACRO_DERIVE_SUBJECT: Code = Code(280);
/// RFC 0051 `mod.spec.restate`: an implementation's copy of an open
/// function, or a restating `impl` block, differs from the spec
pub const SPEC_RESTATE: Code = Code(251);
/// RFC 0051 `mod.spec.fields`: an open struct's listed fields differ
pub const SPEC_FIELDS: Code = Code(252);
/// RFC 0051 `mod.spec.complete`: a use needs a fact that depends on the
/// hidden fields of an open struct whose module has no implementation
pub const SPEC_INCOMPLETE: Code = Code(253);
/// A trait value type written against `gen.any.type` or
/// `gen.any.layout`
pub const TRAIT_VALUE_TYPE: Code = Code(254);
/// A `Some` type written against `gen.some.type` or `gen.some.position`
pub const SOME_TYPE: Code = Code(255);
/// A function's `Some` result hidden against `gen.some.result`
pub const SOME_RESULT: Code = Code(256);
/// RFC 0050 U2: a parameter nothing uses
pub const UNUSED_PARAMETER: Code = Code::warning(2);
/// RFC 0050 U2: a local name nothing uses
pub const UNUSED_LOCAL: Code = Code::warning(3);
/// A pattern name that binds and is also a variant of the matched enum
/// (RFC 0050 G5). `W0004` is kept for an unused `needs` entry.
pub const BINDING_NAMED_AS_VARIANT: Code = Code::warning(5);

/// Every code this crate reports.
pub const ALL: &[Code] = &[
    MISMATCH,
    WRONG_COUNT,
    WRONG_MODE,
    NO_MEMBER,
    MEMBER_NOT_VISIBLE,
    STRUCT_FIELDS,
    NO_OPERATOR,
    LITERAL_RANGE,
    NOT_A_VALUE,
    NOT_MUTABLE,
    BORROW_AS_VALUE,
    OUTSIDE_LOOP,
    LOGICAL_IN_RUNTIME,
    NOT_EXHAUSTIVE,
    COPY_FIELD,
    LINEAR_FIELD,
    MODE_IN_TYPE,
    ALIAS_CYCLE,
    METHOD_CLASH,
    NOT_A_PLACE,
    FOREIGN_ENTRY,
    FOREIGN_TYPE,
    CLASS_IMPLEMENTED,
    USING_KEY_ESCAPE,
    IMPL_OVERLAP,
    UNFOUNDED_QUERY,
    BLANKET_IMPL,
    GENERIC_REQUIREMENT,
    FN_POINTER,
    UNTRUSTED_FOREIGN,
    NO_PROOF_SLOT,
    UNNAMED_OPERAND,
    DERIVE_ARGUMENT,
    UNREACHABLE,
    EMPTY_RANGE,
    GUARD_CHANGES,
    NAMED_BRANCH,
    LINEAR_UNBOUND,
    LOGICAL_PATTERN,
    TRAIT_REQUIRES_ITSELF,
    INFINITE_SIZE,
    UNFOLD_NOT_OPENABLE,
    UNFOLD_ACCESS,
    MACRO_USE_FORM,
    MACRO_CODE_OUTSIDE,
    MACRO_NOT_BUILT,
    MACRO_TEMPLATE_LEAVES,
    MACRO_VARIABLE_SIDE,
    MACRO_NOT_PLACEABLE,
    MACRO_TEMPLATE_TYPE,
    MACRO_FILL_POSITION,
    MACRO_COMPILE_TIME_CALL,
    MACRO_OPAQUE_TYPE,
    MACRO_DERIVE_SUBJECT,
    SPEC_RESTATE,
    SPEC_FIELDS,
    SPEC_INCOMPLETE,
    UNUSED_PARAMETER,
    UNUSED_LOCAL,
    BINDING_NAMED_AS_VARIANT,
    TRAIT_VALUE_TYPE,
    SOME_TYPE,
    SOME_RESULT,
];
