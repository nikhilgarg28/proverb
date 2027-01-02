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
pub const WITNESS_ESCAPES: Code = Code(232);
pub const PROOF_PARTS: Code = Code(293);
pub const COPY_FIELD: Code = Code(215);
pub const LINEAR_FIELD: Code = Code(216);
pub const MODE_IN_TYPE: Code = Code(217);
pub const ALIAS_CYCLE: Code = Code(218);
pub const METHOD_CLASH: Code = Code(219);
pub const NOT_A_PLACE: Code = Code(220);

pub const FOREIGN_ENTRY: Code = Code(221);
pub const FOREIGN_TYPE: Code = Code(222);
/// One name for two things in the generated C header (`foreign.names`).
pub const FOREIGN_NAME: Code = Code(331);
/// A declaration that lends a place to be changed and borrows nothing with
/// `&mut` (`foreign.borrow.result`).
pub const FOREIGN_LOAN: Code = Code(332);
/// An object that foreign code makes, built, changed or taken apart by
/// Proverb code, or declared with fields it cannot have
/// (`foreign.object.foreign`, `foreign.object.fields`)
pub const FOREIGN_OBJECT: Code = Code(333);
/// A `Foreign` of a type that no import declares (`foreign.own`)
pub const FOREIGN_ARGUMENT: Code = Code(335);
pub const CLASS_IMPLEMENTED: Code = Code(223);

pub const USING_KEY_ESCAPE: Code = Code(234);
/// Scope entry and exit must be paired by using (ops.using.only).
pub const SCOPE_CALLED: Code = Code(229);
pub const IMPL_OVERLAP: Code = Code(235);
pub const UNFOUNDED_QUERY: Code = Code(236);
pub const BLANKET_IMPL: Code = Code(238);
/// a contract entry named that the called function does not have, or named
/// twice (`fn.contract.explicit`)
pub const NO_ENTRY: Code = Code(224);
pub const GENERIC_REQUIREMENT: Code = Code(225);
/// a function whose name cannot give a function pointer (`fn.pointer.from`)
pub const FN_POINTER: Code = Code(226);
pub const STATIC_LINEAR: Code = Code(227);
/// a `static` assigned or borrowed by `&mut` (`static.read`)
pub const STATIC_WRITTEN: Code = Code(228);
/// Logical code cannot call runtime functions, including erased ones (`logic.fn`).
pub const RUNTIME_CALL_IN_LOGIC: Code = Code(230);
/// a C function called with nothing `trusted` to vouch for it
/// (`trust.import.all-trusted`)
pub const UNTRUSTED_FOREIGN: Code = Code(231);
/// `by` after an operation that owes no proof (`ops.by.ops`)
pub const NO_PROOF_SLOT: Code = Code(323);
/// a proof term about an operand with no name in logic (`ops.by.operands`)
pub const UNNAMED_OPERAND: Code = Code(324);
/// `names!` outside the strategy after `by`, or with too many names
/// (`logic.strategy.names`)
pub const NAMES_PLACE: Code = Code(327);
pub const DERIVE_ARGUMENT: Code = Code(240);
/// a name in a derive list that says nothing there (`types.class.derive`)
pub const DERIVE_NAME: Code = Code(339);
pub const UNREACHABLE: Code = Code(241);
pub const EMPTY_RANGE: Code = Code(242);
pub const GUARD_CHANGES: Code = Code(243);
pub const NAMED_BRANCH: Code = Code(244);
pub const LINEAR_UNBOUND: Code = Code(245);
/// a pattern `matches!` does not take in logical code (`logic.matches`)
pub const LOGICAL_PATTERN: Code = Code(246);
pub const TRAIT_REQUIRES_ITSELF: Code = Code(247);
/// a logical struct or enum mentions itself where it cannot
/// (`types.logical.recursive`, RFC 0031)
pub const RECURSIVE_LOGICAL: Code = Code(239);
pub const INFINITE_SIZE: Code = Code(248);
/// `gen.recursion`: a declared type that uses itself at ever larger types;
/// elaboration reports the calls that do
pub const GROWING_RECURSION: Code = Code(237);
pub const UNFOLD_NOT_OPENABLE: Code = Code(249);
pub const UNFOLD_ACCESS: Code = Code(250);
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
/// `ops.reachable`: a statement after one that cannot finish
pub const UNREACHABLE_STATEMENT: Code = Code(255);
/// RFC 0052 `types.class.literal`: `Literal` derived for a type with a part
/// that cannot be written out
pub const LITERAL_FIELD: Code = Code(260);
/// RFC 0052 `const.item`, `static.class`: a constant or a static of a type
/// that is not `Literal`
pub const NOT_LITERAL: Code = Code(262);
/// `types.static`, `perm.merged`, `foreign.object.foreign`,
/// `layout.repr.transparent`: an unsized type, or one of unknown size, where
/// a value would stand
pub const UNSIZED: Code = Code(263);
/// `const.expr`: an initializer that is not a constant expression
pub const NOT_CONSTANT: Code = Code(330);
/// RFC 0138 `const.eval.order`: a constant or a static that needs its own
/// value
pub const CONSTANT_CIRCLE: Code = Code(337);
/// RFC 0138 `const.eval`: a value that takes too many bytes, in a program
/// that is not built
pub const NOT_BUILT: Code = Code(901);
/// RFC 0080 `types.class.phantom`: `Phantom` derived for a type with a
/// runtime part
pub const PHANTOM_FIELD: Code = Code(264);
/// RFC 0080 `fn.erase`: a function marked erased that the compiled program
/// would need
pub const NOT_ERASABLE: Code = Code(265);
/// RFC 0080 `fn.contract.entries`: a contract value must be interchangeable
pub const NOT_FUNGIBLE: Code = Code(266);
/// RFC 0080 `logic.fn.signature`: a logic fn with a borrowed receiver
pub const LOGIC_REFERENCE: Code = Code(269);
/// RFC 0081 `types.tuple.dependent`: a dependent tuple type that names a
/// value which may change
pub const TUPLE_NAMES_CHANGEABLE: Code = Code(268);
/// RFC 0081 `types.tuple.dependent`: `_` where inference does not make the
/// type a proof (nothing is inferred at a join)
pub const HOLE_NOT_PROOF: Code = Code(270);
/// A value crosses the boundary between a template and its macro.
pub const MACRO_STAGE: Code = Code(271);
/// A form outside the supported fixed expression subset.
pub const MACRO_UNSUPPORTED: Code = Code(272);
/// A template would exit a surrounding function or loop.
pub const MACRO_EXIT: Code = Code(273);
/// A macro needs `!`, and an ordinary function cannot take it.
pub const MACRO_USE: Code = Code(274);
/// RFC 0088 `logic.call.infer`: a logic call's parameter that nothing
/// determines, in a logic body
pub const UNDETERMINED_PARAMETER: Code = Code(281);
/// `gen.infer.known`: a type that nothing in the function fixes
pub const UNDETERMINED_TYPE: Code = Code(334);
/// `ops.statement.value`: a statement whose value nothing uses
pub const IGNORED_VALUE: Code = Code(289);
/// A `Drop` implementation that is not for its type at the type's own
/// parameters with exactly its bounds (`core.check.drop-def`)
pub const DROP_HEAD: Code = Code(259);
/// RFC 0090 `fn.contract.ambient`: the caller cannot construct this entry.
pub const INVALID_AMBIENT: Code = Code(282);
/// a search for an implementation through associated types goes on too long
pub const ENDLESS_SEARCH: Code = Code(288);
/// RFC 0082 `env.birth`, RFC 0090 `env.fresh`: a trusted declaration that
/// gives or changes another module's permission, or takes a block without
/// naming its allocator. RFC 0134 `thread.current`: a signature that takes or
/// gives a thread's own `Current`
pub const FOREIGN_PERMISSION: Code = Code(290);
pub const COMPUTED_CONST_ARGUMENT: Code = Code(294);
pub const CONST_ARGUMENT_IN_HEAD: Code = Code(295);
/// A `repr` that does not fit its declaration (`layout.repr.align`), also
/// reported where the attribute is read.
pub const REPR: Code = proverb_syntax::codes::REPR;
/// A byte class declaration or proof field test (bytes.class.derive).
pub const BYTE_DERIVE: Code = proverb_syntax::codes::BYTE_DERIVE;
/// A duplicate, out-of-range or misplaced variant tag (`layout.repr.tag`).
pub const VARIANT_TAG: Code = Code(342);
/// An offset requires a visible field of a fixed layout.
pub const OFFSET: Code = Code(329);
/// A try block whose carrier type nothing says (`ops.try.target`).
pub const TRY_CARRIER: Code = Code(287);
/// A `Some` type written against `gen.some.type` or `gen.some.position`
pub const SOME_TYPE: Code = Code(297);
/// A function's `Some` result hidden against `gen.some.result`
pub const SOME_RESULT: Code = Code(298);
/// The signature or body of a constant function (const.fn).
pub const CONST_FN: Code = Code(299);
/// RFC 0063 `logic.fn.open.privacy`: the body of an `open` logic fn names
/// something that not all of its callers can
pub const OPEN_NAMES_HIDDEN: Code = Code(257);
/// RFC 0063 `logic.fn.open`: an implementation's member is `open` where
/// its trait's is not, or the reverse
pub const OPEN_DIFFERS: Code = Code(258);
/// RFC 0063 `logic.fn.open`: `open` on a fn whose body search could not
/// see: recursive, or without a body
pub const OPEN_MISPLACED: Code = Code(283);
/// RFC 0050 U2: a parameter nothing uses
pub const UNUSED_PARAMETER: Code = Code::warning(2);
/// RFC 0050 U2: a local name nothing uses
pub const UNUSED_LOCAL: Code = Code::warning(3);
/// A pattern name that binds and is also a variant of the matched enum
/// (RFC 0050 G5). `W0004` is kept for an unused `needs` entry.
pub const BINDING_NAMED_AS_VARIANT: Code = Code::warning(5);

/// Only the Chapter 13 path emits these. Its diagnostic examples run
/// in xtask and the CLI suite, outside the default pipeline UI tests.
pub const CHAPTER13_ONLY: &[Code] = &[STATIC_LINEAR, NOT_LITERAL, NOT_CONSTANT];

/// Every code emitted by this stage of the default pipeline.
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
    FOREIGN_NAME,
    FOREIGN_LOAN,
    FOREIGN_OBJECT,
    FOREIGN_ARGUMENT,
    CLASS_IMPLEMENTED,
    USING_KEY_ESCAPE,
    SCOPE_CALLED,
    IMPL_OVERLAP,
    UNFOUNDED_QUERY,
    BLANKET_IMPL,
    NO_ENTRY,
    GENERIC_REQUIREMENT,
    FN_POINTER,
    STATIC_WRITTEN,
    RUNTIME_CALL_IN_LOGIC,
    UNTRUSTED_FOREIGN,
    NO_PROOF_SLOT,
    UNNAMED_OPERAND,
    NAMES_PLACE,
    DERIVE_ARGUMENT,
    DERIVE_NAME,
    UNREACHABLE,
    EMPTY_RANGE,
    GUARD_CHANGES,
    NAMED_BRANCH,
    LINEAR_UNBOUND,
    LOGICAL_PATTERN,
    TRAIT_REQUIRES_ITSELF,
    RECURSIVE_LOGICAL,
    INFINITE_SIZE,
    GROWING_RECURSION,
    UNFOLD_NOT_OPENABLE,
    UNFOLD_ACCESS,
    SPEC_RESTATE,
    SPEC_FIELDS,
    SPEC_INCOMPLETE,
    UNUSED_PARAMETER,
    UNUSED_LOCAL,
    BINDING_NAMED_AS_VARIANT,
    TRAIT_VALUE_TYPE,
    SOME_TYPE,
    SOME_RESULT,
    CONST_FN,
    UNREACHABLE_STATEMENT,
    PHANTOM_FIELD,
    LITERAL_FIELD,
    NOT_ERASABLE,
    NOT_FUNGIBLE,
    LOGIC_REFERENCE,
    TUPLE_NAMES_CHANGEABLE,
    HOLE_NOT_PROOF,
    MACRO_STAGE,
    MACRO_UNSUPPORTED,
    MACRO_EXIT,
    MACRO_USE,
    UNDETERMINED_PARAMETER,
    UNDETERMINED_TYPE,
    IGNORED_VALUE,
    DROP_HEAD,
    INVALID_AMBIENT,
    ENDLESS_SEARCH,
    TRY_CARRIER,
    FOREIGN_PERMISSION,
    COMPUTED_CONST_ARGUMENT,
    CONST_ARGUMENT_IN_HEAD,
    REPR,
    BYTE_DERIVE,
    VARIANT_TAG,
    OFFSET,
    WITNESS_ESCAPES,
    PROOF_PARTS,
    UNSIZED,
    OPEN_NAMES_HIDDEN,
    OPEN_DIFFERS,
    OPEN_MISPLACED,
    CONSTANT_CIRCLE,
];
