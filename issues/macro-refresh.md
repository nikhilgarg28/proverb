# Bringing the full macro language forward

- **Kind:** decision
- **Status:** open
- **Blocks:** accepting RFC 0016, the constant argument boundary, signature staging, ownership of builder slots, final limits and retiring structural derives
- **Rules:** `macro.fn.code`, `macro.fn.tier`, `macro.use.const`, `macro.use.params`, `macro.use.options`, `macro.use.call`, `macro.use.function`, `macro.use.expansion`, `macro.template.proof`, `macro.derive`, `macro.require`, `macro.value.code`, `macro.template.scope`, `macro.attr`

## Question

How should the full language of [RFC 0016](../design/rfcs/0016-macros.md)
interact with today's rules? The owner has resumed work on the whole
surface. The [original choices](macro-choices.md) still apply where the
rules they rely on survive. These questions affect separate parts of the
implementation.

### Constant arguments and ordinary helpers

B6 adopted the same evaluation as ordinary constants. RFC 0138 replaced
the proposal that allowed calls in constant expressions. Use the current
constant rules for options, attribute data and arguments, and permit calls
between checked helpers under `macro.fn.code`. This keeps a single constant
language. The alternative is a second set of rules just for values passed
to macros. That preserves more historical calls but can make signature
collection depend on running arbitrary function bodies.

The draft uses the first reading. On it, `option-size-through-call.reject`
fails earlier for a different reason. Preserve the original until an owner
decision. A separate case using a named constant initialized by `size_of`
would isolate the layout restriction. Likewise migrate the old
`#[model(derive(..))]` examples to RFC 0028's nested form before treating
their verdicts as executable checks.

### A type in a signature and a pattern that binds

May a macro invoked in a signature take a typed expression whose type
depends on that signature? Can a generated pattern introduce a binding
visible to written code? The general call rule admits more inputs than
the staging table assumes. Prefer the written environment alone for
signature generation and explicit caller-provided binding handles for
patterns. Otherwise the language needs rules for cycles between signature
checking and expression checking, and for discovering new local names.
Keep the result positions in both designs. This question does not affect
a fixed expression template used inside an ordinary body.

### Limits and repeated placement

B4 and B5 fix steps, frames and scalar storage. How should a value holding
a sequence of code fragments be charged? Repeating a fixed template also
duplicates code without executing evaluator instructions. Prefer counting
the resulting occurrences and limiting recursive placement separately
from execution. Specify the charge for fragments, sharing, concatenation
and nested derivations before accepting the evaluator. Compare a chain
of nested duplications, a wide enum and a large generated builder before
choosing a limit. Charging only calls, loops and scalars leaves fixed
expansion unbounded. Counting host allocation bytes would depend on
the implementation. Reuse must leave acceptance and attribution equal
to a fresh run.

### Proofs and retiring earlier derives

[D46](../design/decisions/derives-through-macros-only.md) conditions removal
on sharing per-field proof work. The later proof decision keeps kernel
validation at each assembled use and defers a typed fold. Is checking the
reusable lemmas once and checking their assembled applications without
search enough for the transition? Prefer demonstrating this on structs,
enums and generic subjects before removing any path. Requiring a typed
fold first would postpone the library transition. In both cases retain
[D83](../design/decisions/derived-relations-see-through.md) and the source
diagnostic requirements of [D96](../design/decisions/derive-expansion-separate-from-resolution.md).

`std/lifetime/api.prvb` also uses `derive impl` for `Lend` and `LendMut`
on arbitrary types. Preserve those implementations until an accepted
replacement covers their full domain and trust requirements. A type
owner opting in to a derive cannot by itself replace a blanket impl.

### Replacing a generated field

What does the setter in `macro.value.generated` assume about the old
value of a field? This blocks accepting the setter that returns only
`Self` for an opaque field. A field of type `Option<T>` can already be
`Some`. The original builder does not prove otherwise. Under the ordinary
rules the following assignment works for `T` and fails with `P0311` for
`T: ?Discard`.

```proverb
let mut result = self;
result.value = Some(v);
result
```

One choice is to require `Discard` through the field evidence before
generating this API. Another is to permit every field and return what
was in the slot. The second API works on main with `T: ?Discard`.

```proverb
fn with_value(self, v: T) -> (Self, Option<T>) {
    let mut result = self;
    let old = replace(&mut result.value, Some(v));
    (result, old)
}
```

Use `std::mem::replace` for the unrestricted example. Its contract gives
the old and final contents. A type with a proof of an empty slot could
have yet another API. My recommendation is to keep unconstrained field
types potentially linear and make the library choose a suitable API.
Do not infer permission to discard a value from the use of a macro.
Keep the original paper cases until the owner settles the intended
reading.

### An archive layout that depends on the field types

Should the library require explicit wire layout data when the wire
representation depends on concrete field types? My recommendation is
to keep `macro.value.type` opaque and make the schema explicit.

[PR #976 at 4c58ecebf](https://github.com/nikhilgarg28/proverb/blob/4c58ecebfcbe946cc49aa390e0bd1e4a22fb7580/examples/rkyv/derive.py)
is a useful test. Its Python generator parses the names of types and
distinguishes scalars, earlier fixed records, text, options, boxes and
vectors. It inserts named padding bytes based on the alignment and size
of the preceding fields. The compiler checks the resulting representation
and the generated proofs. Blind reflection on a `Type` cannot express
that decision under the proposal.

Separate the two requirements. A library trait can supply the archived
type, encode and decode methods, and round-trip laws. A generated
implementation can require that trait for each field. In contrast,
the number of padding fields is part of a public type header. Take it
from an explicit schema or a separate wire record under the current
rules. Check any layout claim with the ordinary representation checker.
An alternative that infers the padding would need a new dependency on
the target and the concrete representation of every field, plus rules
for generic types, private layout and cycles. Keep that separate from
the first migration. A future test should check the same nested records,
edited layouts and malformed input as the original package.

### A method on a hidden field needs evidence

The syntax question in `shorthand-is-identifier-only.accept.json` is
about `$f.clone()`. Its program also calls `clone` on a field with no
bound. Keep it as a parser case and test type checking separately with
`let g: Some<|T: Clone| -> FieldOf<S, T>> = f.require();` and
`$f: $me.$g.clone()`. Do not infer that a method exists by inspecting
the concrete field at the use. The historic fixture is preserved.

### When a variable escapes a template

Should an unused macro have to reject an out-of-scope placement?
[The scope rule](../spec/21-macros.md#templates) requires rejection at
a use. [The original rejection](../litmus-packages/macros/escapes-scope.reject.json)
has no call. The macro saves a reference to `t` in `kept`. It returns
`inner` and `kept` as siblings. The binding ends inside `inner`.

Keep the rule at placement and add a call to the example, or require
the compiler to reject a class of definitions before use. I recommend
the call. A helper may return a reference that a later template safely
places inside the binding. A general definition-time rejection would
need to account for such helpers and conditionals. On the main-based
port, calling the original macro rejects the placement. Returning
`{ let _ = $inner; $kept }` instead gives the same error without relying
on integer addition. Returning `{ let $t = $inner; $kept }` works. The
original example stays unchanged until this is decided.

### Attribute equality on current main

[The data attribute rule](../spec/21-macros.md#derives-and-data-attributes)
requires both `Literal` and `Structural`. The former exists in the
implementation baseline. The latter belongs to the proposed static data
rules. A [literal-only attribute](../litmus-packages/macros/attribute-not-structural.reject.json)
currently passes without a reader of the attribute. Which evidence of
equality should the attribute checker require? Retain the draft requirement
and implement the corresponding law, or specify a replacement using
current logical relations and demonstrate that it supports comparison of
every legal attribute. Treating `Literal` alone as sufficient would change
the negative case. Keep this gap visible until the evidence is defined.

### Agreement between array model readers

Which representation should a derive rely on when a field's model is
a list and the element's model function is the identity? This affects
the proof of PartialEq even without options or attributes.

```proverb
use std::logical::{PartialEquiv, Equiv};

#[derive(Model(derive(PartialEquiv, Equiv)), PartialEq)]
struct Flags { bits: [bool; 2] }
```

In the library derive trial the proof of the return guarantee fails for
this field. Replacing bool with u32 succeeds. A generic record with a
field of type T instantiated with [bool; 2] also compares correctly.
The same distinction occurs for unit elements. A compiler error while
checking a handwritten version is a separate bug.

The type-directed sequence reader in `Kernel.modelFnWith` maps the
element's model function over the component list. The shape-directed
reader in `Kernel.modelOfShape` can project the list directly when the
carrier matches the requested model. For an abstract list, mapping the
identity is propositionally equal to the input by induction. It need
not reduce to the input. In particular, a theorem about a generic
component can use a different expression from a theorem about its
enclosing record.

One option is to use the same explicit map at both boundaries, including
when specializing generic code. This calls for checking existing proofs
that rely on projection alone. Another is to retain both forms and have
elaboration insert checked transport at a boundary where the conversion
is known to be the identity. Matching just the input and output types
would be insufficient for an arbitrary custom model. A third option is
to expose both views to the library with the corresponding equation,
letting derive authors request the transport explicitly. Keep ordinary
proof holes within their specified rules and validate the resulting
proof with the kernel in each case.

### Checked byte access for text in options

How should Core represent the shared view returned by `str.bytes()`?
[Text](../spec/15-text.md) specifies a shared byte slice over the same
memory and bytewise comparison. [Core](../spec/13-core.md) rules out
element and range places on `str` itself (`core.ctx.unsized`). A view must
preserve the snapshot and length, keep the source borrowed for the
lifetime of the result and never expose the bytes for writes.

This blocks the equality prerequisite of [the string options
example](../litmus-packages/macros/literal-struct.accept.json) even
without macros. A generic implementation for `Static<T>` delegates to
`T` and discharges its contract when `T: PartialEq`. It still needs
`str: PartialEq` to compare text. A handle's address or byte length
alone cannot implement equality.

One option is a Core rule for a checked shared reborrow from `&str` to
`&[u8]` used by the library method. Another is an explicit primitive
for that method, with the signature and snapshot equation checked by
Core and an erasure rule that preserves address and length. Neither
option grants direct indexing of text or requires a macro-specific
comparison. In either case check empty and multibyte strings, equal
lengths with different contents, and rejection of attempted writes.
The separate question about the Structural law still applies.

### Scalar parameters after a derive subject

How does a caller supply `d` in `macro fn pick<S>(s: Struct<S>, d: u32) -> Impl<S>`?
The [parameter rule](../spec/21-macros.md#uses) permits a concrete
`Literal` and `Structural` parameter. Replacing `Option<S>` with `u32`
in [the generic parameter rejection](../litmus-packages/macros/const-param-names-generic.reject.json)
therefore repairs the type. But `macro.use.options` gives a derive only
the fields of a final options struct, and [positional arguments](../litmus-packages/macros/derive-positional-argument.reject.json)
are expressly rejected.

Should `#[derive(pick(d = 3u32))]` bind a scalar by parameter name?
Should this signature be callable only from other macro code, with a
diagnostic at a derive use? Or must the author wrap the scalar in an
options struct even at declaration time? The last choice changes what
constitutes a passing repair. Keep the positional rejection and the
independent scalar repair visible while this is open.

## Decided on 2026-12-29 · Function generators

The [owner decision](../design/decisions/function-generators.md) replaces
mutable wrappers. Use `traced!("traced_add", add)` at module scope.
A macro receives the declaration, can forward its signature, and can
generate a call. It has no access to the body. Name-first is a convention.
The original and generated functions have separate identities, so callers
opt into the generated entry point. The draft specifies scope, proof and
visibility checks in `macro.use.function`.

### Result types in a copied signature

At what stage should [the constant-result case](../litmus-packages/macros/function-contract-broken.reject.json)
fail? It returns `0u32` inside `fn $name $(f.signature)` and expects a
postcondition error. The template must also work for a declaration
returning `bool`. Under `macro.template.opaque` the result has no known
concrete type when the macro is checked.

Prefer rejecting the constant at the definition, even for an unused
generator. Check the proof boundary separately with a well-typed call
whose precondition the generated function cannot meet. Alternatively,
defer typing the result until each use. That permits a concrete return
for certain inputs and adds a type check for every placement. Both options
reject the example. This blocks settling the expected diagnostic and
whether a forwarded result may depend on the input's concrete type.
The proposal still requires checking the generated contract in either
case.

## Log

### 2026-12-28, refreshing PRs #167, #174 and #207

The owner chose the full macro surface. This refresh keeps the decisions
on the entry points (D49), derive results (D73) and observability (N10).
N10 requires distinguishing different argument spellings whenever the
code can inspect them. Reusing results by shape and constants alone
would violate that decision.

Recheck dependencies at each port. PRs #918, #921 and #923 concern
constants and hidden evidence. #920 and #926 concern conditional trait
selection, #950 the law for cloning a Copy value, and #933 and #951
the relationship between Lean and the specification. Test single edits
against the process and target selection implemented by #625 as well
as the current driver. These branches can move independently.

### 2027-01-01, decisions on the remaining examples

The following decisions supersede the corresponding questions above.

- [Data inputs](../design/decisions/macro-structural-inputs.md) require
  both Literal and Structural at the attachment or declaration, including
  unused inputs. Structural is in the prelude.
- [Scalar parameters](../design/decisions/macro-named-scalars.md) use
  parameter names. A derive can instead use a single options record.
- [Text](../design/decisions/text-shared-bytes.md) uses a checked shared
  reborrow for the byte slice and ordinary library equality.
- [Proof sharing](../design/decisions/derive-proof-sharing.md) keeps the
  kernel check for each assembled use. The [universal implementation](macro-universal-implementation.md)
  remains independent of opt-in derives.
