# Static data: `Static<T>`, `Literal` and `Structural`

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0052 on 2026-12-10, recorded below
- **Blocks:** the revision of the macros RFC (RFC 0016), whose parameters, options and attribute values are stated with these classes
- **Rules:** `types.class.literal`, `types.class.structural`, `types.static`, `types.static.form`, `types.static.read`, `static.class`, `const.item`, `text.static`, `text.lit.trait`

## Question

[RFC 0052](../design/rfcs/0052-static-data.md) gives the language one
vocabulary for data that is in the compiled program. Accept, change or
reject it. The choices inside it, each with the recommendation the RFC
is written to:

| | Choice | Recommendation |
|---|---|---|
| S1 | The names: the type `Static<T>`, the classes `Literal` and `Structural` | As the owner chose on 2026-12-10 |
| S2 | The proposition `Static(a, v)` of `text.static`, whose name the type now takes | Rename it `StaticAt<T>(a, v)` and let it speak of a value of any `Literal` type, not only bytes |
| S3 | The trait `Literal` of `text.lit.trait`, whose name the class now takes | Rename it `FromStatic`, with `fn from_static(s: Static<str>) -> Self` |
| S4 | Whether function pointers and closures are `Literal` | No, for now. Nothing in this RFC or in macros needs it, and a later RFC can add them |
| S5 | How a `Static<T>` is formed | By the expected type alone: a constant expression or the name of a static, where `Static<T>` is expected. The other choice is a method on each static plus the literal rule |
| S6 | Whether a constant's "plain data" becomes `Literal` | Yes: one word for one property. A struct or enum used as a constant's or a static's type then writes `#[derive(Literal)]` |
| S7 | Whether logical types such as `Nat` are `Literal` | Not decided here; left for the macros work, which is where it would be used |
| S8 | Where the names live | `Static` in `std::mem`, the classes beside `Copy`, all three in the prelude |
| S9 | Whether the address of static data can be observed | Equality never observes it, so data with the same representation may be kept once. Amended after the review: see S10 |
| S10 | Whether a handle gives its address | Yes, `as_ptr`, with the `StaticAt` fact; two equal handles may or may not give the same address. The accepted strings design needs it for `CStr` |
| S11 | What a `static mut` requires of its type | `Discard`, as today. Only a `static` requires `Literal`, and a `static mut` never has a handle |
| S12 | What `Structural` is | A trait over `Eq` with one law: equal models imply identical snapshots. So run-time `==`, model `==` and snapshot `===` coincide. The derive proves it for the structural model; other types prove it by hand. The snapshot of a `Static<T>` is that of its value, without the address |
| S13 | When the expected type forms a handle | Only when `T` in `Static<T>` is known before the expression is looked at; a handle may sit inside a constant expression; a static cannot name itself |
| S14 | Whether `#[derive(Structural)]` alone asks for `Model`, `PartialEq`, `Eq` and the model's relations | No. Each is written out, and a missing one is an error that names what to add |
| S15 | Whether an ordinary generic function may take `str` or `[U]` for a type parameter | No (provisional, owner's card open): only `Static`'s own declaration, impls and members; elsewhere P0263. A written sizedness marker is left to its own RFC |
| S16 | How Core keeps the address out of a `Static<T>` snapshot | A Core type of its own, `static T`, with `Snap (static T) = Snap T` (provisional, owner's card open). Alternatives: Core special-cases the std struct by lang item; no exception and `Static<T>` not `Structural` |
| S17 | What `as_ptr` gives for an empty text or slice | A non-null pointer aligned for the element type, with the `StaticAt` fact over the empty sequence (provisional, owner's card open). Alternatives: `Option<Ptr<U>>`; a non-empty precondition |

## Log

### 2026-12-10, conversation with the owner

Raised while reviewing the macros RFC. A macro's parameters that are not
code, a macro's options and an attribute's value all need "a value the
compiler can hold when the program is compiled and compare by its parts".
The owner asked for a trait `Structural` for the second half and, after
weighing `Static` as the trait name, chose `Static` for the data and
`Literal` for the trait. `Const` and `Constant` were rejected as names.
A reference with a lifetime that never ends, written with `Ref`, was
rejected: the lifetimes library has no such lifetime. The owner does not
want `&` to be part of a type's name, which the language already rules out
(`values.modes.syntax`). The owner asked for this as its own RFC, ahead of
the macros revision.

### 2026-12-10, owner on S2 to S9

Shown the draft and the table above, the owner answered yes to every
recommendation. S7 (logical types) and the question of function pointers
under S4 stay open for a later RFC, as recommended.

### 2026-12-10, adversarial review in a fresh session

A reviewer with no part in the design read the RFC, the chapter and the
examples against the specification on main. It ran `cargo xtask check`
only. Findings and what was done:

| Finding | Done |
|---|---|
| `StaticStr` is named by the accepted `builtin.assert` and by two decided programs | Revision of `builtin.assert` listed; the two programs listed as source changes with unchanged outcomes |
| The name of a `static mut` could form a handle | Excluded in `types.static.form`; reject example added |
| `Structural` ignored `gen.derive.model.relations`, did not imply `Eq`, and `std` writes `Option`'s equality by hand | Rule and examples require the model's relations; `Structural` implies `Eq`; the `std` change is stated as waiting for derives (S12) |
| "Adds nothing to the trusted base" | Withdrawn; the widening of `trusted.static-fact` is stated |
| No operation gave the address, though `CStr` needs it | `as_ptr` added (S10) |
| The Core chapter was not addressed | Revisions of `core.dyn.static`, `core.check.accessor-def` and `core.ctx.unsized` listed; Core gains no form |
| `static mut` of a pointer type became illegal | `static mut` keeps `Discard` (S11) |
| `types.static.form` left open: handles inside constants, where the expected type reaches, generic callers, the length in the model, cycles, generic constant expressions | Each stated in the rule (S13), with examples for nesting and for an unknown `T` |
| Three accept examples did not follow from the rules, five reject examples had a second reason | Rewritten; the float-in-a-struct example removed with the reason given in the RFC |
| Revision table incomplete; generic wording; "equal data"; unsized parameters; `model!`; receivers; proof fields; stale design records | Added or reworded |

Not done: whether a bound that fails in a field's type should have its
own diagnostic code is left to the build. S10 to S13 change what the
owner agreed to on S9 and S6 and await the owner; S14 is new and open.

### 2026-12-10, owner on S10 to S12

Walked through one at a time. S10 (`as_ptr`): yes, after asking whether
it adds a soundness risk (no permission comes with the pointer, so
checked code cannot write through it; a C import that writes has a false
trusted declaration, as any import can) and whether it touches stack
addresses (no: a handle is never formed from a local). S11 (`static mut`
keeps `Discard`): yes. S12: the owner asked whether a hand-written `eq`
could be allowed with a proof that it is structural. It can with no new
proof: `PartialEq`'s contract over a structural model already says so.
The rule now excludes a hand-written model and not a hand-written `eq`.

### 2026-12-10, owner defines `Structural` by a law

The owner: `Structural` should require `Eq`, should not imply `Literal`,
and should be defined by what it means, "`==` implies `===` on the
snapshot", so that type `==`, model `==` and snapshot `===` are all the
same. Adopted as the definition. The syntactic conditions of the earlier
drafts are now only what the derive handles. The owner also agreed that
the snapshot of a `Static<T>` leaves the address out, and asked what
sets `Static` apart from `Vec`: a `Vec` holds a permission about its
buffer's address, a `Static<T>` holds none and its data is never
written or freed.

### 2026-12-10, owner on S13

Agreed: a handle is formed only when the expected type is a `Static<T>`
with `T` known, a handle may sit inside a constant expression, and a
static cannot name itself. The owner asked what a string literal is when
no `Static` is expected, since `&str` is not a type. Answer recorded: by
`text.lit.str` it is a constant place of type `str`. It is passed where
a `&str` parameter is expected, or named with `let s = &"hi";`, which
binds an alias of the place (`values.alias`) and not a value. `&` is a
mode in both.

### 2026-12-10, owner on S14

`#[derive(Structural)]` implies no other derive. `Model`, `PartialEq`,
`Eq` and the model's relations are written out, and a missing one is
reported with what to add. With this S10 to S14 are all answered.

### 2026-12-10, accepted

After going through S10 to S14 one at a time, the owner was asked in the
project conversation to accept RFC 0052 and answered "sure". RFC 0052 is
accepted with S1 to S6 and S8 to S14 as the tables and the log above
record them. S7 (logical types as `Literal`) and function pointers and
closures as `Literal` (the deferred half of S4) stay open and block
nothing. The build follows the RFC's implementation sequence.

### 2026-12-12, owner's review of PR #165

The owner reviewed the PR before merging it and asked for changes. All
five findings are fixed:

1. The law of `Structural` applied `model!` to logical snapshots, which
   stay themselves under `logic.capture`. It now reads
   `h: @(Self::model(a) == Self::model(b))`.
2. `as_ptr` had one signature, `Ptr<T>`, that `str` would instantiate as
   `Ptr<str>`. It now has three: `Ptr<T>` for a sized `T`, `Ptr<U>` for
   `Static<[U]>`, `Ptr<u8>` for `Static<str>`. The first names `T`
   outside `Static`, where a type parameter never stands for an unsized
   type (`types.static`), so the three never apply to one handle.
3. `literal-generic.accept` matched the static `LIMIT` by value, a move
   `core.check.static` forbids; it matches `&LIMIT`.
4. `structural-written-model.reject` wrote a model that dropped `note`,
   so the derived `PartialEq` broke its contract on its own; the model is
   now faithful (both fields), and only P0261 is left to report.
5. `Structural` for tuples follows RFC 0064 (`gen.std.tuple-impl`): 1 to
   12 components, since a longer tuple has no `Eq`.

Main merged in (CHANGELOG: both entries kept). The 15 litmus marks of
the RFC's new cases are not recorded here: a design PR may not change
`litmus_marks.txt` (pr-check), and design-only CI runs the base corpus;
the build PR records them.

### 2026-12-12, fresh review after the fixes

A fresh-session review confirmed fixes 1, 3 and 5 and found that fix 2's
three `as_ptr` impls overlap under `mod.method.clash` and
`gen.impl.coherence`: nothing in the language separates a sized `T` from
`str` or `[U]` by its head. Pending the owner's choice, `as_ptr` is
defined only for `Static<str>` and `Static<[U]>`, whose heads are
distinct; a sized value that C must see is a one-element slice. The
alternative is an explicit sizedness marker (`T: ?Sized` style) with a
coherence clause, a new language mechanism. Also fixed: the written
model in `structural-written-model` and `Meters` used `Snap<u32>` where
`Nat` is expected (`u32::model(..)`); `Meters` derives `PartialEq, Eq`;
`read-without-permission` used `model(s)`, which source logic does not
have; tuple cap in the RFC text; `Structural` called a trait, not a
class, throughout; CHANGELOG on what `from_static` took; the rule on
where a type parameter stands for an unsized type lists every position;
the handle's own `get`/`as_ptr` shadow `T`'s; distinct statics are not
proved to have distinct addresses.

### 2026-12-12, owner on `as_ptr`

The owner chose "only text and slices": `as_ptr` is defined for
`Static<str>` (a `Ptr<u8>`) and `Static<[U]>` (a `Ptr<U>`), with no new
sizedness mechanism. A sized case can come with a later RFC on
sizedness without breaking these.

### 2026-12-12, owner's second review at 44e5ec622

Five findings. Fixed without a choice: the `from-static` example imports
`std::text::FromStatic`, and the revision of `text.lit.trait` says the
trait is declared there and is not in the prelude; the P0261 page uses
the corrected faithful model of the litmus example. Three needed a
choice; each was put to the owner on a card, and the text follows the
recommendation until he answers:

- S15: `g(a)` with `T = str` contradicted the rule that only `Static`'s
  own items take an unsized type. The example is now a rejection
  (P0263, new planned code), with `unsized-type-argument.reject`; the
  revision of `types.param.type` is listed.
- S16: the snapshot exception was not in the revision table, and Core
  called the handle an ordinary struct, which `types.logical.snapshot`
  would snapshot field by field. The handle is now the Core type
  `static T`, whose snapshot type is `Snap T`; revisions of
  `core.syntax.types` and `types.logical.snapshot` are listed, and the
  claim that Core gains no form is withdrawn.
- S17: `as_ptr` on an empty text or slice gives a non-null, aligned
  pointer whose fact is over the empty sequence;
  `empty-text-address.accept` covers it.
