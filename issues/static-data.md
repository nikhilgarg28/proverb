# Static data: `Static<T>`, `Literal` and `Structural`

- **Kind:** decision
- **Status:** open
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
| S9 | Whether the address of static data can be observed | No operation gives it, so equal data may be kept once. A later operation that gives it would say that equal data may or may not share an address |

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
