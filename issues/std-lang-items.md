# How the compiler finds the declarations of std that rules name

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0018; the removal of name and path matching from the compiler ([core-conformance](core-conformance.md))
- **Rules:** `mod.std.trusted`, `core.check.intrinsic`, `ops.using`, `perm.rules`

## Question

Rules name declarations of `std`, such as the trait `Scope`, the token
rules and the runtime primitives. The compiler today recognizes them by
module path and spelling, and in erasure by prefixes of mangled names.
How should a rule's declaration be identified?

## What it blocks

[RFC 0018](../design/rfcs/0018-lang-items.md), and the parts of the
conformance work that remove name matching from elaboration and erasure.

## Options

1. **Mark them in `std` with the macros RFC's data attribute, carrying a
   value of a struct the specification declares (recommended):**
   `#[attr(Lang { item: "deed" })]`. It adds no attribute name. `Lang`'s
   field is private to `std`, so ordinary visibility keeps the mark out of
   user code. Each item is checked against its rule.
2. **`#[lang = "deed"]` as its own std-only attribute.** It is shorter, but
   it is a second mechanism beside `attr`, and it needs a rule of its own to
   keep it out of user code.
3. **A table of paths in the compiler.** There is no new syntax, but the
   table and `std` can disagree without anything noticing, and nothing
   checks signatures.
4. **Keep the present matching.** This breaks `core.check.intrinsic`, and
   every rename of `std` becomes compiler work.

Sub-questions, each with a recommendation:

- The field name of `Lang` (`item`, or `area` as first suggested)?
  *Decided by the owner: `item`.*
- `item` names in RFC 0017's vocabulary (`charter`, `asset`, `deed`)?
  *Recommended: yes, landing after 0017.*
- Order relative to the macros RFC? *Decided by the owner: 0018 lands
  after it.*
- `attr` on every declaration and member? *Decided by the owner: yes,
  through the revision of `macro.attr` in RFC 0018.*
- Add the operator traits to the table now? *Recommended: yes, if chapter 6
  names them as the operators' meaning.*

## Log

### 2026-12-08, audit of the compiler foundations

Raised by the read-only audit of the compiler and Lean model on main at
715732c2, finding 3. Drafted RFC 0018 with option 1.

### 2026-12-08, owner, project thread

The owner accepted marking the language items in `std`, and asked for a
closed table of attribute names with users' macros only inside them, with
`lang` unusable by user code. RFC 0018 now proposes `mod.attr.closed` and
`mod.attr.std`, and gives the spelling of the marker as the remaining
choice.

### 2026-12-08, owner, project thread

The owner pointed to the macros RFC's `attr`, which takes a struct value,
and suggested `#[attr(Lang{area: "deed"})]` or a version of it. RFC 0018 now
uses `#[attr(Lang { item: "deed" })]`. The `lang` attribute and the rule
`mod.attr.std` are withdrawn, and visibility of `Lang`'s field keeps the
mark in `std`.

### 2026-12-08, owner, project thread

The owner confirmed three points of RFC 0018: the field of `Lang` is named
`item`; `macro.attr` is revised so that `attr` may be written on every
declaration and member; and RFC 0018 lands after the macros RFC, so it does
not add a limited `attr` of its own. Still open: `item` names in RFC 0017's
vocabulary, and whether the operator traits join the table now.

### 2026-12-09, owner, project thread

The owner chose language items now (option 1), landing on the `attr(..)`
row that RFC 0028 (accepted) put in the closed table of attributes, and no
longer after the macros RFC. RFC 0018 drops its own closed set
(`mod.attr.closed`, superseded by `syntax.attr`) and adds `mod.attr.value`.
The table gains rows for the operator traits of RFC 0037, the comparison
traits, `Option`, `Result`, the assurances, `Index`, `Deref`, and primitive
bindings named `intrinsic.<op>.<mode>.<type>`. The new open questions are
L1 to L4, listed in the RFC with recommendations: L1 yes; L2 rows bind with
RFC 0037; L3 as written; L4 an error.
