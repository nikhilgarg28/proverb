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

1. **`#[lang = "name"]` in `std`, checked against a table in the
   specification (recommended).** There is one mechanism for rule items and
   intrinsic bindings. Renaming `std` changes no rule. Each item is checked
   against its rule.
2. **A table of paths in the compiler.** There is no new syntax, but the
   table and `std` can disagree without anything noticing, and nothing
   checks signatures.
3. **Keep the present matching.** This is the cheapest option, but it
   breaks `core.check.intrinsic`, and every rename of `std`, RFC 0017's
   included, becomes compiler work.

The owner chose option 1 in principle, and added that the grammar of
attributes must be closed: a small table of attribute names, with users'
macros only inside them, as in `#[derive(Trait)]` and `#[wrap(m(..))]`.
That leaves this question: how is the std-only marker spelled?

- **A. `#[lang = "deed"]`, one row of the closed table, reserved to `std`
  (recommended).** This is the smallest form. The table records who may
  write each attribute.
- **B. `#[mark(lang = "deed")]`, a general marker reserved to `std`.** It
  leaves room for other compiler markers under one name, at the cost of
  nesting with a single member today.

Further sub-questions, each with a recommendation:

- One attribute for rule items and intrinsic bindings, or two?
  *Recommended: one.*
- Lang names in RFC 0017's vocabulary (`charter`, `asset`, `deed`)?
  *Recommended: yes, landing after 0017.*
- Add the operator traits (`PartialEq` and the others) to the table now?
  *Recommended: yes, if chapter 6 names them as the meaning of the
  operators. Otherwise add them with the RFC that does.*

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
