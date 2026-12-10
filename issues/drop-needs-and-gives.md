# Needs lists, and a contract for `drop`

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0049; `Drop` for types whose cleanup touches a root or a lifetime; handles in the Rust bridge (RFC 0016 draft); the owner's planned asynchronous drop
- **Rules:** `values.drop.contract`, `values.drop.call`, `values.drop.before-gives`, `values.drop.discard`, `values.drop.fields`, `values.drop.derive`, `values.drop.param`, `values.drop.trait`, `values.drop.discharges`, `types.class.discard`, `types.class.discard.fields`

## Question

Should `Drop::drop` have a contract, stated with three associated
permission types, as
[RFC 0049](../design/rfcs/0049-drop-contracts.md) proposes? The table has
the choices that remain. The log has what the owner already decided in
conversation.

| # | Question | Options | Recommended |
|---|---|---|---|
| N1 | Does a container get a `Drop`? Blocks how `Vec` is ended | (a) No, as `mem.alloc.heap` says: it is ended by a call that takes the allocator, since an allocator is a runtime value and `drop` takes none. (b) Revisit with RFC 0020, by storing in the container what freeing needs, or by a logical permission that stands for the allocator | (a) for this RFC; (b) is a separate decision |
| N2 | May a `Drop` implementation bound by `Drop` a parameter the type marks `?Discard`? Blocks `values.drop.param`, `Box`, `Option` and every derive on a generic type | (a) Yes, that one addition to the bounds the type declares. (b) No: keep the core-conformance check (R1g of `witness-table-dictionaries`) exact, and declare such types with `T: ?Discard + Drop`, so they cannot hold a linear value | (a) |
| N3 | May a `&mut` tuple of fungible permissions in a `needs` block be discharged from separate permissions, relaxing `perm.tuple.mut`? Blocks a `NeedsMut` of more than one permission, and a derived `Drop` over fields whose drops borrow mutably | (a) Defer: `NeedsMut` is one permission or `()`, and `derive(Drop)` requires its fields' `NeedsMut` to be `()`. (b) Relax it in this RFC | (a). It is a change to RFC 0003's rule with its own soundness question, and a drop that mutates two permissions is rare |
| N4 | Should associated types have defaults, so an implementation of `Drop` writes only the types it uses? Blocks nothing | (a) Defer to its own proposal. (b) Add here | (a) |

## Log

### 2026-12-10, RFC 0049 draft

Raised from the review of the Rust interop RFC, where a Rust value held by
Proverb needs a `drop` that borrows roots and lifetimes. The owner said
`drop` is to gain permissions for asynchronous drop as well.

Decided by the owner in conversation, and written into the RFC:

- `drop` may have `needs` and `gives`.
- What `drop` gives is an ordinary associated type. Modes matter only for
  inputs.
- A type with no `Drop` is dropped structurally only when nothing is
  needed. Otherwise its declaration says what it is; a derive writes the
  list out.
- A `Drop` implementation may apply to some instances of a generic type,
  the others being linear (N2 records the exact rule for confirmation).
- An error where a value is dropped without its needs points at the drop
  and at where the permission went.

That draft also proposed needs lists, a trait member naming a list of
borrowed permissions with mixed modes, which the owner had agreed to in
outline. See the entry below for its withdrawal.

### 2026-12-10, adversarial review

A separate agent read the RFC, chapter 49 and the rules they revise, and
reported fifteen findings. Nothing was run.

| # | Finding | Answer |
|---|---|---|
| 1 | Generic code could abandon a linear `T::Gives` | `values.drop.call`: an `Gives` is declared `?Discard`, so `gen.assoc.discard` applies; `Drop<Gives = ()>` leaves nothing to consume |
| 2 | `Discard` was not defined for tuples, arrays, closures and unions | `values.drop.discard` now says, by form |
| 3, 4, 14 | Two lists with a shared `&mut` entry could not be combined; equality depended on order; a duplicate entry had no meaning | Lists only; withdrawn |
| 5 | An abstract list inside a known list was not held | `fn.needs.list.abstract` |
| 6 | "Every `Discard` type satisfies `Drop`" had no implementation behind it, and `x.drop()` double-dropped | Compiler-supplied `Drop`, an exception to `gen.impl.no-blanket`; `drop` is not called by name |
| 7 | The revision table missed four rules | Rows added |
| 8 | `.same` and `.slot` were unclear at a trait member call; `gives(())` had to be written | Clarified; `gives` may be left out |
| 9 | `before-gives` did not cover `return` or a written `drop` | Covered |
| 10, 11 | Three examples did not test their rule | Replaced |
| 12 | Missing boundary examples | Nine added |
| 13 | Statics, closure captures, drop order against permission locals, destructuring a conditionally-`Drop` type | Not decided; listed in the RFC's unresolved questions |
| 15 | A `Discard` permission given by an implicit drop is lost silently | Listed there too |

The review was of the draft with needs lists. Findings 3, 4, 5, 8 (in
part) and 14 concern lists only and fall away with them.

### 2026-12-10, needs lists withdrawn

Walking through the list decisions, the owner first accepted that a list
is a set and that list entries carry no names, then asked what lists buy
over two associated types once they can hold nothing by value. The
answer: one member where there are two, several `&mut` permissions, and
merging when lists are combined. The owner decided that is not worth a
language feature. The RFC was rewritten around `Needs`, `NeedsMut` and
`Gives`; needs lists are its recorded alternative, with the merging case
as the reason to return to them. The former N1 to N3, N6 and N7 are gone
with the feature; the former N4 and N5 are N1 and N2; N3 and N4 are new.
The former N8 was not a choice: it is `gen.assoc.discard` applied to
`Gives`.

Nothing changes for `Iterator`, closures or `Allocator`, which keep
`type Needs` borrowed shared.
