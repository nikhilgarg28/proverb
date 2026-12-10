# Needs lists, and a contract for `drop`

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0049; `Drop` for types whose cleanup touches a root or a lifetime; handles in the Rust bridge (RFC 0016 draft); the owner's planned asynchronous drop
- **Rules:** `fn.needs.list`, `fn.needs.list.member`, `fn.needs.list.item`, `fn.needs.list.entry`, `fn.needs.list.find`, `fn.needs.list.abstract`, `fn.needs.list.slot`, `fn.needs.list.same`, `values.drop.contract`, `values.drop.call`, `values.drop.before-gives`, `values.drop.discard`, `values.drop.fields`, `values.drop.derive`, `values.drop.param`, `values.drop.trait`, `values.drop.discharges`, `types.class.discard`, `types.class.discard.fields`, `gen.trait.perm`, `gen.std.iter`, `fn.closure.move.needs`, `mem.alloc.heap`

## Question

Should a trait be able to leave a named list of borrowed permissions to
its implementations, and should `Drop::drop` have a contract stated with
one, as [RFC 0049](../design/rfcs/0049-needs-lists-and-drop-contracts.md)
proposes? The table has the choices that remain. The log has what the
owner already decided in conversation.

| # | Question | Options | Recommended |
|---|---|---|---|
| N1 | May a needs list hold a permission by value? Blocks `fn.needs.list` and `fn.needs.list.abstract` | (a) No: entries are `&`, `&mut` or proofs, and a consumed permission is an entry of the method's own `needs` block or an associated type. (b) Yes: an abstract list may then be passed on once, and generic code treats every abstract list as usable once | (a). The owner agreed in conversation to "`&`, `&mut` or by value"; (a) narrows that, because with (b) a generic loop could not call `next` twice |
| N2 | May a module declare a needs list as an item, such as `pub needs HostIo = (&Fs, &Net);`? Blocks `fn.needs.list.item` | (a) Yes. (b) No: lists are trait members only | (a): it is the bundle of roots that RFC 0019's signatures want, at no cost beyond the member form |
| N3 | May a function take a needs list as a generic parameter, and may a function type carry a `needs` block that names one? Blocks nothing in this RFC | (a) Defer both. (b) Add `<needs N>` now | (a): function types have no contract today, and the owner left variadics open |
| N4 | Does a container get a `Drop`? Blocks how `Vec` is ended | (a) No, as `mem.alloc.heap` says: it is ended by a call that takes the allocator, since an allocator is a runtime value and a list holds none. (b) Revisit with RFC 0020, by storing in the container what freeing needs, or by a logical permission that stands for the allocator | (a) for this RFC; (b) is a separate decision |
| N5 | May a `Drop` implementation bound by `Drop` (or `Drop<Gives = ()>`) a parameter the type marks `?Discard`? Blocks `values.drop.param`, `Box`, `Option` and every derive on a generic type | (a) Yes, that one addition to the bounds the type declares. (b) No: keep the core-conformance check (R1g of `witness-table-dictionaries`) exact, and declare such types with `T: ?Discard + Drop`, so they cannot hold a linear value | (a) |
| N6 | May a `move` closure borrow a permission by `&mut` through its list? Blocks nothing in this RFC | (a) Defer: `fn.closure.move.needs` keeps "shared only". (b) Allow it now | (a) |
| N7 | Is a needs list a set or a sequence? Blocks `fn.needs.list.find`, `fn.needs.list.same`, `fn.needs.list.slot` and every adapter whose list names two others | (a) A set: nested lists are flattened and entries of one permission type merge into one, `&mut` if any is. (b) A sequence: `(I::Needs, F::Needs)` asks for each entry separately, so two parts that both borrow `&mut Journal` cannot be combined, and two lists with the same entries in another order differ | (a). Not checked against a model. Its cost: a function that needs two permissions of one type at once cannot say so through a list, and writes them in its own `needs` block |
| N8 | Is an abstract `T::Gives` linear by default? Blocks `values.drop.call`, `values.drop.derive` | (a) Yes: generic code that lets a `T: Drop` go must consume what it gives, or bound `T: Drop<Gives = ()>`. (b) Require `Gives = ()` in every generic `Drop` bound | (a) |

## Log

### 2026-12-10, RFC 0049 draft

Raised from the review of the Rust interop RFC, where a Rust value held by
Proverb needs a `drop` that borrows roots and lifetimes. The owner said
`drop` is to gain permissions for asynchronous drop as well.

Decided by the owner in conversation, and written into the RFC:

- `drop` may have `needs` and `gives`.
- What `drop` gives is an ordinary associated type. Modes matter only for
  inputs, so only `needs` gets a named list.
- A list is named `needs`, so that it states that its entries are logical
  and fungible. A general parameter list, and variadics, stay open.
- A list is written bare in a `needs` block, with no splice: it is one
  entry and one `#` position. This follows the owner's 2026-12-06 decision
  that a tuple requirement counts as one argument.
- A type with no `Drop` is dropped structurally only when nothing is
  needed. Otherwise its declaration says what it is; a derive writes the
  list out.
- A `Drop` implementation may apply to some instances of a generic type,
  the others being linear (N5 records the exact rule for confirmation).
- The feature is to be used throughout `std` and the examples: `Iterator`,
  `using`, closures, allocators.
- An error where a value is dropped without its needs points at the drop
  and at where the permission went.

Not decided, and left as it is: `Scope` (RFC 0015 is not accepted) would
declare one list where its draft had `Needs` and `NeedsMut`.

### 2026-12-10, adversarial review

A separate agent read the RFC, chapter 49 and the rules they revise, and
reported fifteen findings. Nothing was run.

| # | Finding | Answer |
|---|---|---|
| 1 | Generic code could abandon a linear `T::Gives` | `values.drop.call`: an unknown `Gives` is linear; `Drop<Gives = ()>` says otherwise (N8) |
| 2 | `Discard` was not defined for tuples, arrays, closures and unions | `values.drop.discard` now says, by form |
| 3, 4, 14 | Two lists with a shared `&mut` entry could not be combined; equality depended on order; a duplicate entry had no meaning | A list is a set (N7) |
| 5 | An abstract list inside a known list was not held | `fn.needs.list.abstract` |
| 6 | "Every `Discard` type satisfies `Drop`" had no implementation behind it, and `x.drop()` double-dropped | Compiler-supplied `Drop`, an exception to `gen.impl.no-blanket`; `drop` is not called by name |
| 7 | The revision table missed four rules | Rows added |
| 8 | `.same` and `.slot` were unclear at a trait member call; `gives(())` had to be written | Clarified; `gives` may be left out |
| 9 | `before-gives` did not cover `return` or a written `drop` | Covered |
| 10, 11 | Three examples did not test their rule | Replaced |
| 12 | Missing boundary examples | Nine added |
| 13 | Statics, closure captures, drop order against permission locals, destructuring a conditionally-`Drop` type | Not decided; listed in the RFC's unresolved questions |
| 15 | A `Discard` permission given by an implicit drop is lost silently | Listed there too |

The set rule and the linear default for `Gives` are the review's
consequences that change semantics, so they are N7 and N8 for the owner.
