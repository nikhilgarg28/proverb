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
| N5 | May a `Drop` implementation bound by `Drop` a parameter the type marks `?Discard`? Blocks `values.drop.param`, `Box`, `Option` and every derive on a generic type | (a) Yes, that one addition to the bounds the type declares. (b) No: keep the core-conformance check (R1g of `witness-table-dictionaries`) exact, and declare such types with `T: ?Discard + Drop`, so they cannot hold a linear value | (a) |
| N6 | May a `move` closure borrow a permission by `&mut` through its list? Blocks nothing in this RFC | (a) Defer: `fn.closure.move.needs` keeps "shared only". (b) Allow it now | (a) |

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
