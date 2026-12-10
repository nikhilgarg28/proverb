# Needs lists, and a contract for `drop`

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0049; `Drop` for types whose cleanup touches a root or a lifetime; handles in the Rust bridge (RFC 0016 draft); the owner's planned asynchronous drop
- **Rules:** `perm.tuple.parts`, `gen.trait.perm.modes`, `perm.tuple.mut`, `gen.trait.perm`, `gen.std.iter`, `fn.closure.move.needs`, `mem.alloc.heap`, `values.drop.contract`, `values.drop.call`, `values.drop.before-gives`, `values.drop.discard`, `values.drop.fields`, `values.drop.derive`, `values.drop.param`, `values.drop.trait`, `values.drop.discharges`, `types.class.discard`, `types.class.discard.fields`

## Question

Should `Drop::drop` have a contract, stated with three associated
permission types, and should every trait that leaves borrowed
permissions to its implementations state them as `Needs` and `NeedsMut`,
as
[RFC 0049](../design/rfcs/0049-drop-contracts.md) proposes? The table has
the choices that remain. The log has what the owner already decided in
conversation.

| # | Question | Options | Recommended |
|---|---|---|---|
| N1 | Does a container get a `Drop`? Blocks how `Vec` is ended | (a) No, as `mem.alloc.heap` says: it is ended by a call that takes the allocator, since an allocator is a runtime value and `drop` takes none. (b) Revisit with RFC 0020, by storing in the container what freeing needs, or by a logical permission that stands for the allocator | **Decided 2026-12-10: (a).** (b) is a separate decision, with the container design |
| N2 | May a `Drop` implementation bound by `Drop` a parameter the type marks `?Discard`? Blocks `values.drop.param`, `Box`, `Option` and every derive on a generic type | (a) Yes, that one addition to the bounds the type declares, with the parameter's `Needs`, `NeedsMut` and `Gives` constrained to `()` at most. (b) No: keep the core-conformance check (R1g of `witness-table-dictionaries`) exact, and declare such types with `T: ?Discard + Drop`, so they cannot hold a linear value | (a) |
| N3 | May a `&mut` tuple of fungible permissions in a `needs` block be discharged from separate permissions, relaxing `perm.tuple.mut`? Blocks a `NeedsMut` of more than one permission, and a derived `Drop` over fields whose drops borrow mutably | (a) Defer: `NeedsMut` is one permission or `()`, and `derive(Drop)` requires its fields' `NeedsMut` to be `()`. (b) Relax it in this RFC | **Decided 2026-12-10: (b)**, as `perm.tuple.parts`, and with it `NeedsMut` on `Iterator`, the closure traits and `Allocator` (`gen.trait.perm.modes`) |
| N4 | Should associated types have defaults, so an implementation of `Drop` writes only the types it uses? Blocks nothing, but every implementation of `Iterator`, a closure trait, `Allocator` or `Drop` writes `type NeedsMut = ();` without it | (a) Defer to its own proposal. (b) Add here | (a), soon |
| N5 | When are a scope's permissions let go, against the drops of its runtime values? Blocks `values.drop.order` and the verdict of any program that binds a permission after the value whose drop needs it | (a) After: runtime values are dropped newest first and each drop may use any permission of the scope; leftover permissions go last. (b) In declaration order with everything else: `let e = entry(); let mut j = journal();` is then rejected, and the user reorders or drops by hand | (a). Permissions erase, so their order has no run-time meaning |
| N6 | Are permission tuples equal up to their parts, so that `(A)` is `A` and `((), ())` is `()`? Blocks `perm.tuple.parts`, `values.drop.discard` and bounds such as `F::Needs = ()` on adapters | (a) Yes. (b) No: tuples are compared as written, and an adapter over parts that need nothing does not satisfy `Needs = ()` | (a). It is a type equality that only permission tuples have |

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

### 2026-12-10, one shape for borrowed permissions

The owner asked what stops a `&mut` tuple being assembled from parts and
whether `Iterator`, closures and `Allocator` should have `NeedsMut` as
`Drop` does. Decided, and written into the RFC:

- N3: a `&mut` tuple of permissions is found part by part, by distinct
  permissions (`perm.tuple.parts`, replacing `perm.tuple.mut`).
- `Iterator`, the closure traits and `Allocator` declare `Needs` and
  `NeedsMut` (`gen.trait.perm.modes`). A closure may borrow a permission
  mutably. This revises accepted rules of RFC 0003, RFC 0041 and the
  closure rules; the migration is expectation changes for the build.
- N1: containers keep no `Drop` in this RFC. The owner's idea for a
  later one, `needs` carrying a runtime value found by type, is recorded
  in the RFC.

Accepted by the owner as a known gap: parts that borrow one permission
mutably, or one shared and one mutably, cannot be combined.

### 2026-12-10, second adversarial review

A separate agent read the rewritten RFC, chapter 49 and the rules they
lean on, and reported eleven findings. It ran nothing but
`cargo xtask context`.

| # | Finding | Answer |
|---|---|---|
| 1 | Rules that exclude "linear" types let a type whose drop has needs through: `forget<T>(x: T)` accepted `File` | `values.drop.discard` now reads every such rule as "not `Discard`"; rows added |
| 2 | An implementation bounded by `Drop<Needs = Fs>` passes `u32` by, and the instance is `Discard` by its fields: selection by an associated type | `values.drop.param`: the added bound constrains the three types to `()` only |
| 3 | `gen.trait.contract` requires an exact restatement; the draft let implementations omit and flatten entries | Implementations restate `needs(&Needs, &mut NeedsMut)` exactly |
| 4 | Drop order against permission locals, and where `Gives` lands at a block end or a join, changed verdicts and was unstated | `values.drop.order` (N5) |
| 5 | No normal form for permission tuples: is `((), ())` the same as `()`? | Equal up to parts (N6) |
| 6 | `derive(Drop)`: recursive types make a cyclic `Needs`; a parameter inside `Maybe<T>` got no bound; merging is by field type, not permission | Recursive types rejected by the derive; the bound goes on every parameter that occurs in a field type; the last is stated as a limit |
| 7 | A closure using a permission both ways put it in both types; "the traits closures implement" are not standard traits | In `NeedsMut` only; wording fixed |
| 8 | RFC 0003 is `draft` in this tree; RFC 0024 is not in it | Said so in the RFC |
| 9 | `perm.tuple.parts`: `()` components, collisions with other entries, whole places | Rewritten |
| 10 | Rows missing from the revision table | Added |
| 11 | Four weak examples and four missing rejected cases | Fixed and added |

N5 and N6 are the consequences that are the owner's to decide.
