# A contract for `drop`, and one permission for two parts

- **Kind:** decision
- **Status:** open
- **Blocks:** a `Drop` for `Vec`, `Box` and whatever holds one; a `Drop` that waits (RFC 0150); handles in the Rust bridge (RFC 0048 draft)
- **Rules:** `perm.tuple.parts`, `perm.merged`, `core.check.merged`, `gen.trait.perm.modes`, `values.drop.contract`, `values.drop.call`, `values.drop.order`, `values.drop.before-gives`, `values.drop.discard`, `values.drop.fields`, `values.drop.derive`, `values.drop.param`, `mem.containers.drop`, `perm.tuple.mut`, `gen.trait.perm`, `gen.std.iter`, `fn.closure.needs.type`, `ops.using.deed`, `mem.containers`, `mem.alloc.heap`, `values.drop.trait`, `values.drop.discharges`, `types.class.discard`, `types.class.discard.fields`, `fn.contract.ambient`

## Question

Should `Drop::drop` have a contract, stated with three associated
permission types, and should every trait that leaves borrowed
permissions to its implementations state them as `Needs` and `NeedsMut`,
as
[RFC 0049](../design/rfcs/0049-drop-contracts.md) proposes? The table has
all the choices, which are made, but for N4, left for later. The entry of
2026-12-26 on the review lists what the text settles without having asked.

| # | Question | Options | Recommended |
|---|---|---|---|
| N1 | Does a container get a `Drop`? | (a) No: it is ended by a call that takes the allocator. (b) Yes: its `drop` borrows the allocator, found by its type like any entry of a `needs` block | **Decided 2026-12-26: (b)**, `mem.containers.drop`. It replaces (a), decided 2026-12-10 when an entry could not be a run-time value |
| N2 | May an implementation of `Drop` bound by `Drop` a parameter that the type marks `?Discard`? | (a) Yes, that one addition to the bounds that the type declares, with the parameter's `Needs`, `NeedsMut` and `Gives` constrained to `()` at most. (b) No: such types are declared with `T: ?Discard + Drop`, so they cannot hold a linear value | **Decided 2026-12-10: (a)**, narrowed on 2026-12-26 to `Gives` alone (see the log) |
| N3 | May a `&mut` tuple of fungible permissions in a `needs` block be discharged from separate permissions, relaxing `perm.tuple.mut`? | (a) Defer. (b) Relax it in this RFC | **Decided 2026-12-10: (b)**, `perm.tuple.parts`, and with it `NeedsMut` on `Iterator`, the closure traits and `Allocator` (`gen.trait.perm.modes`, `mem.alloc.needs`) |
| N4 | Should associated types have defaults, so that an implementation writes only the types that it uses? | (a) Defer to its own proposal. (b) Add here | **Deferred 2026-12-10** |
| N5 | When are a scope's permissions let go, against the drops of its run-time values? | (a) After them: each drop may use any permission of the scope. (b) In declaration order with everything else: `let e = entry(); let mut j = journal();` is then rejected | **Decided 2026-12-10: (a)**, `values.drop.order` |
| N6 | Are tuples of permissions one type if their parts are the same, so that `((), ())` is `()`? | (a) Yes. (b) No: types are compared as written. An entry is still found part by part, and one without parts asks for nothing | (b) since 2026-12-26, before: (a). It is how types are compared today, and nothing here needs more, so the question is withdrawn |
| N7 | Is a container over `Malloc` `Discard`, so that any code may let it go, since anyone may make a `Malloc`? | (a) Yes, as is every type whose `drop` needs only ambient permissions. (b) No: a `Vec` is dropped where its allocator is in scope, whichever that is | **Decided 2026-12-26: (b)** |
| N8 | Does the compiler go on making a missing `&mut Malloc` at a call (`fn.contract.ambient`, RFC 0090)? Blocks nothing here | (a) Yes. (b) No: `Ambient` is removed, and a function that uses `Malloc` lists it | **Decided 2026-12-26: (a) for now.** [An issue](ambient-permissions.md) keeps the question |
| N9 | May two parts that borrow the same permission mutably be combined? | (a) No, as in the first versions. (b) Yes, by a type `Merged<A, B>` that asks for each side separately. (c) A rule for `drop` alone | **Decided 2026-12-26: (b)**, `perm.merged` |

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

### 2026-12-10, N2 and N5 decided

The owner agreed to (a) for both. N6 was asked and not answered.

### 2026-12-26, containers, `Merged`, and a `drop` that waits

Raised while the concurrency RFCs (0134, 0150 and 0151) were designed. The owner decided:

- a `drop` may list `&mut Suspend`, like any other permission. Std does not use that where cleanup can fail in a way that matters;
- `Vec` and `Box` get a `drop` that borrows their allocator (N1). With RFC 0090 an allocator became an ordinary entry of a `needs` block, found by its type, so the reason against it is gone. The owner had decided on 2026-12-19 that a container's `drop` would [take it so](../design/decisions/containers-take-allocator-through-needs.md);
- two parts that need the same permission can be combined (N9). The gap accepted on 2026-12-10 would now be the normal case, as in a vector of vectors in one arena. The type is called `Merged`. `Union` was considered, but `union` is a keyword.

### 2026-12-26, rewritten for today's rules

The text was from a time before RFCs 0080, 0090, 0123, 0133 and 0139. What changed besides the decisions above:

- **`Merged` is a type of its own.** The first idea was that it stands for the tuple of the distinct parts. Whether two parts are the same can depend on logical arguments, as with `Arena<k, B>` and `Arena<j, B>`. These do not exist at run time, so the number of pointers to pass would not be known.
- **N2 is narrower.** The answer of 2026-12-10 let an implementation also constrain a parameter's `Needs` and `NeedsMut` to `()`. Since then a type that is passed by could be one that can be dropped, such as a `Vec`. Its container's `drop` would be left out without a word. With `Gives = ()` alone, what is passed by is linear.
- **`Allocator` is left out.** Its trait has no `Needs` any more.
- **The derive works for types that contain themselves.** Trees of vectors are common, and each would have to write its `Drop`.
- **Tuples, arrays and closures get the derived `drop` by themselves.** They were linear if a part was not `Discard`. Then a `Vec` could be dropped, and a tuple with one in it could not. They have no declaration to say what they are, and hide nothing.

The last two follow from the owner's decisions and were not asked separately.

### 2026-12-26, no exception for `Malloc`

`Malloc` is an ambient permission: anyone may make one, and the compiler does so where a call lacks it. It was proposed that a type whose `drop` needs only ambient permissions be `Discard` (N7), so that `fn first<T>(a: T, b: T) -> T` takes a `Vec` over `Malloc`. The owner refused: the compiler should not treat `Malloc` in a special way, and a `Vec` can be dropped as long as what its `drop` needs is in scope.

That raised N8. `Malloc` is the only type in std that is ambient. The owner keeps this for now, and
[ambient-permissions.md](ambient-permissions.md) is for looking at it again.

### 2026-12-26, third adversarial review

A separate agent read the rewritten text, the rules that it touches and std's code, and reported nine points that had to be fixed and eight smaller ones. It ran nothing of the new rules, because no compiler has them.

| # | Finding | Answer |
|---|---|---|
| 1 | Accepted rules forbid taking apart a value whose type implements `Drop`. `Option` would derive it, so `unwrap` and `?` were refused, and so was `let (v, n) = pair;` | `values.drop.contract` tells a type's own `drop` from a supplied one. Only the first keeps a value whole |
| 2 | After a write to one side of a `Merged`, a fact about the other stayed known, also at a join | Every write or `&mut` loan of a side counts for all of it |
| 3 | One type for tuples with the same parts gives `p.1` two meanings, and `Merged<A, ()>` as `A` does the same | Both are gone (N6). Only entries go by parts |
| 4 | An instance that the type's `Drop` passes by could be `Discard` by its fields, and its cleanup was skipped | Such an instance is linear |
| 5 | A `using` block took its permission before its locals were dropped, so one that borrows could not be dropped in it | It takes it after them (`values.drop.order`) |
| 6, 7 | The derive failed where one field needs a part of what another needs. The list of permissions could grow exponentially | A call takes the first side that has all of what it needs. The derive lists each type once |
| 8 | It was not said what generic code sees for an unmarked type parameter | Its `Needs` and `NeedsMut` have no parts |
| 9 | Accepted rules were missing from the revision table | Added |
| 10 to 17 | Two examples failed for another reason. Trait values had no case. A parameter could not borrow a `Merged`. Some points were left to the reader | Fixed, with an example for each where one is possible |

The text settles these points without having asked the owner. They are part of what acceptance decides:

- tuples, arrays, closures and trait values get a supplied `drop`;
- the derive works for types that contain themselves, and is done by the compiler. [Derives go through macros only](../design/decisions/derives-through-macros-only.md) is about implementations that a template can write. A macro does not know what a field's type needs;
- a `using` block takes its permission after its locals are dropped, which changes `ops.using.deed`;
- tuples are compared as written (N6).

### 2026-12-26, fourth adversarial review

A second agent read the text with the answers above and reported ten findings and some smaller ones. It confirmed that the earlier ones are closed. It found no way to a false fact through `Merged`.

| # | Finding | Answer |
|---|---|---|
| 1 | A function that takes a permission and gives it back was refused: its parameters were dropped before what it gives was found. `std::mem::drop` was one of them | What a function gives is found first and kept. The drops may still borrow it (`values.drop.before-gives`) |
| 2 | "No value is let go without its `drop`" contradicts `deinit`, which takes a vector apart for every `T: ?Discard` | Whether a type has a `drop` of its own is asked at the types as they are where the code is checked |
| 3 | `T::NeedsMut` may be a `Merged`, of which there is no value. Generic code could move one, or give it for a type parameter | `Merged` is an unsized type. The two types of a trait may be unsized, so generic code only lends them |
| 4 | A type whose fields borrow one permission with `&` and with `&mut` got a derive that no caller could satisfy | The derive lists it with `&mut` only. A supplied `drop` is checked as one call |
| 5 | An instance that a derived `drop` passes by was linear as if declared so, and could not be taken apart | It is linear because of a field, and moving that out ends it |
| 6 | The end of a period took its permission without a word on the locals | It comes after them, as an `exit` does |
| 7 | A trait value that hides a lifetime could be dropped where the lifetime is not known | It is linear |
| 8 | `gen.any.layout` says that a type depends only on what it holds inline. Its drop does not | Revision row added |
| 9 | An enum with a `drop` of its own had no way to use up a linear payload | Its `drop` may match on `self` |
| 10 | `Held` and `Remains` still asked whether a type is linear | Revision row added |

One more point is settled without having asked the owner: `Needs` and `NeedsMut` may be unsized (3).

### 2026-12-26, review of the pull request by a second reader

| # | Finding | Answer |
|---|---|---|
| 1 | A `drop` in the block of a group of fibers may wait for a fiber that ends only when the group cancels it, and the group cancels only after the drops | The order stays. Such a value is declared before the block, and is then dropped after the group has ended, on an error too. RFC 0150 says so and has an example |
| 2 | In a cancelled fiber the wait in a file's `drop` could end before the file is closed, with no handle left to try again | Closing doesn't report a request to stop (`std.io.close` in RFC 0151) |
| 3 | `for_each` can't be used if the iterator and the closure need the same permission, and a closure that reads it doesn't fit with a part that changes it | Both stay, now with the way to write it: a loop, and a closure that lists the permission with `&mut`. Four examples |
| 4 | The `drop` of a file can't report an error that the system has only at the closing | `close(self)` beside it gives that error, and closes the file too (`std.io.close` in RFC 0151) |

### 2026-12-26, an allocator's own needs

The text of 2026-12-26 had left `Allocator` out of the traits with the two types, against the decision of 2026-12-10, because `Malloc` and an arena need nothing beside themselves. The owner asked what becomes of an allocator that does need something. The decision of 2026-12-10 stands: `mem.alloc.needs`, with six examples. `Vec` and `Box` pass these needs on.

[RFC 0152](../design/rfcs/0152-arenas-over-any-allocator.md) had argued against an inner allocator in the trait, because generic code would list one permission more for each arena inside an arena. With the two types it lists two entries at any depth. An arena still owns the allocator of its pages.

Without having asked the owner, the derive now writes a side of a `Merged` as its parts, so that a struct with a vector over `Malloc` needs `Malloc` and not `(Malloc, ())`.

### 2026-12-26, accepted

The owner accepted RFC 0049 (08:30 UTC, [decision](../design/decisions/rfc-0049-accepted.md)). The issue stays open until it is built. N4 is
still to be decided.
