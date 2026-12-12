# RFC 0065: Logical twins of native types

- **Status:** proposed
- **Issue:** issues/logical-twins.md
- **Supersedes:** none

## Summary

Some native types need a logical type for their contents. An array or a
slice holds a list of elements. This RFC calls that logical type the
native type's *twin*, and records five rules about twins:

1. **Where a twin lives (`core.check.bound`).** Core's prelude declares the
   twin, as it declares `Nat`. `std` declares the same twin in readable
   source and binds it to the prelude's by a language item. Core checks
   that `std`'s declaration is exactly the prelude's, then uses the
   prelude's. Nothing of `std` is trusted. The same check binds the other
   `std` declarations that stand for prelude declarations: `Asset`, the
   trait `Charter`, and the deed rules.
2. **Reserved types (`core.check.reserved`).** A program may name a
   reserved prelude type, but not its constructors or its recursor.
   `Asset` is the first reserved type: only a deed supplies one.
3. **The twin of arrays and slices** (this revises `types.logical.snapshot`
   and `types.logical.model.structural`). An array or slice snapshots to a
   `List` of its elements' snapshots and models to a `List` of their
   models. Until now these rules said `Seq`. An array's snapshot also
   carries the proof that its list has the array's length, and a slice's the
   proof that its length fits `usize`.
4. **Who knows an array's length (`logic.hole.length`, which amends
   `logic.hole`).** Proof search knows that `[T; N]` has `N` elements: it
   rewrites the goal with that fact. Elaboration and Core don't know it.
   Search builds the proof each time and the kernel checks it.
5. **Logical indexing (`logic.index.list`).** In logic, `b[i]` is `std`'s
   `get(b, i)`, found by its language item, and it owes `i < len(b)`.

The owner took these decisions on 2026-12-11 and 2026-12-12; the issue's
log records them. `core.check.reserved` (T5) still awaits the owner's
confirmation.

**Built before this record.** All five rules were built on the std branch
(`claude/project-thread-nr89n9`) before this RFC was written, the Lean
model first each time:

| Rules | Commits |
|---|---|
| The twin and the array length | 17ee37d2b, 9859b5aa6 |
| `core.check.bound` | f1e3f56d1 |
| `core.check.reserved` | 8a0b96c3c, and agent 2's 3f1befeb7 |

Commit f1e3f56d1 also put the text of `core.check.bound` into chapter 13.
That broke the rule that design and build land separately. This RFC asks
the owner to ratify the rules after the fact. Their text now sits in the
proposed chapter `spec/65-proposed-logical-twins.md`. The two revised
chapter 2 rules are patched in place. What has been run is listed under
Verification.

## Motivation

`std`'s byte conversions state each byte of the result by its index:

```proverb
pub fn to_le_bytes(self) -> (b: [u8; 4])
    gives(@(forall |i: Nat| i < 4 ==> b[i] === (self / pow2(8 * i)) % 256))
```

In logic, `b[i]` is `get(b, i)` on `std`'s list, and `get` needs
`i < len(b)`. The contract only says `i < 4`, so something must know that
`len(b) === 4`. That takes three things:

- a logical type for the array's contents (the twin);
- a link from the array's type to that list's length;
- something that uses the link wherever a proof is wanted.

The 72 byte conversion functions of `std` stopped at this point.

The compiler must know the twin, because it computes snapshots and models;
users don't write them (`types.logical.snapshot.closed`). Users must be
able to read the twin, because they match on it and call `len` and `get`
on it like any other `std` type. Declaring the twin twice, in the prelude
and in `std`, meets both needs. The check keeps the two copies from
drifting apart.

## Design

### The twin of arrays and slices

```proverb
// std/logical: the readable declaration
#[attr(Lang { item: "list" })]
#[derive(Logical)]
pub enum List<T> {
    Nil,
    Cons(T, List<T>),
}

#[attr(Lang { item: "list.len" })]
pub logic fn len<T>(l: List<T>) -> Nat { .. }
#[attr(Lang { item: "list.get" })]
pub logic fn get<T>(l: List<T>, i: Nat) -> T needs(@(i < len(l))) { .. }
```

- **In the prelude.** Core's prelude declares the inductive `List`
  (`Sort 1 -> Sort 1`, constructors `List.Nil` and `List.Cons`) and its own
  length `List.length`, defined by the recursor.
- **Snapshots.** The snapshot of `[T; N]` is a list of `Snap<T>`, together
  with the proof that the list's `List.length` is `N`. The snapshot of
  `[T]` is a list of `Snap<T>` with the proof that its length is below
  `2^W`, so that `len(&p)` fits `usize` (the owner chose this bound on
  2026-12-12; built by agent 4).
- **Models.** The model of an array or slice is the list of its elements'
  models, mapped by the recursor.
- **In `std`.** `len`, `get` and `map` are ordinary logic fns over `List`,
  checked like any others.
- **Who names them.** Core names none of them. The type checker finds `get`
  by its language item `list.get` to type `b[i]` (`logic.index.list`). The
  item `list.len` is declared, but no rule uses it yet. Search recognizes a
  `len` by its definition, not by its item (`logic.hole.length`).
- **Level.** Element snapshots and models are data, in `Sort 1`. An array's
  element type is a runtime type, so no array holds proofs.

### Bound declarations (`core.check.bound`)

**Which declarations are bound.** A `std` declaration with the language
item `list`, `asset`, `charter` or `deed.*` is bound to the prelude
declaration of the matching name.

**The check.** Elaboration lowers the declaration as written and records
which prelude name it is bound to. Core requires the declaration to *be*
that prelude declaration, which means the terms are the same as written:

- binders are compared by position, so bound variables' names don't
  matter;
- universe levels must be the same;
- constructor names and their order must be the same.

A trusted rule is compared with its logical arguments, `needs` and `gives`
renamed in order. A trait is compared by its interface. A mismatch rejects
the program at that declaration.

**After the check.** Every use names the prelude's declaration. A `std`
that says something different about `List` is rejected, so it cannot change
what `List` means.

**Who is bound.** Only `std` declares language items (RFC 0018), so the
rule binds the compiler's own library to its own prelude. A user package
cannot be bound.

### Reserved prelude types (`core.check.reserved`)

**The rule.** A program may name a reserved type. No term or definition of
the program names the type's constructors or its recursor. The kernel
admits them for the prelude and refuses them in a program. So no term
outside the prelude builds a value of the type or takes one apart.

**`Asset`.** `Asset` is reserved, because only a deed supplies one. Until
now elaboration enforced this, by keeping `Asset`'s field private and
refusing to open it. Agent 2's 3f1befeb7 removed that check in favour of
this rule.

**`List`.** `List` is not reserved. Any logic code may build lists and
match on them.

### Array lengths in search (`logic.hole.length`)

`logic.hole` tries exactly three things. This RFC adds a step before them:
the searcher replaces each length of an array's contents in the goal with
the array type's length, then searches for that goal. If that search
fails, it searches for the goal as written.

**What counts as a length.** A length of an array's contents is `len(b)`
where:

- `b` is an expression of type `[T; N]` whose model is the array's list,
  such as a parameter or a field;
- `len` is a logic fn whose application to that list evaluates to the
  prelude's `List.length` of it. `std::logical::len` is one.

**The proof.** The searcher proves the two lengths equal from two pieces:
the proof that the snapshot carries, and the fact that mapping a list keeps
its length, by the list's recursor. The kernel checks the whole proof. No
lemma is assumed.

**Only the goal is rewritten.** A fact in scope that mentions `len(b)` is
read as written. So `h: @(i < len(b))` does not by itself prove `i < 4`.
Issue T6 asks whether to add the equation as a fact for `linear`.

```proverb
fn zeros(b: [u8; 4])
    needs(@(forall |i: Nat| i < 4 ==> b[i] === 0))   // accepted
{}

fn zeros_past(b: [u8; 4])
    needs(@(forall |i: Nat| i < 5 ==> b[i] === 0))   // rejected: P0312 at b[i]
{}
```

Two cases are not covered:

- **Nested arrays.** In `[[T; M]; N]`, `b[i]` has length `M`, but `b[i]`
  is not an array's list as the rule requires.
- **Const-generic lengths.** These have no examples yet.

Both are build follow-ups, not new rules.

### Logical indexing (`logic.index.list`)

In logic, `e[i]` is `get(e, i)` when `e`'s model is a `List`, that is,
when `e` is an array or a slice. `get` is the logic fn with language item
`list.get`. The index owes `get`'s `needs`: `i < len(e)`.

## Rules

| Rule | Examples |
|---|---|
| `core.check.bound` | `litmus/logic-hole-length/index-within-length.accept.prvb` |
| `core.check.reserved` | `litmus/core-reserved/compare-assets.accept.prvb` |
| `types.logical.snapshot` | `litmus/logic-hole-length/index-within-length.accept.prvb`, `litmus/logic-hole-length/index-past-length.reject.prvb` |
| `types.logical.model.structural` | `litmus/logic-hole-length/index-within-length.accept.prvb`, `litmus/logic-hole-length/index-past-length.reject.prvb` |
| `logic.hole` | `litmus/logic-hole-length/index-within-length.accept.prvb`, `litmus/logic-hole-length/index-past-length.reject.prvb` |
| `logic.hole.length` | `litmus/logic-hole-length/index-within-length.accept.prvb`, `litmus/logic-hole-length/index-past-length.reject.prvb` |
| `logic.index.list` | `litmus/logic-hole-length/index-within-length.accept.prvb`, `litmus/logic-hole-length/index-past-length.reject.prvb` |

**What the examples show.**

- The pair exercises `logic.index.list` (`b[i]` is `get`),
  `logic.hole.length` (the length is 4, not 5), and the `List` models of
  chapter 2. Under the old `Seq` model, neither `get` nor the length would
  apply.
- The accept also depends on `core.check.bound`: `get` types only if
  `std`'s `List` is the prelude's.
- Both pass on the chapter 13 path (`--chapter13`) of the std branch. The
  old path rejects the reject example for another reason (P0300, listed in
  `diagnostics/known-leaks.txt`). That leak goes away with the old path.

**Why `core.check.bound` and `core.check.reserved` have no reject in
`litmus/`.** No source program can reach their rejections:

- Only `std` binds a language item, and `std` is fixed.
- `Asset`'s field is private, so a source program that builds an asset is
  rejected first, for visibility (P0204).

Their rejections are Core-level cases in `litmus-chapter13/`, generated
from the Lean model. Both checkers agree on them:

- `array-contents-the-library-s-list-with-its-constructors-the-other-way-round.reject`
- `array-contents-the-library-s-list-with-two-parameters.reject`
- `array-contents-a-library-declaration-bound-to-no-prelude-inductive.reject`
- `array-contents-a-definition-that-builds-an-asset.reject`
- `array-contents-a-definition-that-names-the-asset-recursor.reject`

The matching accepts are
`array-contents-the-library-s-list-declared-as-the-prelude-s.accept` and
`array-contents-a-definition-that-names-the-asset-type.accept`. The deed
rules and `Charter` have their own `bound-declarations-*` cases.

The two asset rejects report the rule `core.syntax.decls`, because Lean's
`admitsAt` throws that rule. A build follow-up makes both checkers report
`core.check.reserved` instead.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Chapter 2 now says `List` where it said `Seq` for arrays and slices. The type checker already builds `List` for both. `Seq` stays a `std` type for collections: `Vec`'s model is `Seq`, and so is `std::mem::Range`'s `values` (chapter 9). Lending a slice of a range (`mem.lend.slice`) now crosses between the two, and nothing yet connects them (issue T7). Gap: `len(b)` in a contract, on an array or slice parameter, does not type yet ("type inference could not settle"); `b[i]` does. |
| Contracts, logic and proofs | `logic.hole` gains one step before its three: `logic.hole.length`. That step opens no definition of the program. |
| Ownership and permissions | Reserving `Asset` is how Core states "only a deed makes an asset", which elaboration enforced until now. Chapter 9's `Range.values` is covered under Types (T7). |
| Erasure and runtime behavior | None. Twins are logical. |
| Modules, compilation and caching | `std` is checked once, when the compiler is built (the sysroot), so the bound check runs then and not in user builds. `mod.std.builtin` is unchanged: `List`, `Asset` and `Charter` are declared in `std`'s source, not by the specification. `Seq` stays builtin. |
| C interoperability | None. |
| Diagnostics | A mismatched bound declaration is a bug in `std`. `proverb std build` fails on it, so users never see it. |
| Trust model and Lean model | Nothing new is trusted. The prelude's `List` and `List.length` are an ordinary inductive and definition, admitted by the kernel (`lean/Proverb/CoreSpec/Lists.lean`). An array's length proof is part of its snapshot type (`Kernel.lean`, `arrayTy`). Today the only array values are parameters, so no rule produces that proof yet. When Core gains array values (`[o, ..]`, `[o; n]`), their rule must build the proof, and the kernel checks it. The bound check is `Program.boundOk`; reserved names are `ProofKernel.Request.reserved`. Both checkers agree on the 680 programs of `litmus-chapter13/`. |

## Alternatives

- **The twin only in `std`, found by language item.** This was the first
  build: Core looked up `std`'s `List` and `len` and checked equations
  about them. The owner removed every Core lookup of a `std` declaration
  (2026-12-12). Core names only its prelude, and its programs no longer
  depend on the shape of `std`'s source.
- **The twin only in the prelude, re-exported by `std`.** This is simplest
  for Core, but users could not read the declaration in `std`. The owner
  valued that readability.
- **Elaboration proves the length.** Elaboration rewrote `len(model b)` in
  its own hole step. The owner placed this knowledge in search instead and
  made that a standing rule.
- **A `std` lemma (`map_len`) that search may use.** That needs a way to
  offer library lemmas to search, which the owner deferred. The rewrite
  needs no lemma.
- **The snapshot as a function `Fin N -> Snap<T>`.** This avoids the length
  proof. But equality of snapshots would then need function
  extensionality, and `std`'s list functions would not apply.

## Prior art

- **Lean 4.** `List` and `Nat` are ordinary inductives that the compiler
  knows by name, and `Array` is a structure over a `List`.
- **Rust.** Language items bind library declarations such as `Option` and
  `Sized` to compiler knowledge. Nothing checks the library's declaration
  against a second copy.

Proverb keeps two copies and checks that they are equal. The compiler's
knowledge therefore rests on the prelude, which the Lean model states.

## Unresolved questions

These are recorded in
[issues/logical-twins.md](../../issues/logical-twins.md):

- **T4.** Should `Nat`, `Int` and `bool` get readable `std` declarations,
  bound the same way? Open, and it blocks nothing here.
- **T5.** Reserved types were built with the recommendation. This needs the
  owner's confirmation.
- **T6.** Should the length also be a fact for `linear`, so that
  `h: @(i < len(b))` proves `i < 4`? Recommended yes, as a later search
  step. It blocks nothing.
- **T7.** Should contiguous cells (`Range.values` and the lending rules of
  chapter 9) use `List` instead of `Seq`? Recommended yes, inside RFC 0061
  (the memory vocabulary), which is open. It blocks lending a slice of a
  range, which is not built.

**Verification.** All of the following ran on the std branch at 76c8819be:

- The Lean kernel tests (`test-core-spec-kernel`) passed, 361/361.
- The Rust checker agrees with Lean on all 680 programs of
  `litmus-chapter13/`.
- `std_coverage` covers the 72 byte conversion rows.
- `proverb check --chapter13 --loose` ran on the three `litmus/` examples.
  Both accepts were checked, and the reject failed with P0312 at `b[i]`.
