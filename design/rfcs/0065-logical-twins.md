# RFC 0065: Logical twins of native types

- **Status:** draft
- **Issue:** issues/logical-twins.md
- **Supersedes:** none

## Summary

Some native types need a logical type to describe their contents: an
array or a slice holds a list of elements. This RFC calls that logical
type the native type's *twin*. It says three things about twins:

1. **Where a twin lives.** Core's prelude declares the twin, as it declares
   `Nat`. `std` also declares it, in readable source, bound to the prelude's
   by a language item. Core checks that the source declaration is exactly
   the prelude's and then uses the prelude's. Nothing of `std` is trusted.
   The same check binds the other `std` declarations that stand for prelude
   declarations: `Asset`, the trait `Charter` and the deed rules.
2. **Which twin arrays and slices have.** An array or a slice snapshots to
   a `List` of its elements' snapshots, and models to a `List` of their
   models. Until now the specification said `Seq`. An array's snapshot also
   carries the proof that its list has the array's length.
3. **Who knows that an array of type `[T; N]` has `N` elements.** Proof
   search does, as a fact built into it. The knowledge is not in
   elaboration and not in Core. Search builds a proof of the fact each time
   it uses it, and the kernel checks that proof.

It also makes some prelude types *reserved*. A program may name a reserved
type, but not its constructors or its recursor. `Asset` is the first.

The owner took these decisions on 2026-12-11 and 2026-12-12 (see the
issue's log). This RFC records them as rules. They were built on the std
branch (`claude/project-thread-nr89n9`, commits 17ee37d2b, f1e3f56d1,
8a0b96c3c and 9859b5aa6), with the Lean model first. Those commits, and
not this document, are what has been run.

## Motivation

`std`'s byte conversions state each byte of the result by index:

```proverb
pub fn to_le_bytes(self) -> (b: [u8; 4])
    gives(@(forall |i: Nat| i < 4 ==> b[i] === (self / pow2(8 * i)) % 256))
```

In logic, `b[i]` is `get(b, i)`. `get` is `std`'s logic fn on lists, and
it needs `i < len(b)`. The caller knows `i < 4`, so something must know
that `len(b) === 4`. That needs three things:

- a logical type for the array's contents (the twin);
- a link between the array's type and the length of that list;
- someone who uses that link where a proof is wanted.

The 72 byte conversion functions of `std` stopped here.

The twin has to be known to the compiler: snapshots and models are
computed by the compiler, not written by users
(`types.logical.snapshot.closed`). It also has to be readable by users,
who want to see the type, match on it and call `len` and `get` on it like
any `std` type. Declaring it twice, in the prelude and in `std`, meets both
needs. The check keeps the two copies from drifting apart.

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

pub logic fn len<T>(l: List<T>) -> Nat { .. }               // ordinary logic fn
pub logic fn get<T>(l: List<T>, i: Nat) -> T needs(@(i < len(l))) { .. }
```

- **Core's prelude** declares the inductive `List` (constructors
  `List.Nil`, `List.Cons`) and its own length, `List.length`, defined by
  the recursor.
- **Snapshots.** The snapshot of `[T; N]` is a list of `Snap<T>` together
  with the proof that `List.length` of the list is `N`. The snapshot of
  `[T]` is a list of `Snap<T>`.
- **Models.** The model of either is the list of the elements' models,
  mapped by the recursor.
- **`std`.** `std` reads the list as `List<T>`. Its `len`, `get` and
  `map` are ordinary logic fns over it, checked like any other. Neither
  Core nor elaboration names them.

### Bound declarations (`core.check.bound`)

- **What is bound.** A declaration of `std` with one of the language items
  `list`, `asset`, `charter` or `deed.*` is bound to a prelude declaration
  of Core.
- **The check.** Elaboration lowers the declaration as written and records
  the prelude name it is bound to. Core requires the two to be the same,
  or rejects the program at the declaration:
  - for a logical type: the same parameters, type and constructors, with
    the same names;
  - for a trusted rule: the same signature, up to renaming its logical
    arguments in order;
  - for a trait: the same interface.
- **Use.** Every use names the prelude's declaration.
- **Nothing trusted.** A `std` that says something else about `List` is
  rejected. It cannot change what `List` means.

Language items belong to `std` alone (RFC 0018), so a user package cannot
bind a declaration. The rule binds the compiler's own library to its own
prelude.

### Reserved prelude types

- **The rule.** A reserved prelude inductive can be named, but its
  constructors and recursor are refused in every term and definition of a
  program. Only the prelude's own declarations, such as the deed rules,
  produce or consume its values.
- **`Asset`.** `Asset` is reserved: a deed is the only way to have one.
- **`List`.** `List` is not reserved, because any logic code may build and
  match lists.

### The array length fact (`logic.hole.fact.length`)

- **The fact.** For a place `b` of type `[T; N]`, the length of `b`'s
  model, `len(b)` in logic, is `N`. This is a fact proof search knows, as
  it knows an integer's range.
- **How search uses it.**
  - Search replaces `len(b)` by `N` in the goal and searches for the goal
    at `N`.
  - It builds the proof that the two lengths are equal from two parts: the
    proof the snapshot carries, and the fact that mapping a list keeps its
    length (by the recursor).
  - The kernel checks the whole proof. Search assumes no lemma.
- **Which `len`.** `len` here is any logic fn whose definition the kernel
  finds equal to the prelude's `List.length`; `std`'s `len` is one. This
  is how search links `std`'s ordinary `len` to Core's length without Core
  naming `std`.

```proverb
fn zeros(b: [u8; 4])
    needs(@(forall |i: Nat| i < 4 ==> b[i] === 0))   // i < 4 = i < len(b)
{}

fn zeros_past(b: [u8; 4])
    needs(@(forall |i: Nat| i < 5 ==> b[i] === 0))   // rejected: i < 5 is not i < len(b)
{}
```

## Rules

| Rule | Examples |
|---|---|
| `core.check.bound` | `litmus/logic-hole-fact-length/index-within-length.accept.prvb` |
| `types.logical.snapshot` | `litmus/logic-hole-fact-length/index-within-length.accept.prvb`, `litmus/logic-hole-fact-length/index-past-length.reject.prvb` |
| `types.logical.model.structural` | `litmus/logic-hole-fact-length/index-within-length.accept.prvb`, `litmus/logic-hole-fact-length/index-past-length.reject.prvb` |
| `logic.hole.fact.length` | `litmus/logic-hole-fact-length/index-within-length.accept.prvb`, `litmus/logic-hole-fact-length/index-past-length.reject.prvb` |

**Why `core.check.bound` has no reject example in `litmus/`.** A source
program cannot reach its rejections: only `std` may bind a language item,
and `std` is fixed. Its rejections are Core-level cases, generated from the
Lean model into `litmus-chapter13/`, and both checkers agree on them:

- `array-contents-the-library-s-list-with-its-constructors-the-other-way-round.reject`
- `array-contents-the-library-s-list-with-two-parameters.reject`
- `array-contents-a-library-declaration-bound-to-no-prelude-inductive.reject`
- `array-contents-a-definition-that-builds-an-asset.reject`
- `array-contents-a-definition-that-names-the-asset-recursor.reject`

The matching accepts are `the-library-s-list-declared-as-the-prelude-s` and
`a-definition-that-names-the-asset-type`. The deed rules and `Charter`
have their own cases in `bound-declarations-*`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `types.logical.snapshot` and `types.logical.model.structural` say `List` where they said `Seq` for arrays and slices. `Seq` stays a plain `std` type, for collections such as `Vec`. The type checker still types an array in logic as `Seq`; until it follows, `len(b)` on an array is not typed (a build gap, owner agent 2). |
| Contracts, logic and proofs | Search gains one built-in fact (`logic.hole.fact.length`). It proves the fact and opens no definition of the program. |
| Ownership and permissions | None. `Asset` being reserved is the Core form of "only a deed makes an asset", which elaboration enforced until now. |
| Erasure and runtime behavior | None: twins are logical. |
| Modules, compilation and caching | `std` is checked once, when the compiler is built (the sysroot). The bound check runs then, not in user builds. |
| C interoperability | None. |
| Diagnostics | A mismatched bound declaration is a bug in `std`: `proverb std build` fails at it, so users never see it. |
| Trust model and Lean model | No new trust. The Lean model has the prelude list (`Proverb/CoreSpec/Lists.lean`), the bound check (`Program.boundOk`) and reserved inductives (`ProofKernel.Request.reserved`). Both checkers agree on the 680 programs of `litmus-chapter13/`. |

## Alternatives

- **The twin only in `std`, found by language item** (the first build).
  Core looked up `std`'s `List` and `len` by language item and checked
  equations about them. The owner removed every Core lookup of a `std`
  declaration (2026-12-12): Core names only its prelude. It also made
  every Core program depend on `std`'s source shape.
- **The twin only in the prelude, re-exported by `std`.** Simplest for
  Core, but users could not read the declaration or see its constructors
  in `std`'s source. The owner valued that readability (06:48Z).
- **Elaboration proves the length.** Elaboration rewrote `len(model b)` to
  `N` in its own hole step. The owner placed this knowledge in search
  (06:30Z) and made that a standing rule: new knowledge goes into search,
  not elaboration or Core.
- **A library lemma (`map_len`) that search may use.** That needs a way to
  offer library lemmas to search, which the owner deferred. The built-in
  fact needs no lemma: search builds the proof each time.
- **The snapshot as a function `Fin N -> Snap<T>`.** This avoids the
  length proof, but equality of snapshots would need function
  extensionality, and `std`'s list functions would not apply.

## Prior art

- **Lean 4.** `List`, `Nat` and `Array` are ordinary inductives of the
  core library that the compiler knows by name. `Array` is a structure
  over a `List`.
- **Rust.** Language items bind library declarations, such as `Option` or
  `Sized`, to compiler knowledge, but nothing checks the library's
  declaration against a second copy.
- **Proverb.** Proverb keeps two copies and checks that they are equal, so
  the compiler's knowledge rests on the prelude, which the Lean model
  states.

## Unresolved questions

Recorded in [issues/logical-twins.md](../../issues/logical-twins.md):

- **T4, twins for `Nat`, `Int` and `bool`.** These get the same treatment:
  a readable `std` declaration bound to the prelude's. This is open and
  blocks nothing here. It needs `std` declarations of the three types and
  their entries in the binding table.
- **T5, the type checker.** The type checker should read an array in logic
  as `List`, so that `len(b)` and `get(b, i)` are typed. This is build
  work, not a decision.

**Verification.** The Lean kernel tests (`test-core-spec-kernel`, 361/361)
and the Rust checker agree on all of `litmus-chapter13/`. `std_coverage`
covers the 72 byte conversion rows. The two `litmus/` examples ran with
`proverb check --chapter13 --loose` on the std branch at 76c8819be: the
accept was checked, and the reject failed with P0312 at `b[i]`.
