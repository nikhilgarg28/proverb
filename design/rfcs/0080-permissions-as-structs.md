# RFC 0080: Permissions as ordinary structs

- **Status:** accepted
- **Issue:** issues/perms-as-structs.md
- **Supersedes:** none

## Summary

It withdraws RFC 0071 (entry kind after substitution) and revises RFC 0003
(`perm.fungible.builtin`, `fn.contract.fungible`), RFC 0017 (the `perm`
declaration form) and RFC 0023 (reading E6), as listed under Interactions.

Permissions stop being a language category. A permission is an ordinary
struct with no runtime representation: its identity is logical generic
parameters, its changeable state is logical fields, it is linear when
declared `!Discard`, and only its own module can build it. Core has places,
moves, calls and terms, and nothing called a permission. Charters, assets,
deeds, lifetimes, memory permissions and roots are `std` modules.

The owner accepted this on 2026-12-16 after a walkthrough in the project
thread and an outside review (Codex). Accepting it authorizes the build in
D14's order. Nothing has been built or run. The new rules are in a proposed
chapter with litmus examples; the current chapters stay in force until
each layer lands, and TRUST.md changes with the build.

## Motivation

Today the permission category needs its own rules in every layer: a
permission context in Core beside the places, `take`/`put`, steps,
permission arguments and join parameters, held entries classified after
substitution (RFC 0071), deed rules bound by language item, root types, an
`abort` operand, index equalities and `Deed::cast`, record flattening in
elaboration, type-changing `&mut` borrows, and kind checks in the typer,
elaboration and erasure. Several audit findings (CORE-2, CORE-5, CORE-9,
CORE-14) come from the seams between the two ownership systems.

```
// today
perm Alive(k: Lifetime);
perm Budget(pool: PoolId) { left: Nat, deed: Deed<Credits>(pool.asset, share(left)) }
fn get(self) -> (x: T) needs(&Alive(k)) gives(@(x === self))
```

## Design

```
#[derive(Phantom, !Discard)]
pub struct Alive<k: Lifetime> { _seal: () }           // private field: only std::lifetime builds one

#[derive(Phantom)]
pub struct Deed<C: Charter, asset: Asset<C>, stake: C> { _seal: () }

#[derive(Phantom, !Discard)]
pub struct PointsTo<T, p: Ptr<T>, frac: Frac> { value: Snap<T>, deed: Deed<Heap, cell_asset(p), cell(p, frac, value)> }

#[derive(Phantom)]
pub struct Budget<pool: PoolId> { left: Nat, deed: Deed<Credits, pool.asset, share(left)> }

fn get(self) -> (x: T) needs(&Alive<k>) gives(@(x === self))                 // unchanged
fn spend(pool: &Pool, k: u32, b: &mut Budget<pool.id>) needs(@(b.left >= k))  // Budget is not Fungible
```

The design, the inventory of every rule it removes or replaces, and the
reasons are in [perms-as-structs](../../issues/perms-as-structs.md). Its
parts:

- **G1 Sealing.** A struct with any private field is built, destructed and
  has fields moved out only in its own module. Core checks it.
- **G2 Transport.** A value of `S<.., a, ..>` is usable as `S<.., b, ..>`
  given kernel proofs that the differing logical arguments are equal
  (`o by (h..)`). It erases to nothing. Equal byte addresses never transport
  across cell identities.
- **G3 Erasure of `Phantom` values.** `Phantom` is a marker trait, opt-in by
  derive and checked structurally (every field logical or `Phantom`).
  Logical types and proofs are `Phantom`. Values of `Phantom` types are
  removed by erasure; a `Phantom` type may still have an effectful `Drop`.
- **G4 Erased functions.** Only functions marked `#[attr(Erase)]` are erased,
  and the mark is verified: `Phantom` or logical parameters and result,
  termination (no loops, no cycle among erased calls), calls only to erased
  functions or trusted ones listed as erasable, trait members only where
  the trait marks them erased, no destructor run, no abort, scope entry or
  static, and every ownership rule of a body.
- **G5 `Remains<T>`** (formerly `Held<T>`): the linear parts of `T`, computed
  structurally. If `T` is declared `!Discard` it is a linear token for `T`;
  otherwise the `Remains` of each field that contains something linear; `()`
  if nothing is linear. `Discard` means losing it is fine.
- **Contracts.** `needs`/`gives` entries are proofs and values of `Fungible`
  types: any two values of the type existing together are equal, so it
  cannot matter which one a call finds. `Fungible` does not imply `Phantom`:
  a runtime handle fixed by its type's logical arguments, such as
  `struct ArenaRef<a: ArenaId> { p: Ptr, ok: @(p == a.base) }`, is
  `Fungible` and may be passed implicitly. Entries are appended to the
  parameter and result lists as ordinary parameters and results, and
  erasure then removes those whose types erase (`Phantom` or logical),
  exactly as for any other parameter. Lookup by type is unchanged and
  searches locals and entries in scope, never fields.
- **`std`.** The six deed rules (Create, Split, Join, Validate,
  Validate-two, Update) are trusted erased functions; `Deed::cast` goes. The
  roots are `Phantom` structs built once by `std`'s entry; `abort` is a
  trusted `std` function needing `&Abort`. The defining modules of `Deed`,
  `Alive`, the memory permissions and the roots are part of the trusted base
  (see [deed-forging-in-defining-module](../../issues/deed-forging-in-defining-module.md)).
- **Core** keeps one rule for `using`: the value `enter` returns is passed
  by value only to the matching `exit`, before the hold ends.

## Decisions

All made by the owner on 2026-12-16. Rows marked "as recommended" were
accepted with the RFC as a whole.

| # | Decision |
|---|---|
| D1 | Identity in logical generic parameters, state in fields (as recommended) |
| D2 | A permission is a zero-sized runtime value in a place (as recommended) |
| D3 | Entries are `Fungible`: any two coexisting values are equal; logical types may be `Fungible`; runtime `()` has model `Unit`. Revised 2026-12-16 16:21Z: `Fungible` no longer requires erasure; entries are ordinary parameters and results, erased by type |
| D4 | Sealing by private fields, checked in Core; `_seal: ()` where nothing else is private |
| D5 | General transport by proved equality; `Deed::cast` stays in M1 until the build |
| D6 | Six trusted deed functions (as recommended) |
| D7 | Roots and `abort` in `std` (as recommended) |
| D8 | Core keeps the pin rule for `using`, stated over a local (as recommended) |
| D9 | No type change through `&mut` |
| D10 | Permissions are manipulated by erased functions; logic functions never take them (as recommended) |
| D11 | Logical types cannot hold permissions |
| D12 | The `perm` keyword goes (as recommended) |
| D13 | Stored references to `Phantom` values cost a pointer, as in Rust |
| D14 | RFC, then a five-case Lean prototype, then Lean, then Rust, after M1 lands (as recommended) |
| D15 | `needs(&Alive<k>)` stays; no `@alive(k)` proposition, which would be unsound (as recommended) |
| D16 | Memory permissions are indexed by the logical pointer (as recommended) |
| D17 | Erased functions keep the attribute `#[attr(Erase)]`, opt-in and verified |
| D18 | The marker trait is `Phantom`; since the D3 revision it is independent of `Fungible` |
| D19 | The defining modules are trusted for now; forging filed for later |

## Rules

The new rules are in the proposed chapter
[spec/80-proposed-permissions-as-structs.md](../../spec/80-proposed-permissions-as-structs.md),
with planned diagnostics P0264-P0267. `erase.phantom` has only an accepting
example: erasure changes no result a program can compute, so no program is
rejected by it alone.

| Rule | Examples |
|---|---|
| `perm.struct` | `litmus/perm-struct/sealed-built-in-own-file.accept.prvb`, `litmus/perm-struct/sealed-built-elsewhere.reject.prvb` |
| `logic.transport` | `litmus/perm-struct/transport-by-equality.accept.prvb`, `litmus/perm-struct/transport-not-equality.reject.prvb` |
| `types.class.phantom` | `litmus/perm-struct/phantom-fields-phantom.accept.prvb`, `litmus/perm-struct/phantom-runtime-field.reject.prvb` |
| `erase.phantom` | `litmus/perm-struct/phantom-values-run.accept.prvb` |
| `fn.contract.entries` | `litmus/perm-struct/entry-fungible.accept.prvb`, `litmus/perm-struct/entry-runtime-fungible.accept.prvb`, `litmus/perm-struct/entry-runtime-type.reject.prvb` |
| `fn.erase` | `litmus/perm-struct/erase-ghost-split.accept.prvb`, `litmus/perm-struct/erase-runtime-parameter.reject.prvb` |
| `types.remains` | `litmus/perm-struct/remains-discardable.accept.prvb`, `litmus/perm-struct/remains-linear-dropped.reject.prvb` |

## Interactions

When the build lands, these current rules are removed or rewritten, each in
the build PR that replaces it, and their examples migrated:

| Current rule | Becomes |
|---|---|
| `perm.value` | `perm.struct` |
| `perm.record` | removed with the `perm` keyword |
| `perm.fields` | removed; a `Phantom` field is a field |
| `perm.index-eq` | `logic.transport` |
| `perm.linear` | removed; `!Discard` on any type |
| `perm.fungible`, `perm.fungible.builtin`, `fn.contract.fungible` | `fn.contract.entries`; `std` writes the `Fungible` implementations |
| `perm.root`, `fn.entry.roots` | roots are `Phantom` structs that `std`'s entry builds |
| `types.logical.held`, `core.entry.held` | `types.remains` |
| `core.syntax.steps`, `core.check.take`, `core.check.put`, `core.check.step` | removed; `fn.erase` |
| `core.check.abort` | removed; `abort` is a trusted `std` function |
| `core.check.bound` | loses `Asset`, `Charter` and the deed rules |
| `core.check.reserved` | `perm.struct` |
| `core.check.enter.pinned` | restated over a local |
| `core.ghost` | the ledger moves to TRUST.md |
| `mem.deeds`, `life.types` | declarations rewritten as `Phantom` structs (`Alive<k>`) |

| Area | Effect |
|---|---|
| Types and interfaces | New marker trait `Phantom`; `Fungible` drops `Logical`; logical generic parameters carry permission identity |
| Contracts, logic and proofs | Lookup by type unchanged; G2 adds transport obligations where index equalities were; logic functions never take permissions |
| Ownership and permissions | One ownership system (places); linearity by `!Discard`; `Remains<T>` replaces `Held<T>` |
| Erasure and runtime behavior | `Phantom` values and erased calls are removed; `needs`/`gives` entries are ordinary parameters and results, erased by type, so a runtime `Fungible` entry costs what the parameter costs |
| Modules, compilation and caching | Core records each declaration's module for sealing; `#[attr(Erase)]` appears in module specs (RFC 0051) |
| C interoperability | None |
| Earlier RFCs | RFC 0071 withdrawn; RFC 0003, 0017 and 0023 (E6) revised as above; M1-302 (`Deed::cast`) and M1-303 (record flattening) become temporary |

## Alternatives

- **Keep the permission category** and fix its seams one by one (CORE-2,
  CORE-5, CORE-9, CORE-14). This keeps two ownership systems in Core and
  every layer's kind checks.
- **Indices as fields plus contracts** (`Alive { life }` with
  `own.life === k`). Two values could then exist with different lives, so
  `Alive` would not be `Fungible`, lookup by type would be unsound for it,
  and every match would become search work (D1).
- **Permissions as linear logical values in `L`** without the kinds (D2 (b)).
  Smaller change, but Core keeps two homes for ownership.
- **Trusted types** with no constructor for `Deed`, `Alive` and the roots
  (D19 (a)). Deferred; see the forging issue.

## Prior art

- Rust: zero-sized types, `PhantomData`, privacy as the only way to stop
  construction, and references to zero-sized types that are still
  pointers (D13).
- Verus: `tracked` ghost resources that erase, and ghost code that must
  terminate. Our erased functions follow the same idea with an explicit,
  verified attribute.
- Iris: resource algebras (charters), fractional points-to, and the
  frame-preserving update that `Update` states.
- Lean: `Eq.rec` as the model for transport (G2).

## Unresolved questions

- [deed-forging-in-defining-module](../../issues/deed-forging-in-defining-module.md):
  a defining module can still forge its own permissions. Accepted for now
  (D19); trusted types are the candidate fix.
- Recursion in erased functions (`#[decreases]`) for inductive ghost code.
  Not needed for this RFC; no worse than today.
- Sequence (D14): after M1 lands, a Lean prototype of five cases (an
  `Alive<k>` borrowed, consumed, then refused; two `Budget`s with different
  balances; a fractional `PointsTo` over a cell that owns a resource; an
  attempt to make a `Deed` outside its module; an erased function over a
  type with an effectful `Drop`), then the full Lean model, then Rust, with
  the std check's compile time measured before and after.
