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
pub struct PointsTo<T, p: Ptr<T>, frac: Frac> {
    value: Snap<T>,
    a: Asset<Heap>, at: @(a === cell_asset(p)),
    s: Heap,        st: @(s === cell(p, frac, value)),
    deed: Deed<Heap, a, s>,
}

#[derive(Phantom)]
pub struct Budget<pool: PoolId> {
    left: Nat,
    a: Asset<Credits>, at: @(a === pool.asset),
    s: Credits,        st: @(s === share(left)),
    deed: Deed<Credits, a, s>,
}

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
| D20 | Type indices stay variables (`types.param.logical`): an index that would be an expression is bound as a logical parameter or field with an equality proof; only that rule's "opaque type only" clause is lifted, so `Deed<C, asset, stake: C>` is allowed. Literals may be written directly (`Right<7>`); nullary calls such as `R::empty()` are expressions and are bound the same way (Nikhil 2026-12-17 17:01Z, 18:00Z) |
| D22 | Logic fn signatures take logical types only; receivers are typed (`self` = `ModelOf<Self>`, `self: Snap<Self>`; `&self` rejected); `Fungible` drops `Logical` and its law is `same(a: Snap<Self>, b: Snap<Self>) -> @(a === b)`, over every value; D10 needs no rule of its own. Reverses M1-304's `&R` logic parameters (Nikhil 2026-12-17 17:08Z-17:15Z) |
| D23 | P0230 is reworded "a runtime function called from logical code" (erased functions included) and enforces `logic.fn`; P0322's programs become P0310 (a place used after its value is moved out); P0322 retires with the build (Nikhil 2026-12-17 17:58Z) |
| D24 | `std`'s deed functions: no expression index even in trusted functions (`split` takes a proof `ab === C::join(a, b)`; `join` returns the joined stake with that proof and the deed); `Deed` and `Alive<k>` are `Phantom` and `!Discard`, the roots `Abort`, `Heap`, `Globals` are `Phantom` and not `!Discard`; `abort` is a trusted `abort(&Abort) -> !` that Core treats as a primitive (Nikhil 2026-12-17 23:58Z) |
| D25 | `Deed` is `Phantom` but not `!Discard` (affine): dropping a deed loses that stake for good, which is safe; a protocol that needs its deed back wraps it in its own `!Discard` type. Supersedes the `Deed` half of D24's linearity; `Alive<k>` stays `!Discard` (Nikhil 2026-12-18 04:56Z) |
| D21 | No partial type-argument lists: the deed functions are called as `Deed::create(..)`, `Deed::split(d, ..)`, all arguments inferred as for `Vec::new()`; where inference cannot fix them, all are written (Nikhil 2026-12-17 17:02Z) |

## Rules

The new rules are in the proposed chapter
[spec/80-proposed-permissions-as-structs.md](../../spec/80-proposed-permissions-as-structs.md),
with planned diagnostics P0264-P0267 and P0269. `erase.phantom` has only an accepting
example: erasure changes no result a program can compute, so no program is
rejected by it alone.

| Rule | Examples |
|---|---|
| `perm.struct` | `litmus-packages/perm-struct/sealed-built-elsewhere.reject.json`, `litmus-packages/perm-struct/sealed-built-in-own-module.accept.json`, `litmus/perm-record/declared.reject.prvb` |
| `logic.transport` | `litmus/perm-struct/transport-by-equality.accept.prvb`, `litmus/perm-struct/transport-not-equality.reject.prvb` |
| `types.class.phantom` | `litmus/perm-struct/phantom-fields-phantom.accept.prvb`, `litmus/perm-struct/phantom-runtime-field.reject.prvb` |
| `erase.phantom` | `litmus/perm-struct/phantom-values-run.accept.prvb` |
| `fn.contract.entries` | `litmus/perm-struct/entry-fungible.accept.prvb`, `litmus/perm-struct/entry-runtime-fungible.accept.prvb`, `litmus/perm-struct/entry-runtime-type.reject.prvb` |
| `fn.erase` | `litmus/perm-struct/erase-ghost-split.accept.prvb`, `litmus/perm-struct/erase-runtime-parameter.reject.prvb` |
| `types.remains` | `litmus/perm-struct/remains-discardable.accept.prvb`, `litmus/perm-struct/remains-linear-dropped.reject.prvb` |
| `types.param.index` | `litmus/perm-struct/index-bound-with-proof.accept.prvb`, `litmus/perm-struct/index-expression.reject.prvb` |
| `logic.fn.signature` | `litmus/perm-struct/logic-typed-receiver.accept.prvb`, `litmus/perm-struct/logic-reference-receiver.reject.prvb` |
| `elab.join` | `litmus/perm-record/match-arms-outer-permissions-variant-2.reject.prvb`, `litmus/perm-record/match-arms-outer-permissions.accept.prvb`, `litmus/perm-record/owned-permissions-loop-backedges-variant-2.reject.prvb`, `litmus/perm-record/owned-permissions-loop-backedges-variant-3.reject.prvb`, `litmus/perm-record/owned-permissions-loop-backedges.accept.prvb`, `litmus/perm-record/owned-permissions-reaching-arms-variant-2.reject.prvb`, `litmus/perm-record/owned-permissions-reaching-arms.accept.prvb`, `litmus/perm-record/short-circuit-permission-change.reject.prvb` |
| `fn.accessor` | `litmus/fn-accessor/shared-accessors-generic-records-variant-2.reject.prvb`, `litmus/fn-accessor/shared-accessors-generic-records.accept.prvb` |
| `fn.accessor.yield` | `litmus/fn-accessor/generic-accessor-projections-variant-2.accept.prvb`, `litmus/fn-accessor/generic-accessor-projections-variant-3.accept.prvb`, `litmus/fn-accessor/generic-accessor-projections-variant-4.accept.prvb`, `litmus/fn-accessor/generic-accessor-projections.accept.prvb` |
| `fn.contract` | `litmus/perm-record/requirements-shared-permission-values-variant-2.accept.prvb`, `litmus/perm-record/requirements-shared-permission-values-variant-3.reject.prvb`, `litmus/perm-record/requirements-shared-permission-values-variant-4.reject.prvb`, `litmus/perm-record/requirements-shared-permission-values-variant-5.reject.prvb`, `litmus/perm-record/requirements-shared-permission-values.accept.prvb` |
| `fn.contract.discharge` | `litmus/fn-contract/borrowed-permission-and-proof-variant-2.reject.prvb`, `litmus/fn-contract/borrowed-permission-and-proof-variant-3.reject.prvb`, `litmus/fn-contract/borrowed-permission-and-proof.accept.prvb`, `litmus/fn-contract/proof-requirement-shared-record-variant-2.reject.prvb`, `litmus/fn-contract/proof-requirement-shared-record-variant-3.reject.prvb`, `litmus/fn-contract/proof-requirement-shared-record.accept.prvb`, `litmus/fn-contract/unit-arguments-requirements-variant-2.reject.prvb`, `litmus/fn-contract/unit-arguments-requirements.accept.prvb` |
| `fn.contract.explicit.named` | `litmus/fn-contract/sparse-named-inputs-outputs-variant-2.reject.prvb`, `litmus/fn-contract/sparse-named-inputs-outputs-variant-3.reject.prvb`, `litmus/fn-contract/sparse-named-inputs-outputs-variant-4.reject.prvb`, `litmus/fn-contract/sparse-named-inputs-outputs-variant-5.reject.prvb`, `litmus/fn-contract/sparse-named-inputs-outputs.accept.prvb`, `litmus/fn-contract/sparse-unit-arguments-variant-2.reject.prvb`, `litmus/fn-contract/sparse-unit-arguments-variant-3.reject.prvb`, `litmus/fn-contract/sparse-unit-arguments-variant-4.reject.prvb`, `litmus/fn-contract/sparse-unit-arguments.accept.prvb` |
| `fn.contract.find` | `litmus/perm-deed/deed-contract-implicit-inputs-variant-2.reject.prvb`, `litmus/perm-deed/deed-contract-implicit-inputs-variant-3.reject.prvb`, `litmus/perm-deed/deed-contract-implicit-inputs.accept.prvb`, `litmus/perm-record/omitted-record-requirements-variant-2.reject.prvb`, `litmus/perm-record/omitted-record-requirements-variant-3.reject.prvb`, `litmus/perm-record/omitted-record-requirements.accept.prvb` |
| `fn.contract.find.choice` | `litmus/fn-contract/contract-lookup-order-variant-2.accept.prvb`, `litmus/fn-contract/contract-lookup-order-variant-3.reject.prvb`, `litmus/fn-contract/contract-lookup-order.accept.prvb` |
| `fn.contract.modes` | `litmus/fn-contract/mutable-primitive-requirements-variant-2.reject.prvb`, `litmus/fn-contract/mutable-primitive-requirements-variant-3.reject.prvb`, `litmus/fn-contract/mutable-primitive-requirements-variant-4.reject.prvb`, `litmus/fn-contract/mutable-primitive-requirements-variant-5.reject.prvb`, `litmus/fn-contract/mutable-primitive-requirements-variant-6.accept.prvb`, `litmus/fn-contract/mutable-primitive-requirements-variant-7.accept.prvb`, `litmus/fn-contract/mutable-primitive-requirements.accept.prvb`, `litmus/perm-record/calls-shared-permission-requirements-variant-2.reject.prvb`, `litmus/perm-record/calls-shared-permission-requirements-variant-3.reject.prvb`, `litmus/perm-record/calls-shared-permission-requirements.accept.prvb`, `litmus/perm-record/shared-permissions-in-bodies-variant-2.reject.prvb`, `litmus/perm-record/shared-permissions-in-bodies.accept.prvb` |
| `fn.contract.ordinary` | `litmus/fn-contract/data-and-permissions-order-variant-2.reject.prvb`, `litmus/fn-contract/data-and-permissions-order.accept.prvb` |
| `fn.contract.unit` | `litmus/fn-contract/unit-inputs-before-erasure-variant-2.reject.prvb`, `litmus/fn-contract/unit-inputs-before-erasure.accept.prvb`, `litmus/perm-fungible/unit-fungible-witness-variant-2.reject.prvb`, `litmus/perm-fungible/unit-fungible-witness.accept.prvb` |
| `gen.assoc` | `litmus/gen-assoc/permission-head-associated-type.reject.prvb` |
| `gen.trait.members` | `litmus/gen-trait/typed-members-erased-permissions-variant-2.accept.prvb`, `litmus/gen-trait/typed-members-erased-permissions-variant-3.accept.prvb`, `litmus/gen-trait/typed-members-erased-permissions-variant-4.accept.prvb`, `litmus/gen-trait/typed-members-erased-permissions-variant-5.accept.prvb`, `litmus/gen-trait/typed-members-erased-permissions-variant-6.accept.prvb`, `litmus/gen-trait/typed-members-erased-permissions-variant-7.accept.prvb`, `litmus/gen-trait/typed-members-erased-permissions.accept.prvb` |
| `life.alive-explicit` | `litmus/life-alive/alive-through-fields-variant-2.reject.prvb`, `litmus/life-alive/alive-through-fields-variant-3.reject.prvb`, `litmus/life-alive/alive-through-fields.accept.prvb`, `litmus/life-alive/alive-through-parameters-variant-2.reject.prvb`, `litmus/life-alive/alive-through-parameters.accept.prvb`, `litmus/life-alive/steps-borrow-alive-variant-2.reject.prvb`, `litmus/life-alive/steps-borrow-alive-variant-3.reject.prvb`, `litmus/life-alive/steps-borrow-alive.accept.prvb` |
| `life.lend` | `litmus/life-lend/mut-lend-excludes-owner-variant-2.reject.prvb`, `litmus/life-lend/mut-lend-excludes-owner-variant-3.reject.prvb`, `litmus/life-lend/mut-lend-excludes-owner.accept.prvb`, `litmus/life-lend/mutable-scopes-restore-referent.accept.prvb`, `litmus/life-lend/shared-lending-runs.accept.prvb` |
| `life.shared-model` | `litmus/life-lend/shared-reads-export-model-variant-2.reject.prvb`, `litmus/life-lend/shared-reads-export-model-variant-3.reject.prvb`, `litmus/life-lend/shared-reads-export-model.accept.prvb` |
| `life.types` | `litmus/life-alive/lifetime-arguments-binders-variant-2.reject.prvb`, `litmus/life-alive/lifetime-arguments-binders-variant-3.reject.prvb`, `litmus/life-alive/lifetime-arguments-binders-variant-4.reject.prvb`, `litmus/life-alive/lifetime-arguments-binders.accept.prvb` |
| `logic.rewrite` | `litmus/logic-rewrite/snapshot-rewrite-dependent-fields-variant-2.reject.prvb`, `litmus/logic-rewrite/snapshot-rewrite-dependent-fields.accept.prvb` |
| `ops.pat.modes` | `litmus/values-match/nested-enum-reference-capability.reject.prvb` |
| `ops.split` | `litmus/values-element/generic-enum-shared-array.reject.prvb` |
| `perm.asset` | `litmus/perm-charter/opaque-keys-asset-variant-2.reject.prvb`, `litmus/perm-charter/opaque-keys-asset-variant-3.reject.prvb`, `litmus/perm-charter/opaque-keys-asset-variant-4.reject.prvb`, `litmus/perm-charter/opaque-keys-asset.accept.prvb` |
| `perm.charter` | `litmus/perm-charter/charter-calls-before-erasure-variant-2.reject.prvb`, `litmus/perm-charter/charter-calls-before-erasure-variant-3.reject.prvb`, `litmus/perm-charter/charter-calls-before-erasure-variant-4.reject.prvb`, `litmus/perm-charter/charter-calls-before-erasure.accept.prvb`, `litmus/perm-charter/charter-member-trait-index.reject.prvb`, `litmus/perm-charter/charter-member.accept.prvb`, `litmus/perm-charter/charter-proofs-branch-bindings-variant-2.reject.prvb`, `litmus/perm-charter/charter-proofs-branch-bindings-variant-3.accept.prvb`, `litmus/perm-charter/charter-proofs-branch-bindings-variant-4.reject.prvb`, `litmus/perm-charter/charter-proofs-branch-bindings.accept.prvb`, `litmus/perm-charter/charter-relay.accept.prvb`, `litmus/perm-charter/charter-result-tuples-variant-2.reject.prvb`, `litmus/perm-charter/charter-result-tuples-variant-3.reject.prvb`, `litmus/perm-charter/charter-result-tuples-variant-4.reject.prvb`, `litmus/perm-charter/charter-result-tuples.accept.prvb`, `litmus/perm-charter/charter-results-scope-variant-2.reject.prvb`, `litmus/perm-charter/charter-results-scope-variant-3.reject.prvb`, `litmus/perm-charter/charter-results-scope-variant-4.reject.prvb`, `litmus/perm-charter/charter-results-scope-variant-5.reject.prvb`, `litmus/perm-charter/charter-results-scope-variant-6.reject.prvb`, `litmus/perm-charter/charter-results-scope-variant-7.accept.prvb`, `litmus/perm-charter/charter-results-scope.accept.prvb`, `litmus/perm-charter/charter-steps-borrow-records-variant-2.accept.prvb`, `litmus/perm-charter/charter-steps-borrow-records-variant-3.reject.prvb`, `litmus/perm-charter/charter-steps-borrow-records-variant-4.reject.prvb`, `litmus/perm-charter/charter-steps-borrow-records-variant-5.reject.prvb`, `litmus/perm-charter/charter-steps-borrow-records.accept.prvb`, `litmus/perm-charter/charter-steps-construct-records-variant-2.reject.prvb`, `litmus/perm-charter/charter-steps-construct-records.accept.prvb`, `litmus/perm-charter/charter-steps-proof-requirements-variant-2.reject.prvb`, `litmus/perm-charter/charter-steps-proof-requirements-variant-3.reject.prvb`, `litmus/perm-charter/charter-steps-proof-requirements-variant-4.accept.prvb`, `litmus/perm-charter/charter-steps-proof-requirements-variant-5.reject.prvb`, `litmus/perm-charter/charter-steps-proof-requirements-variant-6.reject.prvb`, `litmus/perm-charter/charter-steps-proof-requirements.accept.prvb`, `litmus/perm-charter/charter-steps-proof-results-variant-2.reject.prvb`, `litmus/perm-charter/charter-steps-proof-results-variant-3.accept.prvb`, `litmus/perm-charter/charter-steps-proof-results-variant-4.reject.prvb`, `litmus/perm-charter/charter-steps-proof-results-variant-5.accept.prvb`, `litmus/perm-charter/charter-steps-proof-results-variant-6.accept.prvb`, `litmus/perm-charter/charter-steps-proof-results-variant-7.accept.prvb`, `litmus/perm-charter/charter-steps-proof-results-variant-8.reject.prvb`, `litmus/perm-charter/charter-steps-proof-results.accept.prvb`, `litmus/perm-charter/charter-steps-shared-state-variant-2.reject.prvb`, `litmus/perm-charter/charter-steps-shared-state-variant-3.accept.prvb`, `litmus/perm-charter/charter-steps-shared-state-variant-4.reject.prvb`, `litmus/perm-charter/charter-steps-shared-state-variant-5.accept.prvb`, `litmus/perm-charter/charter-steps-shared-state.accept.prvb`, `litmus/perm-charter/charter-steps-transfer-records-variant-2.reject.prvb`, `litmus/perm-charter/charter-steps-transfer-records-variant-3.reject.prvb`, `litmus/perm-charter/charter-steps-transfer-records-variant-4.accept.prvb`, `litmus/perm-charter/charter-steps-transfer-records.accept.prvb`, `litmus/perm-charter/erased-charter-snapshots-variant-2.reject.prvb`, `litmus/perm-charter/erased-charter-snapshots.accept.prvb`, `litmus/perm-charter/generic-charter-records-variant-2.reject.prvb`, `litmus/perm-charter/generic-charter-records-variant-3.reject.prvb`, `litmus/perm-charter/generic-charter-records-variant-4.reject.prvb`, `litmus/perm-charter/generic-charter-records.accept.prvb`, `litmus/perm-charter/inherent-charter-contract-variant-2.reject.prvb`, `litmus/perm-charter/inherent-charter-contract-variant-3.reject.prvb`, `litmus/perm-charter/inherent-charter-contract-variant-4.reject.prvb`, `litmus/perm-charter/inherent-charter-contract.accept.prvb`, `litmus/perm-charter/inherent-charter-owner-index-variant-2.accept.prvb`, `litmus/perm-charter/inherent-charter-owner-index-variant-3.reject.prvb`, `litmus/perm-charter/inherent-charter-owner-index.accept.prvb`, `litmus/perm-charter/methods-charter-impl-bound-variant-2.reject.prvb`, `litmus/perm-charter/methods-charter-impl-bound-variant-3.reject.prvb`, `litmus/perm-charter/methods-charter-impl-bound-variant-4.accept.prvb`, `litmus/perm-charter/methods-charter-impl-bound.accept.prvb`, `litmus/perm-charter/snapshots-with-charter-actions-variant-2.reject.prvb`, `litmus/perm-charter/snapshots-with-charter-actions-variant-3.reject.prvb`, `litmus/perm-charter/snapshots-with-charter-actions.accept.prvb`, `litmus/perm-charter/terminal-conditional-charter-arms-variant-2.reject.prvb`, `litmus/perm-charter/terminal-conditional-charter-arms.accept.prvb` |
| `perm.deed` | `litmus/perm-deed/certified-loop-deed-operations-variant-2.reject.prvb`, `litmus/perm-deed/certified-loop-deed-operations-variant-3.reject.prvb`, `litmus/perm-deed/certified-loop-deed-operations-variant-4.accept.prvb`, `litmus/perm-deed/certified-loop-deed-operations.accept.prvb`, `litmus/perm-deed/contract-indices-written-deeds-variant-2.reject.prvb`, `litmus/perm-deed/contract-indices-written-deeds-variant-3.reject.prvb`, `litmus/perm-deed/contract-indices-written-deeds.accept.prvb`, `litmus/perm-deed/deed-alongside-data-variant-2.reject.prvb`, `litmus/perm-deed/deed-alongside-data-variant-3.reject.prvb`, `litmus/perm-deed/deed-alongside-data-variant-4.accept.prvb`, `litmus/perm-deed/deed-alongside-data.accept.prvb`, `litmus/perm-deed/deed-call-named-proof-argument-variant-2.reject.prvb`, `litmus/perm-deed/deed-call-named-proof-argument.accept.prvb`, `litmus/perm-deed/deed-call-returns-named-evidence-variant-2.reject.prvb`, `litmus/perm-deed/deed-call-returns-named-evidence.accept.prvb`, `litmus/perm-deed/deed-call-shares-logical-value-variant-2.reject.prvb`, `litmus/perm-deed/deed-call-shares-logical-value.accept.prvb`, `litmus/perm-deed/deed-call-with-data-variant-2.reject.prvb`, `litmus/perm-deed/deed-call-with-data.accept.prvb`, `litmus/perm-deed/deed-calls-data-effects-variant-2.reject.prvb`, `litmus/perm-deed/deed-calls-data-effects-variant-3.accept.prvb`, `litmus/perm-deed/deed-calls-data-effects.accept.prvb`, `litmus/perm-deed/deed-calls-dependent-results-variant-2.reject.prvb`, `litmus/perm-deed/deed-calls-dependent-results.accept.prvb`, `litmus/perm-deed/deed-calls-logical-results-variant-2.reject.prvb`, `litmus/perm-deed/deed-calls-logical-results-variant-3.reject.prvb`, `litmus/perm-deed/deed-calls-logical-results-variant-4.reject.prvb`, `litmus/perm-deed/deed-calls-logical-results.accept.prvb`, `litmus/perm-deed/deed-contract-returns-owned-variant-2.reject.prvb`, `litmus/perm-deed/deed-contract-returns-owned-variant-3.reject.prvb`, `litmus/perm-deed/deed-contract-returns-owned-variant-4.reject.prvb`, `litmus/perm-deed/deed-contract-returns-owned-variant-5.accept.prvb`, `litmus/perm-deed/deed-contract-returns-owned.accept.prvb`, `litmus/perm-deed/deed-contracts-loops-variant-2.reject.prvb`, `litmus/perm-deed/deed-contracts-loops-variant-3.reject.prvb`, `litmus/perm-deed/deed-contracts-loops.accept.prvb`, `litmus/perm-deed/deed-function-own-proof-variant-2.reject.prvb`, `litmus/perm-deed/deed-function-own-proof.accept.prvb`, `litmus/perm-deed/deed-helper-input-bound-variant-2.reject.prvb`, `litmus/perm-deed/deed-helper-input-bound.accept.prvb`, `litmus/perm-deed/deed-helper-logical-index-variant-2.reject.prvb`, `litmus/perm-deed/deed-helper-logical-index-variant-3.reject.prvb`, `litmus/perm-deed/deed-helper-logical-index-variant-4.reject.prvb`, `litmus/perm-deed/deed-helper-logical-index-variant-5.reject.prvb`, `litmus/perm-deed/deed-helper-logical-index-variant-6.accept.prvb`, `litmus/perm-deed/deed-helper-logical-index.accept.prvb`, `litmus/perm-deed/deed-helpers-borrow-forward-variant-2.reject.prvb`, `litmus/perm-deed/deed-helpers-borrow-forward-variant-3.reject.prvb`, `litmus/perm-deed/deed-helpers-borrow-forward-variant-4.reject.prvb`, `litmus/perm-deed/deed-helpers-borrow-forward-variant-5.accept.prvb`, `litmus/perm-deed/deed-helpers-borrow-forward-variant-6.accept.prvb`, `litmus/perm-deed/deed-helpers-borrow-forward.accept.prvb`, `litmus/perm-deed/deed-helpers-data-variant-2.reject.prvb`, `litmus/perm-deed/deed-helpers-data-variant-3.reject.prvb`, `litmus/perm-deed/deed-helpers-data.accept.prvb`, `litmus/perm-deed/deed-methods-receiver-modes-variant-2.reject.prvb`, `litmus/perm-deed/deed-methods-receiver-modes-variant-3.reject.prvb`, `litmus/perm-deed/deed-methods-receiver-modes-variant-4.accept.prvb`, `litmus/perm-deed/deed-methods-receiver-modes.accept.prvb`, `litmus/perm-deed/deed-operands-scalar-snapshots-variant-2.reject.prvb`, `litmus/perm-deed/deed-operands-scalar-snapshots.accept.prvb`, `litmus/perm-deed/erased-deed-helpers-variant-2.reject.prvb`, `litmus/perm-deed/erased-deed-helpers-variant-3.accept.prvb`, `litmus/perm-deed/erased-deed-helpers.accept.prvb`, `litmus/perm-deed/erased-helper-deed-snapshots-variant-2.reject.prvb`, `litmus/perm-deed/erased-helper-deed-snapshots-variant-3.reject.prvb`, `litmus/perm-deed/erased-helper-deed-snapshots.accept.prvb`, `litmus/perm-deed/erased-steps-generic-arguments.accept.prvb`, `litmus/perm-deed/exclusive-deed-reborrow-variant-2.reject.prvb`, `litmus/perm-deed/exclusive-deed-reborrow-variant-3.reject.prvb`, `litmus/perm-deed/exclusive-deed-reborrow.accept.prvb`, `litmus/perm-deed/step-calls-local-snapshot-variant-2.reject.prvb`, `litmus/perm-deed/step-calls-local-snapshot.accept.prvb`, `litmus/perm-deed/trait-members-deed-proofs-variant-2.reject.prvb`, `litmus/perm-deed/trait-members-deed-proofs-variant-3.reject.prvb`, `litmus/perm-deed/trait-members-deed-proofs.accept.prvb`, `litmus/perm-deed/unnamed-deed-output-gives-variant-2.reject.prvb`, `litmus/perm-deed/unnamed-deed-output-gives-variant-3.accept.prvb`, `litmus/perm-deed/unnamed-deed-output-gives.accept.prvb` |
| `perm.define` | `litmus/perm-record/constructed-nominal-permission.reject.prvb`, `litmus/perm-record/nominal-permission-carrier-bound.reject.prvb` |
| `perm.fields` | `litmus/perm-record/packed-permissions-opaque-index-variant-2.reject.prvb`, `litmus/perm-record/packed-permissions-opaque-index-variant-3.reject.prvb`, `litmus/perm-record/packed-permissions-opaque-index.accept.prvb` |
| `perm.fungible` | `litmus/perm-fungible/charter-fungible.accept.prvb`, `litmus/perm-fungible/concrete-fungible-law-records-variant-2.reject.prvb`, `litmus/perm-fungible/concrete-fungible-law-records.reject.prvb`, `litmus/perm-fungible/opaque-permission-contract-variant-2.reject.prvb`, `litmus/perm-fungible/opaque-permission-contract-variant-3.accept.prvb`, `litmus/perm-fungible/opaque-permission-contract-variant-4.reject.prvb`, `litmus/perm-fungible/opaque-permission-contract-variant-5.reject.prvb`, `litmus/perm-fungible/opaque-permission-contract.accept.prvb`, `litmus/perm-fungible/pure-fungible-snapshot-equality-variant-2.reject.prvb`, `litmus/perm-fungible/pure-fungible-snapshot-equality-variant-3.reject.prvb`, `litmus/perm-fungible/pure-fungible-snapshot-equality-variant-4.reject.prvb`, `litmus/perm-fungible/pure-fungible-snapshot-equality-variant-5.accept.prvb`, `litmus/perm-fungible/pure-fungible-snapshot-equality.accept.prvb`, `litmus/perm-fungible/record-requirement-fungible-variant-2.accept.prvb`, `litmus/perm-fungible/record-requirement-fungible-variant-3.reject.prvb`, `litmus/perm-fungible/record-requirement-fungible-variant-4.reject.prvb`, `litmus/perm-fungible/record-requirement-fungible-variant-5.reject.prvb`, `litmus/perm-fungible/record-requirement-fungible.accept.prvb`, `litmus/perm-fungible/record-requirement-law-bounds-variant-2.reject.prvb`, `litmus/perm-fungible/record-requirement-law-bounds.accept.prvb` |
| `perm.index-eq` | `litmus/perm-deed/deed-bindings-equal-indices-variant-2.reject.prvb`, `litmus/perm-deed/deed-bindings-equal-indices-variant-3.reject.prvb`, `litmus/perm-deed/deed-bindings-equal-indices.accept.prvb`, `litmus/perm-deed/wrapper-index-apart-from-asset-variant-2.reject.prvb`, `litmus/perm-deed/wrapper-index-apart-from-asset-variant-3.reject.prvb`, `litmus/perm-deed/wrapper-index-apart-from-asset-variant-4.reject.prvb`, `litmus/perm-deed/wrapper-index-apart-from-asset-variant-5.reject.prvb`, `litmus/perm-deed/wrapper-index-apart-from-asset-variant-6.accept.prvb`, `litmus/perm-deed/wrapper-index-apart-from-asset-variant-7.reject.prvb`, `litmus/perm-deed/wrapper-index-apart-from-asset.accept.prvb`, `litmus/perm-deed/wrapper-keeps-declared-index-variant-10.accept.prvb`, `litmus/perm-deed/wrapper-keeps-declared-index-variant-11.reject.prvb`, `litmus/perm-deed/wrapper-keeps-declared-index-variant-12.reject.prvb`, `litmus/perm-deed/wrapper-keeps-declared-index-variant-2.accept.prvb`, `litmus/perm-deed/wrapper-keeps-declared-index-variant-3.reject.prvb`, `litmus/perm-deed/wrapper-keeps-declared-index-variant-4.reject.prvb`, `litmus/perm-deed/wrapper-keeps-declared-index-variant-5.accept.prvb`, `litmus/perm-deed/wrapper-keeps-declared-index-variant-6.reject.prvb`, `litmus/perm-deed/wrapper-keeps-declared-index-variant-7.reject.prvb`, `litmus/perm-deed/wrapper-keeps-declared-index-variant-8.reject.prvb`, `litmus/perm-deed/wrapper-keeps-declared-index-variant-9.reject.prvb`, `litmus/perm-deed/wrapper-keeps-declared-index.accept.prvb` |
| `perm.record` | `litmus/perm-record/calls-pass-owned-records-variant-2.reject.prvb`, `litmus/perm-record/calls-pass-owned-records-variant-3.reject.prvb`, `litmus/perm-record/calls-pass-owned-records.accept.prvb`, `litmus/perm-record/charter-bounded-permission.accept.prvb`, `litmus/perm-record/charter-generic-permission.accept.prvb`, `litmus/perm-record/charter-indexed-owner.accept.prvb`, `litmus/perm-record/charter-indexed-trait.accept.prvb`, `litmus/perm-record/charter-nominal-permission.accept.prvb`, `litmus/perm-record/charter-packed-permission-variant-2.accept.prvb`, `litmus/perm-record/charter-packed-permission-variant-3.reject.prvb`, `litmus/perm-record/charter-packed-permission-variant-4.reject.prvb`, `litmus/perm-record/charter-packed-permission.accept.prvb`, `litmus/perm-record/charter-record-needs.accept.prvb`, `litmus/perm-record/charter-record-proof-needs.accept.prvb`, `litmus/perm-record/charter-runtime-record-needs.accept.prvb`, `litmus/perm-record/charter-shared-permission.accept.prvb`, `litmus/perm-record/contract-output-rebinds-record-variant-2.reject.prvb`, `litmus/perm-record/contract-output-rebinds-record-variant-3.accept.prvb`, `litmus/perm-record/contract-output-rebinds-record-variant-4.accept.prvb`, `litmus/perm-record/contract-output-rebinds-record.accept.prvb`, `litmus/perm-record/contract-record-output-key-variant-2.accept.prvb`, `litmus/perm-record/contract-record-output-key-variant-3.reject.prvb`, `litmus/perm-record/contract-record-output-key.accept.prvb`, `litmus/perm-record/exclusive-record-field-access-variant-2.reject.prvb`, `litmus/perm-record/exclusive-record-field-access-variant-3.reject.prvb`, `litmus/perm-record/exclusive-record-field-access.accept.prvb`, `litmus/perm-record/exclusive-record-reborrow-variant-2.reject.prvb`, `litmus/perm-record/exclusive-record-reborrow.accept.prvb`, `litmus/perm-record/generic-payload-records-variant-2.reject.prvb`, `litmus/perm-record/generic-payload-records-variant-3.reject.prvb`, `litmus/perm-record/generic-payload-records.accept.prvb`, `litmus/perm-record/indexed-permission-live-key.reject.prvb`, `litmus/perm-record/local-records-pack-indices-variant-2.reject.prvb`, `litmus/perm-record/local-records-pack-indices-variant-3.reject.prvb`, `litmus/perm-record/local-records-pack-indices.accept.prvb`, `litmus/perm-record/mixed-results-transfer-variant-2.reject.prvb`, `litmus/perm-record/mixed-results-transfer.accept.prvb`, `litmus/perm-record/owned-record-storage-variant-2.reject.prvb`, `litmus/perm-record/owned-record-storage.accept.prvb`, `litmus/perm-record/owned-record-transfer-variant-2.accept.prvb`, `litmus/perm-record/owned-record-transfer-variant-3.accept.prvb`, `litmus/perm-record/owned-record-transfer-variant-4.accept.prvb`, `litmus/perm-record/owned-record-transfer-variant-5.reject.prvb`, `litmus/perm-record/owned-record-transfer.accept.prvb`, `litmus/perm-record/owned-records-move-fields-variant-2.reject.prvb`, `litmus/perm-record/owned-records-move-fields.accept.prvb`, `litmus/perm-record/shared-permission-relays-record-variant-2.reject.prvb`, `litmus/perm-record/shared-permission-relays-record-variant-3.reject.prvb`, `litmus/perm-record/shared-permission-relays-record.accept.prvb`, `litmus/perm-record/shared-record-owned-fields-variant-2.reject.prvb`, `litmus/perm-record/shared-record-owned-fields-variant-3.reject.prvb`, `litmus/perm-record/shared-record-owned-fields-variant-4.reject.prvb`, `litmus/perm-record/shared-record-owned-fields.accept.prvb`, `litmus/perm-record/whole-record-transfers-variant-2.reject.prvb`, `litmus/perm-record/whole-record-transfers-variant-3.reject.prvb`, `litmus/perm-record/whole-record-transfers.accept.prvb` |
| `perm.rules` | `litmus/perm-charter/charter-creation-proof-variant-2.reject.prvb`, `litmus/perm-charter/charter-creation-proof-variant-3.reject.prvb`, `litmus/perm-charter/charter-creation-proof.accept.prvb`, `litmus/perm-charter/charter-update-validation-variant-2.reject.prvb`, `litmus/perm-charter/charter-update-validation-variant-3.reject.prvb`, `litmus/perm-charter/charter-update-validation.accept.prvb`, `litmus/perm-charter/charter-validation-snapshot-variant-2.reject.prvb`, `litmus/perm-charter/charter-validation-snapshot.accept.prvb`, `litmus/perm-deed/deed-create-fresh-asset-variant-2.reject.prvb`, `litmus/perm-deed/deed-create-fresh-asset-variant-3.accept.prvb`, `litmus/perm-deed/deed-create-fresh-asset-variant-4.reject.prvb`, `litmus/perm-deed/deed-create-fresh-asset-variant-5.reject.prvb`, `litmus/perm-deed/deed-create-fresh-asset.accept.prvb`, `litmus/perm-deed/deed-primitives-stake-variant-10.reject.prvb`, `litmus/perm-deed/deed-primitives-stake-variant-2.reject.prvb`, `litmus/perm-deed/deed-primitives-stake-variant-3.reject.prvb`, `litmus/perm-deed/deed-primitives-stake-variant-4.reject.prvb`, `litmus/perm-deed/deed-primitives-stake-variant-5.reject.prvb`, `litmus/perm-deed/deed-primitives-stake-variant-6.reject.prvb`, `litmus/perm-deed/deed-primitives-stake-variant-7.reject.prvb`, `litmus/perm-deed/deed-primitives-stake-variant-8.reject.prvb`, `litmus/perm-deed/deed-primitives-stake-variant-9.reject.prvb`, `litmus/perm-deed/deed-primitives-stake.accept.prvb`, `litmus/perm-deed/deed-validation-proof-variant-2.reject.prvb`, `litmus/perm-deed/deed-validation-proof.accept.prvb` |
| `perm.rules.validate-two` | `litmus/perm-charter/combined-validation-proof-variant-2.reject.prvb`, `litmus/perm-charter/combined-validation-proof.accept.prvb` |
| `perm.tuple` | `litmus/perm-record/shared-permission-tuples-erase.accept.prvb`, `litmus/perm-record/shared-permission-tuples-variant-2.reject.prvb`, `litmus/perm-record/shared-permission-tuples-variant-3.reject.prvb`, `litmus/perm-record/shared-permission-tuples-variant-4.reject.prvb`, `litmus/perm-record/shared-permission-tuples.reject.prvb` |
| `perm.value` | `litmus/perm-record/owned-wrapper-identity-variant-2.reject.prvb`, `litmus/perm-record/owned-wrapper-identity-variant-3.reject.prvb`, `litmus/perm-record/owned-wrapper-identity-variant-4.reject.prvb`, `litmus/perm-record/owned-wrapper-identity-variant-5.reject.prvb`, `litmus/perm-record/owned-wrapper-identity.accept.prvb`, `litmus/perm-record/permission-transfer-erases.accept.prvb` |
| `types.logical.snapshot.perm` | `litmus/perm-deed/deed-snapshot-indices-variant-2.reject.prvb`, `litmus/perm-deed/deed-snapshot-indices-variant-3.reject.prvb`, `litmus/perm-deed/deed-snapshot-indices.accept.prvb`, `litmus/perm-record/erased-record-snapshot-fields-variant-2.reject.prvb`, `litmus/perm-record/erased-record-snapshot-fields-variant-3.reject.prvb`, `litmus/perm-record/erased-record-snapshot-fields.accept.prvb` |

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

A user function whose later result names an earlier one in its type, such
as `-> (at: Asset<R>, deed: Deed<R, at, value>)`, returns a dependent pair,
which is RFC 0081's (dependent tuples), not this RFC's. `std`'s trusted
`Deed::create` keeps today's binding of a trusted function's logical
results. These examples of the converted corpus use such user functions and
are gaps until RFC 0081 is built, each with its variants: in `perm-charter`,
`charter-calls-before-erasure`, `charter-result-tuples`,
`charter-results-scope`, `charter-steps-construct-records`,
`charter-steps-shared-state`, `methods-charter-impl-bound`,
`opaque-keys-asset` and `snapshots-with-charter-actions`; in `perm-deed`,
`deed-calls-dependent-results`, `deed-create-fresh-asset`,
`deed-operands-scalar-snapshots` and `deed-primitives-stake`; in
`perm-fungible`, `opaque-permission-contract`; in `perm-record`,
`mixed-results-transfer`, `owned-record-transfer` and
`packed-permissions-opaque-index`.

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
