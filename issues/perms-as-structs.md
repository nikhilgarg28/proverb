# Permissions as ordinary structs

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0080, accepted by Nikhil on 2026-12-16
- **Blocks:** the build, after M1 lands (D14)
- **Rules:** `perm.value`, `perm.fungible`, `perm.root`, `fn.contract.fungible`,
  `core.syntax.types`, `core.syntax.steps`, `core.entry.held`,
  `core.check.take`, `core.check.put`, `core.check.step`, `core.check.bound`,
  `core.check.reserved`, `core.check.abort`, `core.check.enter.pinned`,
  `core.ctx.own`, `core.ghost`, `mem.deeds`, `life.types`, `ops.using`

## The proposal in one paragraph

A permission is an ordinary struct that has no runtime size. What it is
about (an address, a lifetime, an asset and a stake) is a **logical generic
parameter**, written `<k: Lifetime>`, exactly as `Ref<k, T>` writes its
lifetime today. What it says that can change (the value in a cell) is a
**logical field**. It is linear because it is declared `!Discard`, and it is
not `Copy` because no struct is unless it says so. Nobody can forge it
because its type is **sealed**: only its own module builds or takes apart a
value of it. It costs nothing at run time because it is **zero-sized**, and
erasure removes zero-sized values whatever they are. Finding one in scope by
type stays, as elaboration sugar for values of any `Fungible` type. With
that, the core has places, moves, calls and terms, and nothing called a
permission. Charters, assets and deeds become a module of `std`.

## What a program looks like

Today:

```
perm Alive(k: Lifetime);                         // ch10
pub perm Deed<C: Charter>(asset: Asset<C>, stake: C);
perm PointsTo<T>(id: CellId, a: Addr, frac: Frac) {
    value: Snap<T>,
    deed: Deed<Heap>(cell_asset(id), cell(a, frac, value)),
}
fn get(self) -> (x: T) needs(&Alive(k)) gives(@(x === self))
```

Proposed:

```
#[derive(Phantom, !Discard)]
pub struct Alive<k: Lifetime> { _seal: () }     // private field: only std::lifetime builds one

#[derive(Phantom)]
pub struct Deed<C: Charter, asset: Asset<C>, stake: C> { _seal: () }

#[derive(Phantom, !Discard)]
pub struct PointsTo<T, p: Ptr<T>, frac: Frac> {   // fields private
    value: Snap<T>,                              // logical field: the state
    a: Asset<Heap>, at: @(a === cell_asset(p)),
    s: Heap,        st: @(s === cell(p, frac, value)),
    deed: Deed<Heap, a, s>,
}

#[derive(Phantom)]
pub struct Abort { _seal: () }                   // a root: std builds it once, at entry

fn get(self) -> (x: T) needs(&Alive<k>) gives(@(x === self))   // unchanged
```

`needs`, `gives`, `#` arguments and lookup by type read exactly as they do
now. The visible changes are the declaration keyword, `Alive(k)` becoming
`Alive<k>`, and a private field where a type has nothing else to keep private (D4).

## Where this departs from the earlier sketch

The earlier sketch in the project chat moved indices into fields plus
contracts (`own.life === k`). I recommend against that (D1):

- Two values of `Alive { life }` can exist at once with different `life`s, so
  `Alive` stops being `Fungible`. Lookup by type then cannot be sound for
  it, and every `needs(&Alive(k))` (ch10 has one on every reference
  operation) becomes an explicit argument.
- Every match that is a type comparison today becomes a proof obligation
  for search. That is the compile-time cost the project ranks highest.
- Logical generic parameters on structs already exist (`Ref<k, T>`,
  `Vec<a, T>`), and the core already writes `S<T..; t..>`. Using them for
  permissions removes the index concept without adding anything.

State that may change through `&mut` stays a field, as `perm.state` already
says. So "indices become fields" is right for state and wrong for identity.

## Nikhil's five points

These were inputs to weigh, so here is where the proposal agrees and where
it does not.

1. **`needs`/`gives` take any zero-sized, non-logical, `Fungible` type.**
   Agreed, with two adjustments. Proofs (`@P`) stay as entries, because
   they are how a contract states preconditions, and search, not lookup,
   discharges them. And "erases to nothing" is the marker trait `Phantom`
   (D18), with `Fungible: Phantom` (D3, decided). A logical type may be
   `Fungible`, so "non-logical" is not part of the rule. Logical values were never entries
   (`fn.contract.only`), so "excluding logical data" already holds.
2. **`using` knows only `Scope` (enter/exit), nothing about perms or
   lending.** Agreed for the language and elaboration: lending is just
   `std`'s `Lending` scope. The core still needs one rule, because lending a
   place that you hold only by `&` is sound only if the scope's token is
   given back before the hold ends. That rule (`core.check.enter.pinned`)
   already says nothing about what the token is; under this proposal it is
   stated over a local, with no permission context (D8).
3. **Core does not know about perms.** Agreed. The core loses its permission
   context, its permission types, `take`, `put`, steps, held entries, deed
   bindings, root types and the `abort` operand. It gains or keeps four
   general mechanisms instead (below), each of which also serves non-
   permission code.
4. **The resource algebra is a trait, and Core should not know it.**
   Agreed. `Charter`, `Asset` and `Deed` become a plain `std::perm` module.
   `core.check.bound` drops its `Asset`, `Charter` and `deed.*` entries
   (`List` stays, since it is not about permissions).
5. **Do we still need trusted deed construction?** Yes, but only for what
   the core cannot check. Create (a fresh asset), Validate and Validate-two
   (facts that follow only from the global ledger), and Split, Join and
   Update (which preserve the ledger only by the charter laws) stay trusted,
   bodyless erased functions in `std::perm`. `Deed::cast` goes, because a
   general transport rule replaces it (D5). The core no longer knows which
   functions these are. Sealing is what makes them the only source of
   deeds.

## The general mechanisms this needs

| | Mechanism | Also used by | Status today |
|---|---|---|---|
| G1 | **Sealed types.** A struct can be built, destructed or opened for a move of a field only in its own module. The core checks it, so serialized Core gets the same guarantee. | Every type with an invariant (`Vec`'s length, `Asset`'s key) | Frontend privacy only. The core has `core.check.reserved` for prelude types, and audit CORE-14 found that any function may `destruct` any struct. |
| G2 | **Transport by equality.** A value of `S<.., a, ..>` may be used as `S<.., b, ..>` given a proof `a === b` for each differing logical argument. It erases to nothing. | `Ref<k, T>`, `[T; n]` against `[T; m]` (RFC 0058), any type with logical arguments | Per-type: `Deed::cast` (trusted), `perm.index-eq`, equalities at `pack` |
| G3 | **Zero-sized values erase.** A value whose type has no runtime representation is removed by erasure, including generic values bounded `Fungible`. | `()`, marker structs, phantom types | Permissions are erased because they are logical, not because of their size |
| G4 | **Erased functions.** A function marked `#[attr(Erase)]` whose parameters and result all erase, with no loops, no abort and an acyclic call graph, is checked as a body and removed at run time. Only marked functions are erased; the compiler verifies the mark (conservatively at first) and rejects a function that fails it. An unmarked function with zero-sized inputs is an ordinary function, since it may have side effects. This is how permissions are manipulated outside trusted code. | Any ghost manipulation of zero-sized values | Exists in Lean (`fn.erase`, RFC 0023), not yet in ch13 (audit CORE-4) |
| G5 | **`Remains<T>` (today `Held<T>`) = the linear parts of `T`, computed structurally** (Nikhil agreed 2026-12-16, and chose the name `Remains`). Principle: `Discard` means losing it is fine, so only linear parts are kept. If `T` is declared `!Discard`, `Remains<T>` is a linear token for `T` itself, taken apart only in `T`'s module. Otherwise it is the `Remains` of each field that contains something linear; data and discardable parts are dropped. If nothing in `T` is linear, it is `()` and `abandon` just forgets the value. A type parameter's `Remains` is abstract until known, as `ModelOf<T>` is. It is a `Phantom` runtime type (D11). A resource someone must get back, such as an arena's blocks, is declared `!Discard`. | `abandon`, `Dissolve`, zero-cost arena release | Defined over "permission fields" |

G4 needs termination. A diverging erased function would erase to "returns"
and so forge whatever it gives. The current rule (no loops, acyclic calls)
gives that; recursion with `#[decreases]` is a later extension.

**G4 stated as one rule (after Codex's review).** A function marked
`#[attr(Erase)]` is accepted only if: (1) every parameter and its result are
`Phantom` or logical; (2) it terminates (no loops, no cycle among erased
calls); (3) it calls only functions marked `#[attr(Erase)]`, either verified
by this rule or trusted and listed as erasable in TRUST.md, and a trait
member only where the trait declares that member erased, so every
implementation is verified at the `impl` and dispatch stays sound in
generic code; (4) it runs no destructor: it drops no value whose type
implements `Drop` or whose type is a parameter not known to be plain;
(5) it does not abort, enter a scope, or touch a `static`; (6) its body
meets every ownership and borrowing rule a body does. Zero runtime
representation does not imply zero runtime behaviour, so (3) and (4) are
what make deletion unobservable.

**G2 and identity.** Transport needs a kernel proof that the logical
arguments are equal as terms of their types. For `PointsTo<T, p, f>` that
is equality of logical pointers, which includes the cell identity; equal
byte addresses never suffice (`mem.cell.identity`).


## Inventory: every permission-specific rule, and what replaces it

Paths are on PR #242's branch (`codex/incremental-pipeline`) unless they say
otherwise.

### Specification

| Rule or feature | Replacement |
|---|---|
| `perm.value`: a permission is a logical value | A permission is a runtime value of a zero-sized, non-`Copy` struct. Logic sees its snapshot, which grants nothing (`types.logical.snapshot.perm`, unchanged). |
| `perm.record`, `perm Name(i) {..}` syntax | Deleted. `struct Name<i: T> {..}`; the `perm` keyword goes (D12). |
| `perm.fields` | Deleted as a rule: a zero-sized struct is a field like any other. A `Logical` struct can no longer hold one (D11). |
| `perm.find`, `fn.contract.find*` | Unchanged in substance. The candidate set is "values of a `Fungible` type in scope", not "permissions". |
| `perm.index-eq` and `Deed::cast` | G2. |
| `perm.charter`, `perm.asset`, `perm.deed`, `perm.invariant`, `perm.rules*` | Move to `std::perm`'s documentation, and to TRUST.md as the contract of its trusted functions. Not language rules. |
| `perm.state`, `perm.state.why` | Kept as library guidance: identity as generic parameters, state as fields. |
| `perm.tuple`, `perm.tuple.mut` | A tuple of zero-sized values is an ordinary tuple. Finding `&(A, B)` from separate `A` and `B` lends a tuple of places, which the core already has (`shrs`/`muts`, RFC 0024). |
| `perm.lookup.normalize` | Kept; it is about associated types in lookup. |
| `perm.linear` | Deleted: `!Discard` on any type. |
| `perm.fungible`, `perm.fungible.same.kind` | `Fungible` means two things (D3): the type erases to nothing at run time, and any two values of it that exist together have the same snapshot. It loses its `Logical` supertrait, so it covers logical types (proofs, and any logical type with an implementation) and zero-sized runtime types alike. `same` becomes an erased function, so it is never a "permission step" (D10). |
| `perm.fungible.builtin` | Deleted. `std` writes `impl Fungible` for `Deed`, the roots and tuples. A proof type stays built in, since it has one value. |
| `perm.root`, `fn.entry.roots`, `trust.import.roots*` | Roots are sealed zero-sized structs in `std`. The entry grant is `std`'s `start` language item building them. The rule against giving roots generalizes to sealed types (D7). |
| `core.entry.held`, `held T` (RFC 0071) | Deleted. A generic entry is a parameter of type `T` in its mode. There is nothing to classify after substitution. |
| `types.logical`: `()` is both logical and runtime | `()` is a zero-sized runtime type, and its model is the logical type `Unit` (the name `types.logical.model.structural` already uses; Nikhil asked for a named logical analog of `()` on 2026-12-16, and `Unit` is the proposed name), as every runtime type has a model. Only the statement that the two are one type goes, so no rule has to ask which world a `()` entry is in. |
| `core.syntax.types`: `K<T..>(t..)`, root types | Deleted. Ordinary `S<T..; t..>`. |
| `core.syntax.terms`: "a term never has a permission type" | Holds by construction: terms range over logical types, and no logical type contains a permission. |
| `core.syntax.steps`, `step`, `core.check.step` | Deleted. Lean has already replaced steps by erased functions (CORE-4); G4 is that. |
| `core.syntax.places`: permission arguments `k`, `&k`, `&mut k`, `&p` | Deleted. Ordinary arguments. |
| `take`, `put`, `core.check.take`, `core.check.put` | Deleted. Moves between places are `move` and `:=`. |
| `core.check.construct`, `core.check.pack` (the permission parts) | The general rules for dependent fields stay. "A struct containing permissions" loses its special wording. |
| `core.check.call`: permission arguments | Deleted. A `&mut` argument keeps its type (D9, removes CORE-9). |
| `core.ctx.own`: four homes | Reduced to the general rule: a non-`Copy` value is in exactly one place, cell or `static mut`. |
| `core.ctx.own.cell` | Kept as the contract of the memory primitives, with "permission" read as "zero-sized value". |
| `core.check.abort` | Deleted from the core. `abort` is a trusted `std` function, `fn abort(_: &Abort) -> !`, mapped to the trap by language item (D7). |
| `core.check.enter.pinned` | Restated over a local (D8). |
| `core.check.bound` (Asset, Charter, deed rules), `core.check.reserved` (Asset) | `Asset` is sealed (G1). The deed rules are ordinary trusted declarations. Only `List` stays bound. |
| `core.ghost`, `core.ghost.homes`, `core.ghost.heap` | The core's soundness keeps `core.ghost.linear`: no non-`Copy` value is duplicated. The ledger moves to TRUST.md as the model of `std::perm`'s trusted functions. |
| `core.sound.kernel`: "Permission steps are checked by `core.check.step`" | Deleted. |
| `ops.using.deed` | The token is an ordinary value that `exit` consumes. |
| `life.types`, `mem.deeds` | Declarations rewritten as sealed structs. No rule changes. |

### Lean (`lean/Proverb/CoreSpec`)

Deleted: `LT.perm`, `KTy.root`, `KTy.held`, `RootPerm`, `LArg.perm` and
`LArg.place`, `Stmt.take`, `Stmt.put`, `Stmt.anyHold`, `Stmt.abort`'s operand,
`NeedsParam.perm` and `.after`, `FnSig.held`, `State.perms` with `PermVar`,
`removePerm`, `setPerm`, `permHeld`, `permsApart`, `PermsApart`, `lentPerms`,
`K.isPerm`, `K.permSnap`, `Kernel.PermRecord`, the permission parameters of
joins and loops, the root clause of `ErasedSig`, and `Deeds.lean`'s binding
(it becomes a test of `std::perm`'s signatures). `isCopyF` and `isPlainF` lose
their logical cases, which closes audit A2/CORE-2. Added: G1 (a module on
each struct declaration and on each function) and G2.

### Rust core (`compiler/crates/core`)

`chapter13/` changes as Lean does. The legacy checker (`deed_steps.rs`,
`deed_steps/records.rs`, `check.rs`, `syntax.rs`'s `DeedStep`,
`PermissionRecordLayout`, `DeedContract`, `GenericPermissionDecl`) is
already on its way out with PR #242 and is not ported.

### Typer (`compiler/crates/types`)

- Perm declarations with index lists (`items.rs`) become structs with logical
  generic parameters, which it already handles.
- Index comparison at assignments, `#` arguments and returns emits G2
  obligations instead of permission-only equalities.
- `require_fungible` (M1-304) stays and adds the zero-size check.
- Lookup by type stays, over `Fungible` values.

### Elaboration (`compiler/crates/elab`)

- `logic/charter.rs`, `logic/charter/record.rs`, `logic/charter/runtime_body.rs`,
  `from_typed/steps.rs`: the deed-specific lowering goes. Calls of the deed
  functions are ordinary calls of trusted erased functions.
- Record flattening (M1-303) goes: a record is a struct value in a place.
  The dependent snapshot products of M1-305 are still needed, for proof
  fields and dependent fields in general.
- Permissions at joins and loop exits (the "kept perms" threading, CORE-5)
  become the general rule for places that are whole at a jump.
- `using` lowers to `Scope::enter`/`exit` plus a hold. It already knows
  nothing else.

### Erasure (`compiler/crates/erase`)

- Removing permissions becomes removing zero-sized values (G3). Dictionary
  code that skips permission entries (`dictionary.rs`) skips `Fungible`
  entries instead.

### `std`

- `std/perm/perm.prvb`: `perm Deed` becomes a sealed struct, the language
  items `deed.*` and `deed.cast` go, and `Fungible` drops `Logical`.
- `std/lifetime/lifetime.prvb`: `perm Alive(k)` becomes `Alive<k>`.
- Roots, `start` and `abort` move into `std` (D7).
- Memory permissions (spec only today) are written as sealed structs when
  `std::mem` is built.

## Ergonomics of indexed permissions

Nikhil asked (2026-12-16) to keep lifetimes in mind, for example a `needs`
entry written as a proposition `@alive(k)`, and to do the same for the other
common indexed permissions. Usage on PR #242: 26 files mention `Alive`, and
most entries are `needs(&Alive(k))` (16 of 27); memory permissions appear in
17 files, almost always as `PointsTo<T>(p.addr, f)` or a range from
`buf.addr`; `&Deed` and `&mut Deed` appear 48 times, mostly inside library
records.

**Why `Alive` cannot be a proposition.** A proposition, once known, stays
true and can be copied into any later fact. `Alive<k>` is true only until
`End` consumes it, which is what makes a reference unusable after the
lifetime ends. If `alive(k)` were a fact, this would be accepted:

```
let (r, lent) = lend(b);             // r: Ref<k, u8>, alive(k) known
let dead = end(k);                   // the lifetime ends; alive(k) is still a known fact
free(reclaim(lent, dead));           // the owner takes the box back and frees it
let x = r.get();                     // needs @alive(k): still provable. Use after free.
```

So `alive` has to be something that is used up, which is what a permission
is. A *borrowed* permission in `needs` already behaves like a precondition
for the length of the call: it is found by type, nothing is passed at run
time, and the caller keeps it. What can be made lighter is the spelling.

**What the struct design already gives.** `needs(&Alive<k>)` is the same
length as today, and with D1(a) it stays a type match. The fields-and-
contracts alternative would have made it `needs(a: &Alive) requires(a.life
=== k)`, which is worse.

**Memory permissions lose their hidden indices.** Today `PointsTo<T>(a,
frac)` hides a third index, the cell's identity, which "is inferred from the
pointer". With generic parameters, index the permission by the logical
pointer itself, which already carries its address and identity:

```
sealed struct PointsTo<T, p: Ptr<T>, frac: Frac> { value: Snap<T>, deed: .. }
sealed struct Range<T, base: Ptr<T>, lo: Nat, hi: Nat, frac: Frac> { values: Seq<Snap<T>>, deed: .. }

fn read(p: Ptr<u32>) -> (x: u32) needs(c: &PointsTo<u32, p, 1/2>) gives(@(x === c.value))
```

Nothing is implicit, and two cells at equal addresses still differ, because
the pointers differ. The same applies to `Uninit`, `UninitRange` and
`UninitCells`.

**Library records name their deed by what they are about.** `&Deed<C, a,
s>` is rarely written by users: `Budget`, `Right` and the arena examples
wrap a deed in their own sealed struct indexed by what users talk about (a
pool, a seat). That pattern stays and needs nothing new.

**Optional sugar for the lifetime case (D15).** If `needs(&Alive<k>)` is
still too heavy in practice, one elaboration-only rule would cover it: a
bound on a lifetime parameter, `fn get<k: Lifetime + live>(r: Ref<k, T>)`,
meaning exactly `needs(&Alive<k>)`. It reads like the proposition you had in
mind, it is sound because it is a borrowed permission for the call, and the
core never sees it. I recommend waiting: it is a second spelling of one
thing, and `std` writes most of these entries, not users.

## Decisions

Each has a recommendation. They can be settled in one pass. D1, D2 and D4
are the load-bearing ones; the rest follow from them.

| # | Question | Options | Recommendation |
|---|---|---|---|
| D1 | Where does a permission's identity (address, lifetime, asset, stake) live? | (a) logical generic parameters, `Alive<k>`; (b) logical fields plus contract facts, `own.life === k` | **(a).** It keeps lookup by type and `Fungible` sound and adds no search work. State stays in fields. |
| D2 | What is a permission in the core? | (a) a zero-sized runtime value in a place; (b) a linear logical value in `L`, as today, minus the permission kinds | **(a).** One ownership mechanism (places) instead of two (places and `L`). Deletes `take`, `put`, permission arguments, permission join parameters and CORE-5's implicit loss. |
| D3 | How is "may be a `needs`/`gives` entry" stated? | (a) `Fungible`, whose impls must erase to nothing; (b) separate `Zst` marker plus `Fungible`; (c) any zero-sized type, `Fungible` only for lookup | **Decided (Nikhil, 2026-12-16): (a).** `Fungible` = erases to nothing at run time, and two values of the type are necessarily the same. Logical types may be `Fungible` (proofs built in; others by implementation); runtime types must be zero-sized. Erasure reads "bounded `Fungible`" as "erases" for generic entries. |
| D4 | What makes a permission unforgeable? | (a) sealing checked in the core (G1), spelled `sealed struct` or by private fields; (b) privacy in the frontend only | **Decided (Nikhil, 2026-12-16): (a), spelled by private fields.** A struct with any private field is built, destructed and has fields moved out only in its module. A type with nothing else to hold uses a private zero-sized field, `_seal: ()`. Core-level, it also closes CORE-14 and replaces `core.check.reserved`. |
| D5 | What replaces `Deed::cast` and `perm.index-eq`? | (a) one transport rule in the core for any type's logical arguments (G2); (b) a trusted cast per type | **Decided (Nikhil, 2026-12-16): (a).** It deletes a trusted function and serves const generics too. `Deed::cast` stays in M1 until the build replaces it. |
| D6 | Which deed functions stay trusted? | (a) Create, Split, Join, Validate, Validate-two, Update, as bodyless erased functions; (b) also try checked bodies for Split/Join/Update inside the sealed module | **(a).** A body would only rebuild the sealed struct; what needs trusting is the ledger, which no body shows. Trusted count goes from 7 to 6. |
| D7 | Roots and `abort` | (a) `Abort`, `Heap`, `Globals` are sealed zero-sized `std` structs; `std`'s `start` builds them for `main`; `abort` is a trusted `std` function needing `&Abort`; the core has no `abort` statement; the "no trusted function gives a root" rule applies to every sealed type of another module | **(a).** No root is known to the core or the typer. |
| D8 | `using` in the core | (a) keep `enter` and the pin rule, stated over a local: the value `enter` returns is passed by value only to the matching `exit`, before the hold ends; (b) a signature mark ("this result is tethered to that `&` argument") so the core forgets `Scope`; (c) scopes as closures, with no core rule | **(a).** It is the smallest rule that keeps shared lending sound. (b) is cleaner on paper but adds a signature feature with one user. (c) costs non-local exits and inlining. |
| D9 | `&mut` coming back at another type (RFC 0023 E6, CORE-9) | (a) withdrawn: a `&mut` argument keeps its type, and an operation that changes a generic argument takes the value and returns it; (b) keep it | **Decided (Nikhil, 2026-12-16): (a).** No source program uses it today. It is only needed because indices changed under `&mut`. State that changes is a field. |
| D10 | Code that manipulates permissions | (a) erased functions (G4) only; logic functions never take permissions; `Fungible::same` becomes an erased function; (b) also allow `logic fn` to take zero-sized values linearly | **(a).** Keeps the logic pure and duplicable, so the kernel never sees linearity. Inductive ghost code (recursion over a logical `n`) waits for `#[decreases]` on erased functions, which is no worse than today. |
| D11 | Can a `Logical` type contain a permission? | (a) no; a struct that holds one is an ordinary (erased) struct; logical trait values over permissions become ordinary trait values; (b) yes | **Decided (Nikhil, 2026-12-16): (a).** The 18 `#[derive(Logical)]` deed wrappers drop `Logical`; no program matches on a held perm in logic or uses a logical trait value over one. A logical value is copyable data. Holding a resource is what runtime values do. |
| D12 | Syntax | (a) drop `perm`; declarations are `struct` with logical generics; types are written `Alive<k>`; (b) keep `perm` as sugar for `#[derive(!Discard)] sealed struct` | **(a).** One form. (b) would bring the category back in name. |
| D13 | Borrowed permissions stored long-term (`Ref<k, Alive<j>>` in a struct) cost a pointer, as `&()` does in Rust | (a) accept, and pass zero-sized values by value or through `needs` where it matters; (b) make references to zero-sized types zero-sized | **(a)** for now. Nothing in `std` on PR #242 stores one. |
| D14 | Order of work | (a) RFC (needs a number), then a small Lean prototype of five cases (an `Alive<k>` borrowed, consumed, then refused; two `Budget`s with different balances; a fractional `PointsTo` over a cell that owns a resource; an attempt to make a `Deed`; an erased function over a type with an effectful `Drop`), then Lean in full, then Rust, starting after M1 lands; (b) fold into M1 | **(a).** The prototype comes from Codex's review. M1 is mid-flight on the current representation. M1-303 flattening and M1-302 cast are throwaway under this design, so nothing new should build on them. |
| D15 | Lighter spelling for borrowed `Alive` | (a) none: `needs(&Alive<k>)`; (b) a bound `k: Lifetime + live` as sugar for it, in elaboration only; (c) a proposition `@alive(k)` | **(a)** for now, (b) if it proves common in user code. (c) is unsound (see "Ergonomics"). |
| D16 | Memory permissions' hidden cell identity | (a) index by the logical pointer, `PointsTo<T, p, frac>`; (b) keep `(addr, frac)` with the identity inferred | **(a).** Nothing hidden, nothing inferred, and the address is `p.addr` where needed. |
| D17 | Spelling of the erased mark | (a) keep the attribute `#[attr(Erase)]`; (b) a qualifier `erased fn` | **Decided (Nikhil, 2026-12-16): (a).** A marked function compiles only if it is verified to have no run-time effect, so erasing it changes nothing a caller can observe. The mark must still appear in module specs (RFC 0051), because an erased body may call only erased or trusted functions. |
| D18 | A checked marker for "has no runtime representation" | (a) a marker trait in `std::marker`, opt-in by derive, checked structurally (every field logical or itself marked), with `Fungible` as a subtrait; logical types and proofs have it without a derive; (b) a compiler-computed property with no name | **Decided (Nikhil, 2026-12-16): (a), named `Phantom`.** `#[derive(Phantom)]`, `trait Fungible: Phantom`, `S: Phantom` in generic code. Opt-in makes the guarantee part of the type's contract, so adding a runtime field later is a compile error. A `Phantom` type may still implement `Drop` with side effects, so an erased function may not drop a value whose type implements `Drop`. Names considered: `Erased`, `Ghost` (both overclaim, given `Drop`), `ZeroSized` (clunky), `Zero` (clashes with numeric `Zero`), `Dataless`, `Zst`. |
| D19 | Who may make a `Deed` (or `Alive`, or a root)? Private fields stop clients, but any checked function in `std::perm` could still write `Deed { _seal: () }` (Codex's review) | (a) trusted types with no constructor; (b) treat each defining module as trusted and document it | **Decided (Nikhil, 2026-12-16): (b) for now.** The defining modules (`std::perm`, `std::lifetime`, `std::mem`, the roots' module) are part of the trusted base, recorded in TRUST.md. A real fix is filed as [deed-forging-in-defining-module](deed-forging-in-defining-module.md). |

## Costs and risks

- **Migration of sources is small.** Across the repository, 18 `.prvb`
  files declare a `perm` (two in `std`: `Deed`, `Alive`) and 63 mention
  `Deed`, `Deed::cast` or `Alive`. The 241 files with `needs(` keep their
  contracts and change only `X(i)` type spellings. This is mechanical.
- **The compiler change deletes a lot, but it is not mostly deletion.**
  Sealing, transport, the `Phantom` check, the erasure rule, `Held` over
  `Phantom` parts and trusted types are real foundational work in both
  kernels (Codex's review). It touches every layer:
  Lean CoreSpec (the list above), `chapter13`, the typer's index handling,
  elaboration's charter code and erasure. Litmus Core programs that use
  `take`/`put`/steps are regenerated from the model.
- **New work:** G1 in Lean and Rust (a module on each declaration, checked at
  construct, destruct and field moves), G2 in both kernels, and the zero-size
  check on `impl Fungible`.
- **Compile time:** lookup is still by type, and permissions are now tracked
  as places rather than as `L` entries. I expect a wash; it should be
  measured on the std check once built.
- **Run time:** none. Zero-sized values are removed as permissions are now.
- **Soundness argument:** the core's theorem gets simpler (no ledger), and
  TRUST.md gains the ledger as the model that `std::perm`'s six trusted
  functions must satisfy. That is where it belongs, since only they touch it.

## Log

### 2026-12-16
Written at Nikhil's request ("move perms into structs that removes all these
and other special cases"), from main 9c9c8af and PR #242 at 2dbde716, the
consistency audit (PR #256) and the project's decision history.

### 2026-12-16, after Codex's review
Added G5 (`Held<T>` over `Phantom` parts), D19 (trusted types for `Deed`,
`Alive` and roots), one consolidated rule for G4, the identity note on G2,
the five-case Lean prototype in D14, and a less optimistic cost estimate.
D3 is kept as decided: RFC 0003 (accepted) already makes a stateful
permission such as `Budget` an ordinary parameter (its revision of
`perm.state.choose`), so requiring `Fungible` for entries loses nothing
that rule had not already moved.

Nikhil kept D3 (2026-12-16) and chose D19 (b), with the forging gap filed as its own issue.

### 2026-12-16, accepted
Nikhil accepted the design as RFC 0080 (`design/rfcs/0080-permissions-as-structs.md`). Decisions not taken one by one were accepted as recommended. `Held<T>` is renamed `Remains<T>`.

### 2026-12-16 16:21Z, D3 revised
Nikhil revised D3: `Fungible` means only that coexisting values are equal and no longer implies `Phantom`; `needs`/`gives` entries are appended to the parameter and result lists as ordinary ones and erased by type.

### 2026-12-17, amendments from the M1 corpus conversion
D20 (indices stay variables, bound with equality proofs; `types.param.logical` loses only its opaque-type clause) and D21 (no partial type-argument lists; `Deed::create(..)` fully inferred), decided by Nikhil 17:01Z and 17:02Z.
D22 (logic fn signatures logical-only, typed receivers, `Fungible` drops `Logical`, `same` over snapshots of every value), decided by Nikhil 17:08Z-17:15Z.
D23 (P0230 reworded for runtime calls from logic; P0322 programs become P0310), decided by Nikhil 17:58Z.
