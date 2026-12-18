# A sequential machine model, Corps, and the Heap

- **Kind:** decision
- **Status:** open
- **Blocks:** the first memory slice (RFC 0082's phase 1), and through it `Box` and `Vec`
- **Rules:** `mach.model`, `mach.value`, `corp.trait`, `place.trait`, `ptr.via`, `heap.grant`, `env.birth`, `mem.deeds`, `mem.trusted`

## Question

Accept [RFC 0082](../design/rfcs/0082-machine-model.md): memory described
by a machine model in a `foundation` crate, Corps that own blocks of it and
prove each access against their own books, and std's `Heap` as an ordinary
Corp whose cell permission is `Grant<T, a, f>`, used only through
`p.via(&g)` and `p.via_mut(&mut g)`.

## Decided in the thread (2026-12-16 to 2026-12-18)

Recorded as L1 to L9 in `spikes/storage-protocols/MIGRATION.md` (PR #260):
a separate crate `foundation` (L1); RFC 0080's build renames `Deed` to
`Share` (L2); RFC 0061 is superseded and there is no `PointsTo` (L3); the
weak-memory link theorem is in the Lean work (L4); `Slot<T> { Uninit,
Init(T) }` and one cell permission `Grant<T, a, f>` with `slot:
Snap<Slot<T>>`, and the memset operation is `write_bytes` (L5); fractions
stay in Heap with `Ref`/`RefMut` on top (L6); libc `malloc` with a
pluggable allocator (L7); whole-`T` loads and stores with opaque layout
(L8); pointer access only through `via`/`via_mut`, no `*` on `Ptr` (L9).
Order: up to Heap first, then transmute, then threads.

## Open

- **M1. Spelling of `Place`'s obligations.** Recommended: the logic
  members `load_ok` and `store_ok` returning proofs, as in the RFC.
  Alternative: contracts on hidden runtime members. Blocks step 1c.
- **M2. How an implementation's stake is bounded.** Recommended: `held`,
  computed by the compiler from the Shares among the type's fields, like
  `Remains<T>`. Alternative: `Place` names one field that holds the Share.
  Blocks step 1c.
- **M3. Naming the allocator.** Recommended: a language item on a static
  `Allocator` value, as Rust's `#[global_allocator]`, defaulting to the
  system allocator. Blocks step 1e.
- **M4. The range permission for `Vec`.** Recommended: `Grants<T, a, n, f>`
  with state `Seq<Snap<Slot<T>>>`, split and joined by index. Blocks `Vec`
  only.

## Log

### 2026-12-18, project thread "Brainstorm storage protocols for the resource algebra"

Raised with RFC 0082 after the owner's decisions L1 to L9 and the RFC
number. The owner asked that the RFC carry the implementation plan, with
Heap first, transmute second and threads third.
