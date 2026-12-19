# A sequential machine model, Corps, and the Heap

- **Kind:** decision
- **Status:** open
- **Blocks:** the first memory slice (RFC 0082's phase 1), and through it `Box` and `Vec`
- **Rules:** `mach.model`, `mach.value`, `corp.trait`, `place.trait`, `ptr.via`, `heap.grant`, `env.birth`, `mem.deeds`, `mem.trusted`, `perm.root`

RFC 0082 was accepted on 2026-12-19. Q4 remains open.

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

- **Q1. Spelling of the `Place` and `Corp` obligations.** Decided 2026-12-18 20:38Z (card, D165): the recommendation. Was recommended: logic
  members returning proofs (`load_ok`, `store_ok`, `books_empty`, ...), as
  in the RFC. Alternative: contracts on hidden runtime members. Blocks
  step 1c.
- **Q2. How an implementation's stake is bounded.** Decided 2026-12-18 20:39Z (card, D166): the recommendation. Was recommended: `stakes<C>`,
  computed by the compiler from the Shares the type owns, never looking
  inside a `Snap`, logical or proof field. Alternative: `Place` names one
  field that holds the Share. Blocks step 1c.
- **Q3. Naming the allocator.** Decided 2026-12-18 21:25Z (card, D168): the recommendation. Was recommended: Heap's allocation takes an
  `Allocator` (chapter 9's trait) and a language item names the default, as
  Rust's `#[global_allocator]`, defaulting to the system allocator. Blocks
  step 1e.
- **Q4. The range permission for `Vec`.** Recommended: `Grants<T, a, n, f>`
  with state `Seq<Snap<Slot<T>>>`, split and joined by index. Blocks step 1h.
- **Q5. What a Corp's Shares are.** Decided 2026-12-18 20:38Z (card, D164): the recommendation. Was recommended: RFC 0080's `Share` at one
  reserved asset per Corp (`corp_asset<C>()`), where `create` never lands
  and `update` is replaced by a books-preserving `exchange`. Shares stay
  affine (RFC 0080 D25), so books must hold when part of the stake is
  dropped (`books_drop`); a Corp that needs its stakes back wraps them in a
  `!Discard` permission, as `Grant` does. Alternative: a separate sealed
  `foundation` type, which could be linear, but adds a second family of
  split/join rules. Blocks step 1c.
- **Q6. The root `Heap` and the Heap Corp as one type.** Decided 2026-12-18 21:26Z (card, D169): the recommendation. Was recommended: yes;
  the root already means "may obtain a block from the system allocator".
  Alternative: keep the root and name the Corp differently. Blocks step 1f.

- **Q7. Order of assignment.** Decided 2026-12-18 08:34Z (card in the
  project thread): every assignment installs the new value, then drops the
  old one, locals included (`mach.assign`). Chosen over replace-then-drop
  for borrowed places only (recommended) and drop-then-store everywhere.

## Log

### 2026-12-18, project thread "Brainstorm storage protocols for the resource algebra"

Raised with RFC 0082 after the owner's decisions L1 to L9 and the RFC
number. The owner asked that the RFC carry the implementation plan, with
Heap first, transmute second and threads third.

An adversarial review in a fresh session (2026-12-18) found 22 issues, 9
high: a Corp's books could see other Corps' blocks; Share creation and the
start of the books were unstated; `held` counted Shares inside snapshots;
the birth check looked only at the outer type; Heap's facts were not
provable outside `std::heap`; `halves`/`whole` had no contracts; `1/2` was
an expression index; allocation needed a retyping deferred to phase 2; and
`alloc` dropped chapter 9's allocator shape. The RFC was revised for all of
them; Q5 and Q6 are new.

Codex reviewed `c03c139` (2026-12-18, relayed by the owner) and found four
more soundness holes and one conflict: books did not imply charter
validity; `PlaceMut::set` could change unrelated state; the round-trip law
ignored logical fields; the birth rule rejected the Heap's own allocator
binding (`Share` is declared in `foundation`); and dropping an affine Share
broke the books. Answered by `books_valid`, `set_frame`, a ghost part in
`decode`, Corp-module authority for Shares, and `books_drop`.

Codex's second review (`479ef15`) found three more: halving a Grant whose
cell holds another Grant counted the inner Shares twice; a load's ghost
part came from the claimant's snapshot; and `frame` left Grant's dependent
stake field visible, so Heap's own `set_frame` failed. Answered by a ghost
record in the machine model (a stored value's logical part lives in memory,
erased, counted once), `stakes` no longer looking into cells, and `frame`
hiding each Corp permission whole.

Codex's third review (`f4c3833`) found: `frame` hid a whole permission,
including a runtime field beside a direct Share; ghost records keyed by
physical address could not tell zero-sized cells apart; and `take`'s
transfer out of the ghost record was unspecified. Answered: `frame` hides
only the Share and its struct's logical and proof fields; addresses keep
chapter 9's cell identity and key the records; the machine has `load`
(copy, record kept), `take` (move, record cleared) and `store` (needs an
empty record).

Codex's fourth review (`4463c94`) found that `reads`/`writes` still spoke
of a plain load and store: a write into a full cell needs a replace, and a
borrow of a value holding a Grant must not count as a copy. It also found
that a location with a cell identity conflicted with chapter 9's `Addr`.
Answered: `reads` uses the logical `observe`, `writes` the derived
`replace`; `Addr` keeps chapter 9's meaning and `Loc` pairs it with the
cell identity.

Codex's fifth review (`5de2cc4`) found that assignment's drop order was
stated two ways and that `replace` cannot always lower to one store.
Answered: assignment through a `via_mut` place replaces, then drops the old
value (as `values.element.move` does for elements, so the books hold while
the destructor runs); `replace` lowers to the loads and stores it needs.
Codex suggests the first Lean proof replace a heap value that holds a
Grant and has a destructor.

Codex's later reviews (sixth to ninth, `b02f7e7` to `c462fd06`, with the
Lean model on PR 272) led to `mach.assign` for every assignment (D160),
`Place::value` taking a proof of `ready`, the two-layer split (D162),
typed bulk operations counted in elements (D161), writes that overwrite
copyable records (D163), and `Step.lowers` with result agreement. The
ninth review approves the two layers and the Lean milestone; its two
wording fixes (a copy never duplicates a Share or a linear resource;
`store` overwrites copyable records only) are in.

### 2026-12-19
The owner accepted RFC 0082 (06:09Z). Q4, the range permission for `Vec`,
remains open, so this issue stays open for it.
