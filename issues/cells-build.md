# Build cells, and store `Atomic` and `Mutex` in place

- **Kind:** task
- **Status:** open
- **Rules:** `cell.primitive`, `cell.id`, `cell.right`, `cell.right.shared`, `cell.right.step`, `cell.right.frozen`,
  `cell.holds`, `cell.bytes`, `std.cell.atomic`, `std.cell.local`, `std.cell.lock`

## Goal

[RFC 0217](../design/rfcs/0217-cells.md), accepted 2026-12-31. [Chapter 217](../spec/217-proposed-cells.md) has the rules.

## Steps

1. The Lean model, then the core: `PrimitiveCell<T>`, its id, `Right`, and which types hold a cell.
2. Erasure and the backends: `&` to a type with a cell is an address, without `readonly`, `noalias` and
   `dereferenceable`. An enum around a cell keeps its tag outside of it.
3. `AtomicRight`, `LocalRight`, `FrozenRight` and the steps. `Atomic<T>` and `Cell<T>` on top of them.
4. `Mutex<T>` in its new form, before the present one is merged. Then statics, `LocalMutex<T>` and `Once<T>`.

## Rules of other chapters

The RFC's table "What changes elsewhere" lists them. The text of each changes in a design pull request right before the
step that builds it: `mach.type`, `types.logical.held`, `corp.apart`, `mach.atomic`, `mach.atomic.step`, `corp.send`,
`types.owner`, `static.shared`, `std.sync.own`, `fiber.local`, `foreign.borrow`, and those about constants and asm operands.
`types.borrow.still` is changed already, and `layout.spare` already leaves room for a type like this.

## Tests that have to come with it

- One for each thing that LLVM may not be told.
- Transmute and byte views, once RFC 0111 has rules.
- The spare values other than null, once RFC 0212 is built.

## Log

- 2026-12-31: opened when RFC 0217 was accepted.
- 2026-12-31: `PrimitiveCell`, `Cell` and `Atomic` in place are built (steps 1 to 3). A struct declaration in the core
  says what type its cell holds, and five memory operations work on it. Left of these steps: `Atomic<u64>` aligned to
  its size on 32-bit x86, pointers in an `Atomic`, `FrozenRight`, protocols of one's own, and `load` that also gives
  what lies with the value. `PrimitiveCell::new` gives the cell's id as a result of its own, because of
  [a limit of the compiler](result-parts-indexed-by-a-call.md).

### 2027-01-01, an enum around a cell that holds a pointer

Proofs and constants gave `Option<PrimitiveCell<Ptr<u8>>>` the size of a pointer, as for `Option<Ptr<u8>>`. But what lies in a cell gives no spare values
(`cell.bytes`), so the program stores a tag and the value takes two words. A program without trusted code could prove something false this way. The notes for
the build of spare values suspected it. The core, the constants and their Lean models now leave out the pointer in a cell.

- 2026-12-31: steps under a protocol (`take`, `put`, `leave`) and `Right::share`, with a small lock as their first user.
  Left of `cell.right.shared`: a deposit that has a `drop` without permissions is still accepted when it is the whole
  `Deposit` (inside `Lies` it is refused), a deposit without `Send`, and the claim back into the right with what lies there.
