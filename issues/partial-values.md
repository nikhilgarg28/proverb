# Partial values: slots, partial structs and arrays built without initialization

- **Kind:** task
- **Status:** open
- **Blocks:** array code without initialization cost, lending a `Vec`'s spare space, building a value in place in a `Box`
- **Rules:** `values.drop.union`, `heap.grant`

This is the plan for the build. The owner called the design ready for
implementation on 2026-12-30. The rules that it adds need an accepted RFC
first; the steps below say which ones wait for it.

## Goal

A program can create storage without writing to it, fill it in any order, prove
which parts are filled, and then use it as an ordinary value. None of this costs
anything at run time: no initial stores, no flags, no loop or copy to finish.

The owner's own check of the goal: array code that skips initialization is as
fast as the same C code, in the runtime benchmark suite, and the generated
assembly shows no trace of initialization ([Step 9](#step-9-the-final-measurement)).

## The design

A partial value is an ordinary value whose leaves are `Slot`s.

```proverb-loose
// On main today, in std::heap. The tag exists only in proofs.
pub union Slot<T> { Uninit, Init(T) }

impl<T> Slot<T> {
    fn write(&mut self, x: T)         // needs: self is Uninit
    fn take(&mut self) -> T           // needs: self is Init; leaves it Uninit
    fn get(&self) -> &T               // needs: self is Init
    fn get_mut(&mut self) -> &mut T   // needs: self is Init
}

#[derive(Partible)]
struct Point { x: u32, y: u64 }
// The derive writes: struct PointPartial { x: Slot<u32>, y: Slot<u64> }

let mut p = Point::uninit();
p.x.write(4);
p.y.write(3);
let v: Point = p.finish();            // accepted only if both slots are Init

trait Partible {
    type Partial;
    fn uninit() -> Self::Partial;
}
```

- The partial form of `[T; N]` is `[Partial<T>; N]`, or `[Slot<T>; N]` where `T`
  is not `Partible`. Elements can be filled in any order.
- A field whose type is `Partible` is partial piece by piece. Any other field,
  such as an enum or a type with a destructor, is one `Slot`.
- `finish` and `open` are the general conversion of PR 994 (RFC 0187, draft) with
  one more rule: a `Slot<T>` known to be `Init(x)` has the bytes of `x`. So the
  same rule finishes a struct, an array, a borrow and a `Box`.
- `&mut T` never becomes `&mut Partial<T>`: the borrower could empty a slot.
- `Filling<T, N>` is a helper for filling from the front: the first `len` slots
  are `Init` and the rest `Uninit`.

What the owner chose, and what follows from calling the design ready:

| Question | Answer |
|---|---|
| Names | `Partible`, and `Uninit` / `Init`. PR 233 says `Empty` / `Full`: rename |
| How `finish` works | PR 994's conversion and one rule for `Slot`, not the special rule of PR 233 |
| What is partial | The value, not one permission per field (PR 258) |
| A `Vec`'s spare space | Part of this work, as the last library step |
| Whether `Filling` owns its array or borrows slots | Not answered. It owns the array in piece G; H may add a borrowing form over the same proofs |

## Do not change

- `Slot`'s two variants, `Grant`, and the rest of main's heap. The heap needs no
  new permission: `Grant<Partial<T>, ..>` describes a partly built object.
- The trusted core, but for piece C, which RFC 0216 asks for: two layouts known to be equal. Piece B adds one trusted function to `std`, and no conversion rule. Do not port the special
  `finish` of PR 233, its `Fullness` relation or its heap code.
- PR 994's own rules. If one of them stands in the way, stop and say so there.
- The files that the work on proofs about arrays changes: `core/src/proof_kernel*`,
  `core/src/chapter13/lower.rs`, `core/src/chapter13/kernel.rs` and
  `elab/src/from_typed/search.rs` (PRs 1093, 1094 and later ones). Report a slow or
  missing array proof instead of working around it there.
- Decided examples. A program that must be rejected stays rejected by its rule.

## What to reuse

PR 233 (`codex/partial-build`) split off about 1,470 commits ago. Port pieces of
it, and do not merge it.

| From PR 233 | Use |
|---|---|
| `std/partial/partial.prvb` | `Slot`'s methods, `Filling`, `map` for arrays: port with today's names |
| `compiler/crates/resolve/src/partial*.rs`, `compiler/crates/types/src/partial.rs` | The design of the derive and its cases: rewrite against today's compiler |
| `issues/partial-milestones.md`, `litmus-packages` and `elab/tests` on partial values | The list of cases to cover, and the tests |
| Its commits "Skip stores and repeats of empty untagged constructors" and `a4432de1f` | How the native backends skip `Uninit` and drop needless copies |
| `perf/runtime/candidates/slot-array.prvb`, `zero-array.prvb`, `compare_slot_array.py`, `SLOTS.md` | The measurement method, and controls |
| `lean/Proverb/Partial.lean` | A source of statements for piece B only |

PR 230 has the older design text (its RFC numbers 0075 to 0077 are taken by
others now). PR 258's Corp experiment is not used.

## Steps, one pull request each

Every step is a draft pull request against `main`, with the checks of `AGENTS.md`.
"Waits for" names what must be on `main` first.

### Step 1. Measure where we are

Waits for: nothing.

Add these to `perf/runtime`, each in C, Rust and Proverb, as `u32 -> u32` kernels:

| Workload | Why |
|---|---|
| `scratch`: fill a local array of 1,024 elements in a loop, then fold it | The common case. A compiler can remove the first fill here, so it shows whether ours does |
| `sparse`: use `n` of 4,096 elements, with `n` far below 4,096 | The initial fill is most of the work, and no compiler can shorten it by itself |
| `build`: a function builds an array out of order and returns it by value | Shows copies at the return and in `finish` |

C leaves the array uninitialized. Rust uses `MaybeUninit` as the optimized
variant and a zeroed array as the plain one. Proverb begins with the zeroed one,
which is all that main allows. Record the three, with the assembly of each
kernel's hot part (`objdump -d` of the object) in `perf/runtime/INITIALIZATION.md`.

Checked by: `run.py --validate-only`, the oracle tests in `test_history.py`, and
a kernel with a wrong answer that the suite rejects.

### Step 2. Two compiler bugs

Waits for: nothing.

1. `*s = Slot::Init(x)` in a generic function ends in P0907.
2. `[Slot::Uninit; 100]` ends in the same class of error.

Checked by: an accepted program for each that also runs, for `u32`, a type with a
destructor and a type that must be used exactly once; and a rejected neighbour,
such as reading the slot that was not written.

### Step 3. An empty slot can go out of scope

Waits for: nothing. `values.drop.union` allows it already.

A `Slot` known to be `Uninit` can be dropped even if `T` must be used exactly
once. One that may be `Init` can't.

Checked by: both sides as litmus examples, and an early return with some slots
filled. If the model rejects what the specification allows, raise a `decision`
issue and stop this step.

### Step 4. `Uninit` costs nothing in the generated code

Waits for: Step 2.

- Storing `Slot::Uninit`, and `[Slot::Uninit; N]`, writes no byte, in both
  profiles and on all three backends.
- `Slot::Init(x)` stores just `x`, directly into the element.
- A local array is not copied to be created, lent or indexed.

Only a constructor without payload in a union without a run-time tag qualifies.

Checked by: tests on the runtime IR and on the LLVM and Cranelift output that find
no store, `memset` or `memcpy`; the same tests on a tagged enum, where the store
must stay; `cargo xtask diff-run`; and `lean-compare erase` if erasure changes.

### Step 5. The library: `Slot`'s methods, `Partible` and the derive

Waits for: Steps 2 and 3, and the accepted RFC.

May be two pull requests: `Slot`'s methods first, then the trait and the derive.
In this step `finish` of a struct moves its fields, which needs nothing from
PR 994. `Partible` gets all members of `partial.trait` but `converts`, which needs
`reinterprets` and comes with piece D. Cover generic and nested structs. A tuple is one
slot, and a struct with a field that can be named in fewer places than the struct is
refused (`partial.derive.reject`). A trait whose associated type nests (`Partible` for
an array of arrays) is not supported on main today: fix that or report what it takes.

Checked by: the ported cases of PR 233; `finish` with one slot unwritten, which is
rejected with an error that names the field; and a helper that takes
`&mut PointPartial` and promises which fields it filled.

### Steps 6 to 8, in pieces

Rewritten on 2026-12-31 after trials on the branch of PR 994 at `ff001a3ab4`
([programs and results](../spikes/partial-values/README.md)). Most of what these
steps need works there: a trusted function in `std` can give proofs of
`reinterprets`, and slots, `repr(C)` structs, arrays of any length and slices
convert, by value and borrowed. A viewed slice keeps its count.

| Piece | Waits for | Can run beside |
|---|---|---|
| A. The layout of a slot | built on PR 994's branch: PR 1178 | all |
| B. `slot_image` | PR 994 on `main` | A, C, H1 |
| C. The layout of a derived partial struct | PR 994, and PR 1132 for the derive | A, B, H1 |
| D. `finish` for structs | A, B, C, PR 1132 | E, F |
| E. `finish` for arrays and slices, and `[T::uninit(); N]` | A, B | C, D, F |
| F. `finish_box` | B, and the change of PR 994's "What comes later" for `Box` | D, E |
| G0. `forget_empty` | built: PR 1187, on PR 1168 | all |
| G. `Filling<T, N>` | E, G0 | F, H1 |
| H1. `Vec::reserve` | built: PR 1174 | all |
| H2. `Vec::spare` | B, E, H1, and a decision below | F, G |

Three things that every piece meets:

- `_` doesn't replace a slot by `Init(v)` inside `reinterprets`. Use `subst`, as
  `full_image` does in the trials.
- The rule for the fields of a struct runs only on the condition of a call. A `let`,
  a `gives` or a `logic fn` with the same proposition is refused. Pass the claim
  through an erased function that needs it and gives it back, as `show` does in
  `struct-for-all-values`.
- There is no function from every `Slot<T>` to `T`, so `map_array` and `map_slice`
  can't make the finished array. Name the finished value and prove each element.

#### A. The layout of a slot

`partial.slot.layout`. For a `T` that is not known, prove in Lean, from the
definitions of `Layout`, that `Slot<T>` and `T` have equal `layout_size` and
`layout_align`, and that `layout_fits` carries over in both directions. Not that the
layouts are the same term: `T` may be marked as a pointer, and its slot isn't. Then
the same for a struct and an array whose parts have equal sizes and alignments. This
needs no trust.

Test: `slot-size.accept`, `slot-size.reject` and `open-layout-of-generic-slot`;
a generic struct with a `T` field against the same with a `Slot<T>` field; and the
Lean comparison of layouts.

Built in PR 1178 on the branch of PR 994, which changes the definitions of
`Layout`, so it could not start from `main`. `Layout.Same` in the prelude says
that two layouts have one extent, and the search uses its lemmas where a goal or
a fact measures a layout that is not known. The generic conversion of an array of
slots then needs no layout condition from its caller.
Nikhil agreed on 2026-12-31 that `_` proves these facts by itself.

#### B. `slot_image`

`partial.slot.convert`: the one trusted function, in `std::partial`. First its
statement and proof in Lean over PR 994's model, then the function and its row in
`design/TRUST.md`.

Test: the trials `finish-array` and `lend-slot` without their assumed facts; a slot
that is `Uninit` or unknown is refused; `&mut T` as `&mut Slot<T>` is refused; Lean
against Rust (`diff-programs`) on accepted and rejected programs; and an adversarial
review by an agent that did not write it, before it is ready.

#### C. The layout of a derived partial struct

`partial.derive.layout`. PR 994 opens a struct only if its layout is fixed. The derive
records that `SPartial` has the layout of `S`, and the checkers in Rust and Lean open
the two without `repr(C)` for that pair only. This changes the core (`protection.rs`)
and its Lean twin. Until then, D works for structs with `repr(C)`.

Test: `open-struct-without-repr-c` with a derived partial struct passes, with a
hand-written one it is refused (`lookalike.reject`); two different structs with one
partial form each don't convert into each other; field offsets of both at run time.

#### D. `finish` for structs

`Partible` gets `converts`, and the derive writes it. `finish`, `open`, `finish_ref`,
`open_ref` and `finish_mut` replace the moves of Step 5. `finish_mut` uses
`view_mut_from`. Its premise `one`, that two values with one opened form are equal, is
not found by `_` for a struct: prove it from `Partible::returns`.

Test: `finish.accept` and `finish.reject`, `finish-borrowed`, `finish-empty`,
`generic`, `nested`, `open-borrowed.reject`, a field with a destructor, and generated
code without a copy beside the move.

#### E. Arrays and slices, and `[T::uninit(); N]`

`from_slots` of the trial `uninit-array` finishes the loop that builds
`[T::uninit(); N]`. Then `finish` for `[Slot<T>; N]`, for `[Partial<T>; N]`, and the
borrowed forms for arrays and slices. `Partible` for `[T; N]` needs
`value(p, h)`: a map over an array that also gets the proof for each element. Write
it beside `map_array` in `foundation::mem`, where `array_of` is visible.

Test: `finish-array.accept` and `finish-array.reject`, `finish-slice`,
`array-of-structs`, `repeat`; lengths 0, 1 and 4,096; at run time the counts of slices
at `[u8; 3]` and `[(); 3]`, on all three backends; a write through
`&mut [T]` that the owner sees as `Init`; and no loop in the generated `finish`.

#### F. `finish_box`

Refused today, since `coerce_cells` asks for `coerces`. It needs a form that takes
the proof of `reinterprets` for each full cell. PR 994 lists the same for a `Box` or
`Vec` of records, so build it once, there or here.

Test: `finish-box.accept`, `open-box`; a box of an `Uninit` slot is refused; the
address stays the same; the allocation is freed once, with the right size.

#### G0. `forget_empty`

[Decided on 2026-12-31](../design/decisions/forget-empty-is-trusted.md): a trusted
function of `std::partial` that ends an owned array whose slots are all proved
`Uninit`. It does what `mem.inline.forget` says, for `Slot` only. The shape:

```proverb-loose
pub trusted "an array of slots that are all `Uninit` owns nothing"
fn forget_empty<T: ?Discard + ?Send, const N: usize>(a: [Slot<T>; N])
    needs(@(forall |i: Nat| i < N ==> snap!(a)[i] === Slot::Uninit));
```

- Core checks the call and the proof like any other. No core rule, and nothing else
  becomes trusted. The proof is about the snapshot, as in the drain loop of
  [the comment on PR 1168](https://github.com/nikhilgarg28/proverb/pull/1168#issuecomment-8253002822).
- Record it in the trust report and in the Lean model as `slot_image` is recorded,
  with the argument: `Uninit` has no payload, so no value is lost.
- It compiles to nothing: no loop and no call, in the debug profile too.
- With it, let go of an array that something has read (`partial.drop`), and drain an
  owned array and then end it.

Test: an array of slots with a destructor, read and then let go; one filled, drained
and ended, with the destructors counted; `N` as a parameter, and 0. Refused: no proof,
a proof for all slots but one, and a slot that is `Init`. Read the assembly for a call
or a loop.

#### G. `Filling<T, N>`

`push` and `finish`, over the loop facts of
[the comment on PR 1168](https://github.com/nikhilgarg28/proverb/pull/1168#issuecomment-8253002822).
Letting go of one that is part full gives up an empty array, which is what
`forget_empty` is for.

Test: destructors counted when filling stops halfway, at 0, some and all elements; a
`push` on a full one is refused.

#### H. A `Vec`'s spare space

##### H1. The brief for `Vec::reserve`

Ordinary library code in `std/vec.prvb` and `std/vec_impl.prvb`: no core change and
nothing trusted. It touches the same files as PR 1168, so it starts after that one.

```proverb-loose
// How many more elements fit without allocating.
pub logic fn room(self: Snap<Self>) -> Nat;

// Makes room for `additional` more elements, or changes nothing if the
// allocator has no room for them.
pub fn reserve(&mut self, additional: usize) -> (r: Result<(), ()>)
    needs(&Heap, alloc: &mut A, &A::Needs, &mut A::NeedsMut)
    gives(
        @(Self::elems(snap!(final!(self))) === Self::elems(snap!(self))),
        @(length(model!(final!(self))) === len(Self::elems(snap!(final!(self))))),
        @(matches!(snap!(r), Ok(_)) ==> additional <= Self::room(snap!(final!(self)))),
    );
```

- `room` is the private field `spare`, which `split` ties to the capacity. Without it
  a caller learns nothing from `Ok`. H2 needs it too: `spare()` lends `room` slots.
- `capacity` also promises `n === len(elems) + room`, in place of `len(elems) <= n`,
  which follows from it.
- The body is the start of `extend_from_slice`: refuse if `len + additional` is over
  `usize::MAX`, else `reserve_to(end)`, which exists and promises `end <= c`. Turn that
  into `room` through `split` and `counted`. Then let `extend_from_slice` call
  `reserve`, so that the overflow check is written once.
- "Changes nothing" on `Err` is about the elements and the block. `reserve_to` already
  leaves the vector alone when the allocator refuses.
- Leave `push` as it is. That a `push` with `room` can't fail is a useful promise, but
  a separate change.

Compare with [`Vec::try_reserve`](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.try_reserve)
in Rust. The contract is meant to be the same: at least that many more, no work if they
fit already, the elements kept on failure, and an error if the size overflows. Two
differences to keep in mind:

- A first `reserve(1)` gives a capacity of 1 here, since only `push` starts at 4. Rust
  starts small elements at 4 or 8. Say in the pull request whether you change it; if
  so, change `reserve_to`, so that `extend_from_slice` gets it too.
- An element without bytes has a capacity of `usize::MAX` in both, so `reserve`
  succeeds without an allocation until `len + additional` overflows.

Tests, as run-time programs in `testkit/tests/source-runs` on all three backends:

1. `reserve(10)` on an empty vector, then 10 pushes. `capacity()` doesn't change
   between them, and an allocator that counts sees one allocation.
2. `reserve` when the room is there: no allocation, the same capacity.
3. `reserve(0)` on an empty vector: `Ok`, no allocation.
4. `reserve` on a full vector of `Box`es keeps the elements in order, frees the old
   block once, and drops no element.
5. An allocator that refuses: `Err`, the elements and the capacity as before, and the
   vector can still be read, popped and dropped.
6. `reserve(usize::MAX)` on a vector with one element: `Err`, without a call to the
   allocator. The same with a count whose size in bytes overflows, such as
   `usize::MAX / 2` elements of `u32`.
7. `()` elements: `reserve(1000)` is `Ok` without an allocation.
8. 1,000 rounds of `reserve(1)` and `push`: at most 11 allocations, so growth doubles.

Checked programs: one that proves `additional <= room` after `Ok`; one that claims it
without looking at the result, which is refused; one that claims a changed element,
which is refused.

In the runtime benchmark suite: 1,000,000 pushes of a `u32` after one `reserve`,
beside the same without it, and Rust's `try_reserve` followed by `push`. Record the
three times. There is no target: `push` checks the capacity each time in both
languages, so the gain is the copies that are not made. Also record the time to check
`std/vec_impl.prvb` before and after.

##### H2. The loan

H2 is `spare`, `slots` and `commit(k)` (`partial.spare`).

**To decide first:** the unused cells of a `Vec<T>` are empty cells of type `T`. The
loan needs cells of type `Slot<T>` that hold `Uninit`. `slot_image` says nothing of
`Uninit`, so it doesn't give this. Either a loop writes `Uninit` to each cell, which
stores nothing but may leave an empty loop in debug builds, or a second trusted fact
about empty cells is needed. Try the loop first.

Test: `spare.accept`, `spare.reject`, `spare-left.reject`, `spare-not-ended.reject`;
PR 233's rejected cases (no prefix, no empty suffix, no bound, another reservation's
proof); and `Vec::extend_from_slice` written with it, against today's in the
benchmark suite.

### Step 9. The final measurement

Waits for: Piece E for arrays, H2 for `Vec`.

Write the Proverb kernels of Step 1 with slots, and add one that reads into a
`Vec`'s spare space. Keep the zeroed versions as controls.

It passes when all of these hold in the release profile:

1. The assembly of each slot kernel has no store that initializes the array, no
   call to `memset`, no copy of the whole array, and nothing for `finish`. The
   report quotes the assembly and says what each part does.
2. The time is within 5% of the faster of C and Rust with `MaybeUninit`, for
   `scratch`, `sparse`, `build` and the `Vec` kernel, over nine rounds on one idle
   machine. C alone is too weak a measure: in the first measurement on ARM,
   zeroed Proverb was already faster than C on `scratch` and `build`. Where it
   isn't within 5%, the report names the instructions that differ.
3. `sparse` with slots is clearly faster than `sparse` with a zeroed array. If it
   isn't, the benchmark does not measure initialization: change it.
4. The debug profile does not store to an `Uninit` array either.

## Compile time

The owner's target is 100 µs of one core for each line. Steps 5, 7 and 8 each
record the time to check:

- a function that writes `N` elements of an array of slots and proves each one,
  for `N` of 256, 1,024 and 4,096. PR 1094 and the work after it aim at a cost for
  each proof that does not grow with `N`; a step must not bring growth back.
- a loop that fills `N` elements and keeps "the first `i` are `Init`", which does
  not depend on `N` on main today.
- a derived struct with 8, 32 and 128 fields, all written and finished. Structs
  with hundreds of fields are slow today, which has its own fix.

`cargo xtask bench-gate` must pass as for any other pull request.

## Known gaps to expect

- After a write at an index that is a variable, or through a borrow, the compiler
  does not find by itself what the element holds. Library code uses lemmas, as
  slice `fill` does.
- After passing a whole partial struct to a helper, the audit could not prove
  which fields were filled. It is not known whether the compiler or that proof was
  at fault. Step 5 finds out.
- A slice of a large local array can overflow the stack
  (`issues/slice-of-a-large-array-overflows-the-stack.md`), which `sparse` may meet.
- PR 994 is a draft that still changes. Steps 1 to 5 do not depend on it.

## Order

Steps 1, 2 and 3 can begin at once, side by side. Step 4 follows 2. Step 5 can
begin as soon as the RFC is accepted. Pieces A and H1 can begin now, and B and C once
PR 994 has landed. After A and B, piece E gives most of the use for the least work.

## Log

### 2026-12-30, project thread on `Partible` and partial values

An audit compared PRs 230, 233 and 258 with main at `219220a77f` and PR 994 at
`cb231702f4`. The owner then called the design ready for implementation and added
the goal about arrays, the benchmark suite and the generated assembly.

### 2026-12-31, project thread on `Partible` and partial values

Steps 6 to 8 were tried on the branch of PR 994 at `ff001a3ab4` and split into
pieces. Items 5, 6 and 7 of the list that this work had sent to PR 994 are built
there: exclusive views from a starting value, element layouts by proof, and the
count of a viewed slice. Item 8, two structs known to have one layout, is piece C.
Records inside a `Box` are listed there as a later change, which piece F needs.

### 2027-01-01, state

Steps 2 to 5 are in PR 1168, which contains PRs 1109, 1110, 1114 and 1132. Of the
pieces, A (PR 1178), G0 (PR 1187) and H1 (PR 1174) are built and reviewed, and not yet
merged. B, C, D, E, F, G and H2 remain, and so does step 9. They wait for PR 994,
directly or through another piece.

### 2027-01-02, PR #1359

Split piece E at the dependency on D's generic `finish`.

- E1 (#1359) covers arrays and slices of `Slot<T>`, array fields whose
  elements use a single slot, and the repeat `[T::uninit(); N]`.
- E2 needs E1 and #1360. Implement `Partible` for `[T; N]` with
  `Partial = [T::Partial; N]`. Map each proof of fullness to the corresponding
  call to `T::value`, and use the element's conversion proofs. The derive
  must also choose the partial form recursively for array elements.

Keep both [array-of-structs.accept](../litmus/partial/array-of-structs.accept.prvb)
and [array-of-structs.reject](../litmus/partial/array-of-structs.reject.prvb)
on the E2 checklist. The first must check unchanged. The second must reach
the call and report P0312 for the missing `x` of element 1. For a derived
`Line { points: [Point; 2] }` with a derived `Point { x: u32 }`, also write
`line.points[0].x` and `line.points[1].x` separately, finish the line and read
both values. Omitting either write must prevent finishing it.
