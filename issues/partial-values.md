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
| Whether `Filling` owns its array or borrows slots | Not answered. It owns the array in Step 7; Step 8 may add a borrowing form over the same proofs |

## Do not change

- `Slot`'s two variants, `Grant`, and the rest of main's heap. The heap needs no
  new permission: `Grant<Partial<T>, ..>` describes a partly built object.
- The trusted core. Step 6 adds one trusted function to `std`, and no conversion rule. Do not port the special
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
| `lean/Proverb/Partial.lean` | A source of statements for Step 6 only |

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
`reinterprets` and comes with Step 6. Cover generic and nested structs. A tuple is one
slot, and a struct with a field that can be named in fewer places than the struct is
refused (`partial.derive.reject`). A trait whose associated type nests (`Partible` for
an array of arrays) is not supported on main today: fix that or report what it takes.

Checked by: the ported cases of PR 233; `finish` with one slot unwritten, which is
rejected with an error that names the field; and a helper that takes
`&mut PointPartial` and promises which fields it filled.

### Step 6. The trusted fact about `Slot`

Waits for: PR 994, and the accepted RFC.

The one step that adds something trusted: the erased function
`slot_image` in `std::partial`, as `partial.slot.convert` of RFC 0216 writes it. The
core gets no conversion rule. `never_wraps` in
`std/sync/counting.prvb` is the model for such a function. PR 994 has a
[list of what this needs](https://github.com/nikhilgarg28/proverb/pull/994#pullrequestreview-6567403609)
(its items 4 to 8, and finding 2). By value, this step needs items 4, 6 and 8 and finding 2. If PR 994 turns out not to take proofs from such a
function, stop and say so. First the statement
and its proof in Lean, then the function. A `Slot<T>` known to be `Init(x)` converts to `x`; `x` always
converts to `Init(x)`. The compiler must also know that `Slot<T>` and `T` have the
same size and alignment for a generic `T`, and that a derived partial struct has
the field order of its original.

Checked by: Lean against Rust on accepted and rejected programs
(`diff-programs`); rejections for an `Uninit` slot, for `&mut T` to
`&mut Partial<T>`, and for two structs with other field orders; and an
adversarial review by an agent that did not write it, before it is ready.

### Step 7. Arrays, borrows and boxes without a loop

Waits for: Steps 4, 5 and 6.

`finish` for `[Slot<T>; N]`, for `&` and `&mut` of a full partial value, and for
`Box<Partial<T>>` in the same allocation. The `&mut` form waits for item 5 of the list
in Step 6. The forms for slices, `&[Slot<T>]` and `&mut [Slot<T>]`, wait for item 7: a
view of a slice that keeps its count. Without it `finish_mut` would divide the length
of a `[Slot<[u8; 3]>]` by 3. Leave them out until then, and don't relax the check that
refuses them. With them come run-time tests at `[u8; 3]` and `[(); 3]`. Change the struct `finish` of Step 5 to
the conversion. Then `Filling<T, N>`, with `push` and `finish`.

Checked by: the generated code of each `finish` is empty, or a plain return; a
drop test that counts destructors when filling stops halfway.

### Step 8. A `Vec`'s spare space

Waits for: Step 7.

`v.reserve(n)` makes room and can fail like `push`. `v.spare()` lends the unused
capacity as `&mut [Slot<T>]` and never allocates, and `commit(k)` keeps the first `k`,
proved `Init` (`partial.spare`). Use the fact about the filled
prefix that `Vec` keeps already, and share it with `Filling`.

Checked by: PR 233's rejected cases (no prefix, no empty suffix, no bound, another
reservation's proof), and `Vec::extend_from_slice` written with it, against
today's in the benchmark suite.

### Step 9. The final measurement

Waits for: Step 7 for arrays, Step 8 for `Vec`.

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
begin as soon as the RFC is accepted, and 6 once PR 994 has landed.

## Log

### 2026-12-30, project thread on `Partible` and partial values

An audit compared PRs 230, 233 and 258 with main at `219220a77f` and PR 994 at
`cb231702f4`. The owner then called the design ready for implementation and added
the goal about arrays, the benchmark suite and the generated assembly.
