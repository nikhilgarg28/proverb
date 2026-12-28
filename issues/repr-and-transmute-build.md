# Build `repr`, `transmute`, views and `coerce`

- **Kind:** task
- **Status:** closed
- **Closed by:** [PR 914](https://github.com/nikhilgarg28/proverb/pull/914) and the chapter move in this pull request
- **Rules:** `layout.repr`, `layout.offset`, `layout.repr.common`, `bytes.class`, `bytes.value`, `bytes.order`, `transmute.value`, `transmute.try`, `transmute.proof`, `transmute.view`, `transmute.view.mut`, `transmute.view.try`, `transmute.zeroed`, `coerce.match`, `coerce.value`, `coerce.inner`, `types.same`, `ptr.tag`, `mem.recast`, `fn.contract.determined`

## Goal

[RFC 0111](../design/rfcs/0111-repr-and-transmute.md), all of it: a program can fix a type's layout, read a
value's bytes as another type, by value or through a borrow, and give a value's type another name. Every such
conversion is proved. When the build began, only `#[repr(align(..))]` was on main.

The owner accepted the RFC on 2026-12-27 and gives this build to Codex. Read
[chapter 111](../spec/111-proposed-fixed-layouts.md) first. It links to the rules, and the RFC gives the reasons.
Then read the notes below, above all [what is easy to get wrong](#what-is-easy-to-get-wrong).

**Before starting.** The examples and rules come with PR 603, and their recorded results with PR 605. Start when both are
on main, or on a branch that contains both. Start the Lean work from the branch
`claude/rfc-0111-lean-proofs`, which has proofs of the riskiest parts and no pull request of its own.

## Milestones

All of it can go on one pull request, one milestone after another. Each ends with a commit at which every
suite is green, so that the owner can also merge what is there and let the rest follow. In each, the Lean model
comes first, then the core checker, then the front end and the backends.

| Milestone | What | Needs |
|---|---|---|
| 1. Layouts | `repr(C)`, `repr(transparent)`, integer tags, `offset_of!` | |
| 2. Bytes | The three classes, their derives and their laws | 1 |
| 3. `transmute` | By value, with its proof found by `_`. `zeroed`. Contract types from the context | 2 |
| 4. Views | `view`, `view_mut`, `try_transmute`, `try_view`, `align_to`, `as_array` | 3 |
| 5. `coerce` | The matching of types, the three methods, `same_type` | 1, and the first step of 3 |
| 6. Owned memory | `recast`, `coerce_cells`, `coerce_inner` | 4 and 5 |
| 7. Pointers and unions | `Ptr::address`, `Tagged`, `common` | 3 |
| 8. Closing | Everything on every backend, final measurements, texts | all |

"The examples of a rule" are the files in `litmus/` and `litmus-packages/` whose `spec` line names it. "They
pass" means that an accepted one is accepted and gives its `run` result on C, Cranelift and LLVM and in the Lean
interpreter, and that a rejected one has its error code on its line. Take each file out of the lists of
recorded results (`chapter13_positive_gaps.txt`, `litmus_marks.txt` and the two `litmus.txt`) as it starts
to pass. An example that also needs a later milestone waits for that one. Say which in the log.

### 1. Layouts

- One rule for layouts in the Lean model, for `repr(C)` structs and unions, `transparent`, and enums with `repr(u8)`
  or `repr(C, u8)`. The kernel's `layout`, the backends and the shared bodies of generic code follow it.
- Offsets become known to proofs for types with a fixed layout, and only for these.
- Tags: `= n` in the grammar, `repr` on enums and unions, P0296, P0298, `offset_of!` with P0329.
- `layout_size<Rgb<T>>()` is `layout_size<[T; 3]>()`, and `layout_size<W<T>>()` is `layout_size<T>()` for a newtype `W`, for a type
  parameter `T` too. Milestones 3 and 5 rest on this.
- [PR 828](https://github.com/nikhilgarg28/proverb/pull/828) (draft, on the interop branches) has stored tags for `extern enum`. Extend it if it is on main by then, and
  otherwise build it so that `extern enum` can use it.

**Done when**

- [x] The examples of `layout.repr`, `.c`, `.transparent`, `.tag`, `.align` and `layout.offset` pass, but for those that call `transmute`, `view` or `coerce`.
- [x] A test lays out at least 10,000 random types, nested structs, unions, enums and arrays, with and without
  `repr`. Sizes, alignments, offsets and tags agree between the Lean rule, the Rust kernel, the layout that the backends share and what a C compiler says for the
  same declarations, on x86-64, 32-bit x86, 32-bit Arm and s390x. For the last three, `_Static_assert` in cross-compiled C is enough.
- [x] That test fails when one rule is broken on purpose, such as no padding at the end of a struct.
- [x] A type without `repr` has the layout and the code it had. Compare the LLVM output of the port and of std.

### 2. Bytes

- The C backend's own `u128`, for compilers without one, stores its halves in the target's byte order. This comes first and stands alone.
- `IntoBytes`, `TryFromBytes` and `FromBytes` in `foundation::mem`, for the built-in types and as derives that the compiler writes, with P0297 and `#[check(c)]`.
- `bytes`, `valid`, `reads`, `any`, `check`, `fits`, `value_size`, `part`, `layout_fits`, `S::valid_parts`, the laws, and
  `sum_of_bytes` for each integer type. `unfold!` opens the first three. A hole doesn't.
- Gaps in the compiler that the declarations need, listed under [what is missing today](#what-is-missing-today).

**Done when**

- [x] The examples of `bytes.class`, `bytes.class.derive`, `bytes.value` and `bytes.order` pass, but for those that call a later function.
- [x] Lean proves, for the type former of each row of the table in `bytes.value`, the laws and that `valid(b)` holds exactly if some `x` has
  `reads(b, x)`. Only the bytes of integers, floats, `bool`, `char` and `str` are assumed, and `design/TRUST.md` has that row.
- [x] For random types with the derives and random bytes, `check(b)`, the Lean interpreter's `valid(b)` and a decoder written
  apart from the compiler agree. The bytes include each tag, `bool`s of 2 and 255, both ends of `char`'s gap, bad UTF-8, padding that is not 0,
  and bytes one shorter and one longer than the type.
- [x] Removing the condition on fields without bytes makes a test fail (`guard-without-bytes`, `guard-in-a-variant`), and so does removing that on padding.

### 3. `transmute`

- The correction to `fn.contract.determined`, first and alone: the type a result must have, or a later use, may fix a
  parameter of a contract. The caller's scope never does.
- `transmute` as a step of the machine in the Lean model, in the core, in erasure and in the three backends.
- The two steps of `_`, in the place that `logic.hole.laws` has. The equations between the sizes of arrays.
- `Zeroable` and `zeroed`.

**Done when**

- [x] The examples of `fn.contract.determined`, `transmute.value`, `transmute.proof` and `transmute.zeroed` pass, but for those that call `view`, `as_array` or `try_transmute`.
- [x] `litmus-packages/fn-determined/expected-result-does-not-fix.reject.json` is replaced by
  `litmus/fn-contract/result-index-from-context.accept.prvb`. The RFC decided this. `pr-check` asks for the label
  `expectation-change`, which the owner sets.
- [x] Every pair of two built-in types of one size converts with the right bits on each backend, for the smallest and largest numbers, -0.0,
  infinities and NaNs with a payload. The payload has to survive.
- [x] In release code, `u32` to `f32`, `[u8; 8]` to `u64` and a struct of 16 bytes to `u128` compile to no call and to no copy
  through memory that the same Rust `transmute` doesn't have. Compare the assembly for x86-64 and aarch64.
- [x] One small program that prints the bytes of numbers and of a struct runs on s390x under QEMU, in CI. Nothing runs on a big-endian target today.
- [x] The time limits [below](#measuring) hold.

### 4. Views

- `view` and `view_mut` first between types of one size, then for slices and `str`.
- `as_array` and `as_mut_array` of `types.slice.array-loan`, which are decided and not built.
- `n * layout_size<u16>()` counts as `n * 2` for `linear`.
- `try_transmute`, written in Proverb over `check` and `view`. It has to wait for `view`, though the RFC's list has it earlier.
- The rule *View* of the lifetimes, `try_view` and `align_to`.

**Done when**

- [x] The examples of `transmute.try` and `transmute.view`, `.mut` and `.try` pass, and those left over from 2 and 3.
- [x] The Lean machine model has the step of an access through a view, with proofs that a read gives the value of the bytes read,
  that a write changes these bytes only, and that memory still holds an `A` afterwards.
- [x] Random programs write through a view and read through the place, and the other way round, also through two
  halves of one view, and through a view of a view. All backends agree with the Lean interpreter, in dev and release, with GCC and with Clang at `-O2`, and with the address and undefined-behavior sanitizers on.
- [x] A test fails without the answer to strict aliasing (see the notes). If none does, the test is too weak.
- [x] `try_view` is tested at every address from 0 to 15 past an aligned one and at lengths around each multiple of the element's size, the empty slice included.
- [x] A loop over `&bytes.view<[u32]>()` compiles to the same loop as one over a `&[u32]`, and vectorizes with LLVM.

### 5. `coerce`

- `coerces`, `same_parts`, `takes` and `returns` with the table of `coerce.match` as laws, and the comparison of types that proves them.
- `coerce`, `coerce_ref`, `coerce_mut` and `same_type`.

**Done when**

- [x] The examples of `coerce.match`, `coerce.value` and `types.same` pass, but for those with `Vec`.
- [x] `lean/Proverb/Coerce.lean` proves each row of the table for what the compiler's types mean, and also what is still open there: that the bytes and logical fields of a value are
  read as the same value under the other type.
- [x] Random pairs of nested newtypes and arrays: the compiler matches them exactly if a slow, separate program that lists their parts says so.
  Where they match, the value comes out with the same parts on each backend.
- [x] The error for two types that don't match names the two inner types that differ, not only the outer ones.
- [x] `coerce` of a value makes no code but a copy, and `coerce_ref` none at all.

### 6. Owned memory

- `recast` and `coerce_cells` of `std::heap`. `recast` of `Box` and `Vec`, and `coerce_inner` of both, as ordinary code over these.

**Done when**

- [x] The examples of `mem.recast` and `coerce.inner` pass, and those of milestone 5 with `Vec`.
- [x] The machine model proves both steps, with the record of the exact type that RFC 0166 adds (see the notes).
- [x] A `Vec<[u8; 4]>` becomes a `Vec<u32>` only where the alignments are equal, and each block goes back to an allocator that tests the size and the alignment it is told, also after
  growing, and for an empty `Vec` and one with spare capacity.
- [x] No name of a std type is in the compiler for this.

### 7. Pointers and unions

- `Ptr::address`, `Tagged<T, MASK>`, and `common` of a `repr(C)` union.

**Done when**

- [x] The examples of `ptr.tag` and `layout.repr.common` pass.
- [x] A pointer that went through a `Tagged` is read and written correctly in LLVM release code, with low and with high bits.
  No integer becomes a pointer in the output: look for `inttoptr`, which stands today only for the address of a value without bytes. LLVM has `llvm.ptrmask`, and C can do arithmetic on `char *`.
- [x] A union that is a pointer or a number in one word gives its bits for either variant, also under the sanitizers.

### 8. Closing

The checks below are relative to the build's prerequisites. The
repository guard sees both design and implementation against main
until PRs 603 and 605 land and the branch is restacked. The guard
against the combined base allows the documented expectation changes.
The owner sets the corresponding label before landing the build.

**Done when**

- [x] Every example of RFC 0111 passes on every backend, and none is left in a list of recorded results.
- [x] `cargo xtask check`, `pr-check`, `diff-run`, `cargo test --workspace`, the Lean suite and all four parts of `lean-compare` pass.
- [x] The measurements below are in this issue's log, against the commit of main that the build started from.
- [x] `litmus/` has more examples where they are thin today: an accepted `align_to`, `Box::recast`, `Ptr::address`, and `coerce_cells` on a part of a run.
- [x] A second pull request, which changes only texts, moves chapter 111 into the chapters it amends, drops "not implemented" in `design/TRUST.md` and closes this issue.
  Design and build can't be in one (`pr-check`).

## Measuring

Compare with the commit of main that the branch contains, on one machine, both in release mode. Instruction counts decide where there
are some, since times on the cloud machines move by a fifth.

| What | How | Limit |
|---|---|---|
| Code that uses none of this | `cargo xtask bench-gate --base origin/main` before and after milestones 1, 3 and 5 | 1% more in each row |
| Checking std | The gate's row for std, and the time of `proverb std build` with an empty `PROVERB_SYSROOT` | 2% more, without the new declarations |
| The two steps of `_` | Count how often each is tried and how often it fits, over all of std | Tried only for goals whose head is `valid` |
| A derive | 200 structs of 8 fields with all three derives, against the same with `Copy` alone | Report it. If a struct takes over 1 ms, profile it |
| `coerce` | 1,000 calls, against 1,000 calls of a function with two proofs in `needs` | Report it |
| Speed of the program | The loops of milestones 3 and 4, against Rust | 2% slower |

The limits are proposals of this plan and not the owner's. The owner's rule is: above 5%, profile once, fix what is easy, and ask if it still is above.

## Notes

### What is decided, and what is open

The RFC and chapter 111 are decided. The order here, the tests and the limits are a plan, and can change with a
reason in the log. If a rule turns out to be wrong or can't be built, stop that part and add a `decision` issue. Three things in
particular are the owner's: what is trusted, a new step of `_`, and the compiler knowing a type of std.

### What is missing today

Each was tried on main at cda87b7af7.

| Missing | What happens today | For |
|---|---|---|
| Any `repr` but `align`, on anything but a struct | P0296 | 1 |
| An index into the snapshot of an array: `x[0]` for `x: Snap<[u8; 2]>`, in a logic fn | P0300 | 2, `sum_of_bytes` and `array_part` |
| A trait's method with a dot on an array or a borrow of one: `a.one()`. `<[u8; 2] as T>::one(&a)` works | P0300 | 3 |
| A trait's method with a bound on `Self`: `fn m(&self) where Self: P;` | P0300 | 4, `view_mut` |
| `gives` about a type that only the result's type fixes: `let x: u32 = conv(3);` | P0201 | 3 |
| `a === b * layout_size<u16>()` as a fact, for a proof of `a === 2 * b`. With `2` in its place it works | P0312 | 4 |
| `as_array` in std | P0103 | 4 |

The size of `Self` in a logic fn of a trait and in the contract of its methods works by now. The RFC still lists it as missing.

### Where things are

Names are those of main at cda87b7af7.

| What | Where |
|---|---|
| Layouts for proofs | `layout_of` in `compiler/crates/core/src/chapter13/layout.rs`, and `Kernel::layout` and `layout_name` in `kernel.rs` beside it. In Lean, `lean/Proverb/CoreSpec/Layout.lean` |
| Layouts for the backends | `compiler/crates/codegen/src/native_layout.rs`. `layout_assertions` in `backend_c/src/lib.rs` makes the C compiler check them |
| Layouts of generic code at run time | `erase/src/chapter13/body/shared.rs`, which computes them from the type arguments |
| `repr` in the parser | `syntax/src/configuration.rs`, with `align_argument`. Tests in `driver/tests/declared_alignment.rs` |
| Derives that the compiler writes | Follow `Copy` in `types/src/items.rs` and `types/src/queries.rs` |
| Steps of `_` | `derive_reporting` in `elab/src/from_typed/search.rs` calls `Laws::concerns` and `Laws::goal` of `laws.rs` |
| Which arguments a contract fixes | `call_defaults` in `types/src/check.rs`. Two tests hold the old rule: `expected_results_cannot_supply_a_contract_index` in `types/tests/types.rs`, and one in `driver/tests/build_commands.rs` that reads the same example. PR 605 teaches the Lean type checker (`lean/Reference/Check.lean`) the old rule, so it changes too |
| Places in the runtime IR | `enum Proj` in `erase/src/ir.rs`. It has no projection that changes the type, which a view needs |
| The C backend's own `u128` | `backend_c/src/int128_portable.c` |
| Flags for the C compiler | `COMPILER_FLAGS` in `backend_c/src/lib.rs` |
| Memory of the Heap | `into_grants`, `convert_at` and `Spent` in `std/heap/` |
| Rules of the lifetimes | `std/lifetime/`, and `project_range` there as a model for `try_view` |
| Proofs that exist | On `claude/rfc-0111-lean-proofs`: `lean/Proverb/Machine/ByteViews.lean` (reads with padding, views that split or join elements, writes to a part) and `lean/Proverb/Coerce.lean` (each row of the table) |

### What is easy to get wrong

**Soundness**

- **A field without bytes counts.** `struct Guard { #[check(false)] h: @(1 === 2) }` has no bytes and no value. If such a field is
  skipped, any byte becomes a proof of false. The same goes for the payload of an enum's variant. A review found this hole after two others had missed it.
- **Size 0 in a proof.** A type over the size limit has size 0 there. Without `layout_fits`, two of its values, both
  "without bytes", would be equal. Keep the condition on each law that has it.
- **`valid` of a slice is bounded.** A list in a proof can be longer than any slice, so `fits` has the bound `usize::MAX`. Without it `valid`
  holds for bytes that no slice has.
- **The meaning of `coerces` depends on the two types only.** An earlier design had evidence values that remembered how two types matched. It
  was unsound. Visibility of fields decides who gets the proof, never what it says.
- **Empty arrays.** `[[u8; 2]; 0]` matches `[[u8; 3]; 0]`, which says nothing of `[u8; 2]` and `[u8; 3]`. The rows of the table hold in one direction there. The alignment of a type of size 0 is 1.
- **Look a layout up by the type, not by its snapshot type.** `u32` and `Snap<u32>` have one snapshot type and not one size.
  See [layout-from-a-snapshot-type](layout-from-a-snapshot-type.md).
- **Lifetimes.** `same_type` and `coerce` must never turn a `Ref<k, u8>` into a `Ref<j, u8>`.
- **Exact types.** [RFC 0166](../design/rfcs/0166-cells-record-the-exact-type.md) is newer than RFC 0111. Memory will record with which type a value was stored.
  A view leaves that record alone. `recast` and `coerce_cells` have to write a new one, for the new type, and a type that names
  records has none to write. Chapter 111 doesn't say this. If a rule is needed for it, that is a question to the owner.

**Backends**

- **Strict aliasing.** The C backend compiles without `-fno-strict-aliasing`, and others compile the C it writes. Reading a `u32` place as an `f32` through a
  cast pointer is undefined there. Use `memcpy`, or a type with `may_alias`, or the flag. A flag alone doesn't help who compiles
  the `.c` file by other means.
- **Test before forming the type.** A `bool` of 2 is undefined behavior in C, and LLVM loads a `bool` with `!range`. `check` has to read `u8`s.
- **Padding is not data.** RFC 0129 passes small structs in registers as whole words. A word with padding in it is partly undefined in LLVM. Don't compare it, branch on it or hand it to
  `transmute` as data. `IntoBytes` rules out padding, so a word made from a type without it is the only one to read as bytes.
- **Promises to LLVM.** Arguments are `noalias`, `readonly` and `dereferenceable(n)`. For a view, `n` is the size of the viewed bytes, and a `&mut` view and its
  place must not both be promised to be alone.
- **Large values.** `transmute` of an array of a megabyte must not make a second copy on the stack where the value is moved.
- **`usize` and `u64`.** The Lean model's erased types don't tell them apart, so `lean-compare erase` differs on a place that is reached as both.

**Proofs and the compiler**

- **Test the goal's head first** in the two steps of `_`. They run in every search, and nearly no goal is about `valid`.
- **The derives are not macros over shapes.** The compiler writes them, as it does `Copy`. An `impl` by hand is P0223.
- **`<[u8]>::valid` doesn't parse.** Write `<[u8] as TryFromBytes>::valid`.
- **A new error kind** in the type checker also needs a case in `xtask/src/reference.rs`, which no crate's suite builds.
- **Stand-ins work well for trying a proof** before its function exists: declare it with its contract and the body `loop {}`. The RFC's proofs were tried so. Never commit one.

**Running the tests**

- `lean-compare` doesn't rebuild the Lean side. Run `lake build reference export core-erase core-instances test-core-spec-kernel` first. With an old binary it shows differences or
  hides them.
- `lean-compare types` with no differences says nothing of name resolution. Run `resolve`, `types`, `erase` and `instances`.
- A machine without LLVM fails each test that runs all backends. `.github/scripts/llvm23.sh` prints the variable that points to one.
- `proverb test --std` runs on Cranelift only. Programs in `testkit/tests/source-runs` run on C and Cranelift, and need LLVM apart.
- Two worktrees need two `CARGO_TARGET_DIR`s, or they overwrite each other's crates.
- `cargo xtask check` prints its result and then works on for some minutes.

### Other work in the same files

- RFC 0159 ([PR 864](https://github.com/nikhilgarg28/proverb/pull/864)) and RFC 0164 ([PR 875](https://github.com/nikhilgarg28/proverb/pull/875)), both also for Codex, change
  `check.rs`, `Kernel.lean` and `from_typed.rs`. Whoever comes second has conflicts there. Milestone 1 touches these least.
- RFC 0115 ([PR 557](https://github.com/nikhilgarg28/proverb/pull/557)) takes the layout of `extern enum` from `layout.repr`.
- `convert_at` of the Heap and `Encode` and `Decode` stay, for values that have more than bytes.

## Out of scope

- What [conversions-left-by-rfc-0111](conversions-left-by-rfc-0111.md) lists.
- `packed`, vector types, and a proof of an address as a reason for `view`.
- New shapes of `coerce`, and derives for unions.

## Log

### 2026-12-27, project thread "Design repr and transmute"

Planned at the owner's request, after RFC 0111 was accepted.

### 2026-12-27, implementation on PR 914

- Stacked the recorded outcomes from #605 and the existing Lean proofs
  onto the draft containing #603. The design files still belong to the
  underlying RFC. Use the combined baseline to check the build diff.
- Took the two independent corrections early, while building the layout
  model. The portable C integer now stores its halves in target order.
  The observation harness reads the bytes directly. The result and later
  uses can constrain a contract argument before a default applies. Tests
  also cover an unavailable lifetime and the absence of context.
- Adapted the tag layout from the interop draft (8e55cff9) for ordinary
  enums, keeping C linkage separate. The representation stores each tag's
  bit pattern separately from the index used to select a variant.
- Added a differential test for arrays, records, unions and tagged enums.
  The Rust kernel, shared backend layout, Lean IR layout and Clang agreed
  for 10,000 types on each of x86-64, i686, Armv7 and s390x. In a temporary
  mutation without tail padding the test failed on S4_4, size 5 versus 8.
  See [the test instructions](../compiler/crates/codegen/README.md#comparing-aggregate-layouts).
- Still open in layouts are offsets depending on unknown parameter
  layouts, unsized transparent structs, ABI checks and the full source
  corpus. Examples using the byte traits or conversions wait for those
  milestones. Retiring the old fn-determined package also needs the
  example link in RFC 0003 updated on the design side.
- Proved the array and slice equations for concatenation, indexing,
  validity and decoding in `Proverb.Machine.ByteSequences`. An array
  reader counts elements even at stride zero. The reverse round trip
  requires exact element reads and does not apply to ignored padding.
  The external layout oracle test also passed under Cargo.
- In `Proverb.Machine.ByteAggregates`, composed readers for records,
  proofs and tagged variants and proved the validity and uniqueness
  properties. The tests contrast a selected variant with an impossible
  zero-byte payload and another variant without that obligation. These
  are model results. The compiler derives and runtime checks are pending.
- A binary library round trip exposed an omitted empty tag vector
  (`DeserializeBadBool`). Preserved the position in the binary encoding
  and kept the JSON omission. The same test now reads both enums back.
- Checked all 150 files marked RFC 0111 through name and type checking
  and checked their single-file positives and negative marks through
  the testkit. #605 predates some of the final examples. Recorded the
  missing observations for later milestones, including missing imports
  from `foundation::mem` and `foundation::marker`. No example, mark,
  or run result changed. The type corpus passed. A separate run using
  the shared std prefix matched both recorded lists on 2,767 programs.
- All five positive contract examples now pass erasure, and the two
  negative ones report P0201 at their marks. The layout examples
  without later features also pass these checks, except the build-only
  P0901 for an invalid alignment argument, which the testkit does not
  reach. The driver has a separate build test for that case.
- Proved the positional integer sum and both byte round trips in
  `Proverb.CoreSpec.ByteOrder`, using the interpreter's `Prim.toLeBytes`
  and `Prim.fromLeBytes` at any whole-byte width and either signedness.
  The examples decode the same four bytes as 1 and 16777216 on opposite
  byte orders. Exposing the law in the source language remains open.
- The driver now accepts a generic first field at offset zero. Rechecked
  10,000 layouts on each target after that change. The three new source
  programs for layouts, offsets, and sparse tags each returned 42 in
  all 12 combinations of C, Cranelift or LLVM, shared or specialized
  code, with and without optimization. The driver also accepted the
  in-bounds snapshot reads and rejected index 2 into a two-element
  snapshot with P0312. The tag diagnostic is boxed to satisfy Clippy.
- Defined `foundation::mem::part` by skipping the prefix and taking the
  requested count, as in `ByteSequences.part`. Checked the full library
  with a client asking for a zero-length part. The four examples using
  it now resolve that name and still need the byte classes.
- Checked all seven `litmus-packages/layout-repr` cases in the driver,
  including the tag values in P0298 and the spec/implementation split.
  Removed the eleven `unparsed` markers for the tag grammar. The older
  RFC 0028 case for a variant with an explicit value still expects a
  syntax error. RFC 0111 now parses it and rejects it with P0298.
- The first Lean comparison reported four differences at each pointer
  width. Record the type argument of `offset_of!` in the reference and
  include P0329 and P0298 among its compared diagnostics. Regenerated
  the 74 layout examples after the export check failed. The 33 changed
  programs differ only in their functions, with the single-field layout
  written directly. No verdict or expected error changed.
- `linear` now takes a size or alignment the kernel reduces to a numeral
  as a coefficient. The driver checked a size of 2 and an alignment of 4,
  and rejected a size of 4 or an unknown size in place of 2. A trait's
  method on an array and a borrow of one selected the implementation
  with the right element type and length on C, Cranelift and LLVM.
  After these changes the name and type diagnostics for all 2,767
  programs matched the recorded lists with the shared std prefix.
- With the owner's approval, changed the expected error in the RFC 0028
  variant-value package to P0298 for the missing integer representation.
  The existing source, the entry package and the rejection are unchanged.
  The driver reported exactly that error on the tag.
- The first CI run through the Rust tests found one older contract
  test and two i686 checks. Test the result type and scope separately.
  Keep the portable C wide integer's alignment independent of the
  Proverb table that the C assertions check. The three regressions
  passed locally and in the next CI run. The s390x test passed too.
- Rebuilt all 1,426 local Core examples and the prelude with no further
  differences. On both pointer widths the layout reference comparison
  now agrees on 29 programs, 238 types and 16 diagnostics, with three
  unsupported checks reported separately. The layout name comparison
  agreed on 202 names and two diagnostics.
- Added the new productions to the independent Lean parser. The local
  parser run reported zero differences on 34,026 texts, with 3,387
  left to the lexer and 150 texts outside the lexer reference. All
  1,024 configuration predicates agreed. Regenerated the two typed
  snapshots for the extra library declaration and the logical list
  read, whose tree no longer copies a runtime place.
- Reused the bounded stride test in the model's slice reader. Proved
  the slice versions of `reads_bytes`, `bytes_read` and `any`. The
  first succeeds for a slice of representable length exactly when
  its elements have positive size. Lean checked the four boundary
  cases. Dropping the count bound in a temporary reader made the
  two-element example with limit one fail.
- At 4ac74b82 CI passed Clippy, 1,856 Rust tests (five skipped), all
  56 std tests, both replays and the repository checks. The local Lean
  kernel tests passed for 1,149 programs and 1,021 JSON round trips.
  On the layout corpus all 144 runs of 24 programs agreed with Lean.
  Another 28 cases compared erasure only for a different target, and
  the rules refused 18 policies. The PR guard against main still sees
  the design from #603 as well as the build.
- CI compared instruction counts on 4ac74b82 against its base. The
  change was +1.48% for std per line and between -0.02% and +0.23%
  for the other seven rows. The broader local benchmark on the build
  baseline was stopped during package resolution. The final before
  and after measurements are still open.
- The reference agreed with the parser and with the 358,790 names and
  554 diagnostics across 3,299 programs in CI. Type checking differed
  for five examples at both widths. Follow nested declarations for
  fields without bytes, including phantom records. Preserve an index
  projection on an inference variable and propagate a failed method
  receiver to its expected type. Reproduced all five locally and ran
  them again on 32 and 64 bits. All 91 types and 11 errors now agreed
  on each, with one unsupported trait requirement reported separately.
  No expected answer or exclusion changed.

### Claude's review of 4ac74b82 on PR 914

- Reproduced all four source examples in the review. A proof still sees
  zero for an oversized record. A build that asks for its offset now
  fails with P0901, including the first field and an oversized part of
  another record. The driver test built the proof alone and refused
  all three run-time uses.
- The model job now enables both independent layout comparisons.
  Locally, with Lean and Clang enabled, the layout test passed 10,000
  cases each on x86-64, i686, Armv7 and s390x. These include pointers,
  both orders of the nullable enum, an explicitly tagged counterpart,
  empty and logical fields, generic triples and raised alignments from
  1 to 128. Tags include sparse signed and pointer-sized values and
  three-way enums.
- In separate temporary copies of the test, stored a tag for a nullable
  pointer, kept a proof, gave an empty field bytes, dropped the third
  field of a triple, flipped a negative tag, narrowed a pointer-sized
  tag to 16 bits, dropped the third variant, and fixed the alignment
  at 16. The control passed and each of the eight changes failed.
- Check a closed field with its actual type and length arguments. A
  parameter in a field at the declaration still counts even in an array
  of length zero. The type tests cover transparent records, offsets and
  tags. No expectation changed.
- The first comparison of the review programs disagreed on the large
  array at 32 bits. Signature collection was using the host target for
  both lengths and discriminants. The new width test failed before the
  change and passed after it. The alignment cycle test also failed
  before the change and passed with nested fields, arrays, tuples,
  aliases and pointer controls. A call outside the supported constant
  expressions is still unsupported.
- Rebuilt the Lean reference. All 18 programs compared at each width
  with 137 types, 21 errors on 32 bits and 18 on 64 bits, no differences.
  One unrepresented trait requirement was reported separately at each
  width. Workspace Clippy passed with warnings denied.
- The driver test for P0300 passed. Its message now identifies the
  unsupported alignment expression.
- CI on a417edbd stopped in the lint build. The base now includes
  RFC 0166 step 4 (#908), which added a form to logical types. Synced
  the draft with a0ee53b7 and used its Ty::logical constructor for the
  generated proof field. Rustfmt checked the updated test.

### Generic field offsets on PR 914

- The draft includes main through b141240e. CI on 54fc52b3 reached the
  Rust tests after lint, and the model job passed the four-target layout
  comparison.
- An open record's offset is the size of the prefix rounded to the
  requested field's alignment, with the size limit checked against the
  whole record. The kernel uses the same bound on its snapshot as on
  a size query. At run time a shared body reuses the offset computed for
  a projection. A specialization uses the native field layout. C uses
  `offsetof` and accounts for empty fields omitted from a declaration.
- The first build rejected the offset after an array of const-parameter
  length with P0300. Only closed records can now be folded to a runtime
  literal. Even a leading field in an open record keeps the layout
  requirement. Building either offset of the oversized generic record
  gave P0901. Changing a guarantee from 4 to 1 gave P0312.
- The source test combining type parameters, a proof field, a field
  instantiated at `()`, and two array lengths returned 42 in dev and
  release on C, LLVM and Cranelift. In the new core program the offsets
  at u8 and u64 sum to 9. Lean's run and its three erasures returned 9,
  with 12 matching backend runs and no skipped or blocked cases.

### Unsized tails

- A transparent record ending in text or a slice can be passed by
  borrow. The source checker rejects a value parameter, result or local
  of the wrapper with P0263. Named fields reject a misplaced slice or
  text tail. This uses the existing borrowed descriptor in erasure.
  A test of text and mutable slice accessors built on C, and the
  original `coerce/text-by-value` example now reports P0263 at line 10.
  The conversion that makes a wrapper borrow still belongs to milestone 5.
- The core checks the last field for a place, including parameters and
  results. Its length operation still needs the slice or text itself.
  Lean exported a borrowed parameter as accepted and both a local
  and a by-value parameter as rejected. The erasures of both accepted
  examples in this batch agree in all three policies.
- A test of eight source declarations passed. The UI run also found
  a regression for the existing `let label = "done"` example. The local
  check now tests the named wrapper, leaving text literals alone.

### Byte laws

- Extended the Lean proofs in `Machine/ByteAggregates.lean` with both
  directions of a byte round trip, length and data-only preservation
  for contiguous fields, proof guards and tags without payloads. The
  encoding starts from a machine writer or unit. The `FromBytes` field
  proof allows arbitrary data in gaps around the field. It does not
  assume the record can be written out without padding.
- Lean checked the file. In a separate copy moving the second field
  one byte later made the proof of `read_contiguous` fail.

### Layout verification after syncing main through 6537054e

- All 13 tests in `proverb-driver --test declared_alignment` passed.
  In the reference comparison the six generic offset and unsized cases
  agreed at 32 and 64 bits, with 139 types and three errors per width.
  The reference did not compare two generic call requirements per width.
- The repository check found that P0263 was missing from the reported
  codes and that the corrected literals on P0002 and P0003 still returned
  `str` by value. Registered the code and bound the literals locally.
  The corrected snippets and the borrowed parameter on P0263 passed
  together, with a warning for the unused parameter. The running checker
  also saw the new P0297 page before it knew its code. A clean check
  after rebuilding is still due.

### Field tests for byte derives

- Parse and format `#[check(c)]` as an expression. Resolve the preceding
  fields in the test and proposition in both front ends. The configuration
  pass reports P0297 for a misplaced or repeated test.
- The focused syntax and name resolution tests passed. The formatter
  corpus passed on the first run. Updated the list of recognized attributes
  in the syntax diagnostics and reran that test successfully. The Lean
  reference compiler built with the new syntax.
- The check that the test and proposition imply each other belongs to the
  derive. This syntax step alone does not establish it.

### Repository test run on a0917f2d

- The run reached all 1,873 Rust tests. Four of seven failures were
  the count of exported programs, 1,460 after adding the offset cases.
  Updated the count, retaining the independent guard against deletion.
- The two changed litmus records from that run are both for the expected
  P0263 on line 10 of `coerce/text-by-value`. Recorded the compiler's
  results. The source and expected error are unchanged.
- The remaining failure was a regression in borrowing a plain record
  with a slice descriptor. Restrict the new tail-field check on slices
  and text to fixed layouts, leaving the existing return-place checks
  intact. The test for both the permitted and refused borrows is unchanged.
  A rerun of the repository tests is due.

### Reading scalar representations

- `Proverb.Machine.ByteScalars` supplies readers for native bit patterns,
  booleans, characters in either byte order and length-bounded UTF-8.
  It works at the snapshot representation, before mapping bits to a
  number. The reader of a number accepts every run of data bytes of
  the right length. Checked representations keep those exact bytes.
- `lake build Proverb.Machine.ByteScalars` passed, including tests for
  both sides of the surrogate gap, the largest scalar, malformed text,
  a short target limit, invalid booleans and uninitialized storage.
  In a copy, admitting U+D800 and increasing the text limit by one
  failed two guards and the proof of the length bound.
- These are the model rules. The source-level members, the executable
  checks generated from them and the independent comparison are still due.

### Native byte order

- In `Proverb.CoreSpec.ByteOrder`, `writer_agrees` proves that the recursive
  writer in `foundation::mem` agrees with the interpreter's byte extraction
  for any integral number of bytes, in both byte orders. It takes the
  low byte with a remainder and divides by 256 even when higher bytes are
  zero. The existing positional sum and two inverse laws apply to the
  resulting list.
- `lake build Proverb.CoreSpec.ByteOrder` passed. Three guards check
  leading zero bytes in either order and the bits of a negative integer.

### Stable implementation identities

- On da140598 the kernel comparison passed for 11,730 terms and the
  20,000 frame comparisons passed. The library check reported 13
  unrecognized timeouts. Inserting `FieldCheck` before `ImplItem`
  had changed the declaration identity of every implementation.
- Appended both new node kinds after the existing nodes. Compared all
  existing token and node tags against the stacked base and recomputed
  each of the 13 identities from the CI log. All 13 map back to the
  exact entries in `UNFINISHED`. No time limit or entry changed.

### Comparing code for types without `repr`

- Compared x86-64 release `--emit llvm-ir --lib` output of the stacked
  base (4fc9be7c) to the layout build through ee3f8753. `cmp` found both
  modules byte-for-byte identical. No name or metadata was stripped.
- The LevelDB comparison covers 25 entry points in the ten byte-algorithm
  modules at 7d81f53c, with 26 definitions and 969 lines of IR. The
  temporary harness called local functions through public wrappers.
  It excluded `block_builder` and the newer port's cross-module extern
  imports, which need other interop changes.
- The standard library comparison exported 56 test functions from
  13 files under `std`, reporting each result with `std::test::Termination`.
  This exercised numbers, slices, arrays, ASCII and test reporting.
  Both modules had 86 definitions and 24,092 lines. This measures code
  reachable from those entry points, not every generic instantiation.

### Connecting the character check to the model

- `ByteScalars.scalar_digits` proves the check on the three most
  significant bytes equivalent to the model's numerical Unicode
  predicate for every four-byte input in both orders. Lean checked the
  file. A separate source program proved the little-endian branch of
  that check using three indexed reads and no unchecked character.

### Comparing byte readers

- The model job now compares an independent Rust decoder to the Lean
  readers for 528 types and 8,166 inputs. They agreed locally on 1,095
  accepted inputs and 7,071 rejections. The generator includes 512
  nested declarations, sparse tags, zero-length arrays, impossible
  zero-size fields, padding, both character byte orders and malformed
  text. Slices and text use an intentionally small length limit of 15
  so both sides of the bound are exercised.
- Accepting 2 as a boolean failed the exhaustive one-byte test.
  Reversing character byte order in a temporary copy failed against
  Lean on U+D7FF. These are two of the three comparisons for milestone
  2. Running generated Proverb checks on the same inputs is still open.

### Repository rerun through da140598

- Run 52085816685 passed lint, 1,874 Rust tests and the incremental,
  reproducible-C and compile-time jobs. Five Rust tests were skipped.
  Two Rust tests failed. All 18 differences in the typed-tree test
  were implementation IDs, the same stable-tag issue as the model job.
  Comparing the CI output to the files with just those IDs removed
  gave an exact match. No tree was re-recorded.
- The new unsized-wrapper unit test still expected the unannotated
  slice field to be rejected after da140598 restored that case. Split
  it into an accepted ordinary record and a rejected C record. The
  wrapper test and both byte-derive unit tests passed locally.

### Milestone 2, bounds in the proof kernel

- Layouts carry the result of the size check separately from their
  extent. Overflow still has size zero in proofs. A field, array
  element or variant that exceeds the limit makes the whole layout
  fail the check, including an element under a repeat count of zero.
  The compiler's fast layout reduction preserves the distinction.
- Added a checked low byte operation using the bound on a remainder.
  The 17 focused Lean layout cases passed, including the ten new cases
  for bounds and low bytes. The compiler driver accepted the largest
  legal size and the empty layout, proved negations for oversized
  layouts and rejected a proof of the opposite.

### Empty arrays in the byte tests

- Running a zero-length repeat hit P0900 at runtime IR checking.
  Repeat there needs a first element to copy. The model and compiler
  now emit the empty literal, retaining the statement that evaluates
  the operand. The Lean eraser built. The driver test checks a side
  effect, a generic zero count and a nonzero control. It returned 42
  on C, LLVM and Cranelift at both optimization levels.

### Milestone 2, class selection and writers

- Added the three class declarations, built-in instances, and compiler
  derives by resolved trait identity. `FromBytes` supplies the reader
  class once, including when both are requested. The type checks include
  zero-sized fields and the padding that follows the last field.
  Explicit implementations are P0223. Invalid derives and field tests
  are P0297.
- Each proof field gets a checked function over shared fields. Earlier
  proofs are parameters. A false equivalence fails at the source test.
  This checks the declarations. Executing those tests from a derived
  reader still needs the generated reader.
- Added `layout_fits`, `fits`, `value_size`, `part` and the logical writers.
  The target selects the scalar digit order. Generic trait laws take
  the receiver's length predicate, including at a call through a bound.
  A hole cannot open a writer on its own. The reader classes at this
  step are marker declarations. Their methods and the public byte laws
  are still in progress.
- All eight byte-class driver tests passed. The two declaration tests
  passed, and removing checks for padding and zero-sized fields made the
  second fail on both kinds of counterexample. The resolver test switched
  from big to little endian and back. All 38 recorded typed trees still
  matched. Regenerated the standard library coverage count and checked
  it again. The workspace Clippy rerun passed with warnings denied.
- Compared the previous model export to all 2,920 existing fixture files.
  They matched. Only the changed prelude and ten new layout cases were
  different. The 32- and 64-bit type comparisons each agreed on 418
  types and 28 errors but differed on a generated parameter warning in
  `check-uses-earlier-proof`. Updated the reference to treat these
  parameters like prescribed trait parameters. Rechecking is pending.
  Thirteen functions each had unrepresented trait requirements.
- Restricting the unsized argument exception also caught the existing
  uses of slices in `Index`, `Part`, `Split` and the lifetime accessors.
  Included these operations in both checkers and added a read and write
  through brackets. The whole library resolved and type checked again.

### Array lengths and field readers

- Proved `Layout.array_size` over the constructors used by the proof
  kernel. If the array is in range, so is its element type, and the size
  is the count times the element size. There is no assumed equation for
  overflow. Added a private library lemma that applies that proof. The
  compiler accepted the library with it.
- All 20 focused layout examples passed in Lean. The new three exercise
  empty and nonempty arrays and reject the wrong multiplier. The serial
  compiler comparison passed on the 1,467-case snapshot. Two tests that
  counted files while new fixtures were being added failed in that old
  test process. Rebuilt with 1,473 cases and reran both. The round trip,
  printer and embedded prelude comparisons all passed. The coverage
  count gained one declaration and passed a fresh check. Formatting and
  workspace Clippy passed.
- The 32-bit reference rerun agrees on all 418 compared types and 28
  errors. Thirteen functions still have unrepresented trait requirements.
- In isolated programs, scalar and array readers and a UTF-8 state machine
  checked against their contracts. The UTF-8 test exercised 28 inputs,
  including overlong, incomplete and surrogate encodings. That test and
  a two-field reader returned 42 on all six backend and profile pairs.
  These are prototypes. Integrating the readers and deriving them is
  still in progress.

### CI on cfc7ecae

- Run 52094354679 passed all 1,877 Rust tests run, five skipped. This
  includes the two failures on da140598. The repository checks gave
  zero errors and three warnings. The compile-time, incremental and
  reproducible-C jobs passed. The guard against main still reports the
  stacked design and build and the approved RFC 0028 diagnostic change.

### Slice layouts in byte contracts

- Substituting a slice for a trait's `Self` used to lose the range
  premise on its element. A method repeating the trait's contract
  then failed with P0200. A slice keeps its two-word descriptor and
  takes its range premise from its element, including for a generic
  element. The Lean checker and compiler use the same constructor.
- A small trait without the byte code reproduced P0200 on d1edeff0.
  Its driver test passed after this change. All 24 Lean layout cases
  passed. The Rust checker agreed on the four new cases and the three
  array size cases. All 1,477 exported programs round-tripped and the
  printer and embedded prelude comparisons passed. The earlier run
  over 1,467 programs passed the serial and parallel verdict checks
  but failed two counts after new exports appeared during the run.
  The two checks above reran those comparisons on the new corpus.

### Proving the bounds of a field

- In the prelude, a prefix of a record has two facts. Its components
  fit, and the bytes placed so far fit within the record. Start at
  `Layout.whole_bound` with the entire record, then use `Layout.before`
  to reach a field and `Layout.field_bound` to obtain its two facts.
  The proof accounts for rounding up to the next alignment and for
  `offset_of!` yielding zero when the extent is out of range.
- Lean admitted these definitions and passed the 28 layout cases.
  The Rust checker agreed on the four new cases and the three array
  size cases. A middle field of a generic record and its fixed prefix
  passed. Increasing the field width or dropping the range premise
  made the proof fail. The printer, prelude and round-trip comparisons
  passed with 1,481 exported programs.

### Empty arrays in the reader comparison

- The input generator kept the element alignment on a zero-length
  array. Changed it to one, as required by `types.zero-size`. This
  affects where the next field starts in some of the generated types.
  With the same seed, Lean and the independent decoder agreed on 528
  types and 8,167 inputs (1,114 accepted and 7,053 rejected).

### Reading fields before testing a record

- Added `ByteAggregates.read_field` for a part of a byte slice. A
  successful validity check gives a typed machine decoding and a
  unique value. The argument uses the bytes in that part only. It
  assumes no alignment of the input.
- Proved both directions of `guard_iff`. Guard validity is equivalent
  to validity of the parts and the predicate for every value read from
  them. On a second application the first proof belongs to the input.
  The Lean build of `Proverb.Machine.ByteAggregates` passed. Applying
  these results to data-dependent fields in the derive is pending.

### Repository tests on d1edeff0

- The Rust run reached the tests and failed 20 of them. An ordinary
  borrowed accessor was getting P0263 even when its type parameter had
  no byte bound. Restored borrowed slice and text dispatch in both
  checkers. Kept the sized requirement for a value parameter and for an
  ordinary parameter with a byte bound.
- Reparse an edited embedded library for its original byte order.
  Previously both copies of the digit writer were visible. The renamed
  Fungible test and the test for a projected slice now pass.
- Drop temporary requests for source equations when freezing a library.
  The equations remain in the checked program. Reading the library back
  now gives the original environment. Formatted the writers and recorded
  their locals. The formatting and library round-trip tests passed.
- Four driver tests passed, including changes through an iterator,
  borrowing slices from closures, reading a slice of bools and running
  tests against edited standard-library sources. The array indexing and
  lent slice examples returned 42 on all six backend and profile pairs.
- Regenerated the type-checker records in a checkout without the new
  readers. Two existing gaps still depend on valid and valid_parts.
  The coverage count also includes seven more unsupported types and
  one borrow in RFC 0111 programs using conversions and views. These
  records describe compiler progress. The programs and their decided
  results are unchanged.
- Reran the recorded type checks without writing the results. The full
  litmus comparison and both coverage comparisons passed. The litmus
  coverage run shared the checked library prefix between programs.

### Byte copies in the model and compiler

- The core now carries target endianness through exports, library
  snapshots, incremental comparisons and erasure. The model encodes
  an initialized source and decodes a destination in that order.
  It checks the length, scalar range, tag and payload. Field padding
  is skipped. The first form of the private operation borrows its
  source, including an unaligned byte slice for a checked field.
- The Lean interpreter and all three model erasures preserved
  0x7fc01234 through an f32. The same example agreed in all twelve
  backend runs including shared generic bodies. The focused model
  checks in both byte orders exercised sparse tags, nonzero padding,
  invalid scalars and unequal lengths. The public conversion still
  needs a consuming source, its contract and proof search.
- Added the kernel proof that a repeated field fits its enclosing
  array layout, with an example for the second field and a rejection
  for going past the end. All 30 Lean layout checks passed. The Rust
  checker matched the ten focused model cases. The prelude, printer
  and JSON checks passed with 1,484 cases. Clippy passed for core
  and erasure with warnings denied.
- Checked 4a1b00b5 against a local combination of its prerequisites
  and main at 6537054e. The repository checks reported 0 errors,
  3 warnings and no diagnostic wording failures. With the expectation
  flag, pr-check reported 0 errors and 12 expectation changes.
- The core checker, interpreter and erasure now support both a shared
  source for reading a byte slice and a by-value source for consuming
  a value. The float fixture uses both in one round trip with payload
  0x7fc01234. The Lean checks passed in each byte order. All 12 runs
  (C, LLVM and Cranelift, both profiles, shared and specialized) agreed
  with the interpreter. The Rust checker matched 10 model fixtures,
  and all three corpus checks passed with 1,484 cases.
- Added checked proofs that a nonempty array has the product size and
  that the value of a snapshot with a range proof determines the pair.
  The latter uses equality transport and proof irrelevance.
- The [CI run on 4a1b00b5](https://github.com/nikhilgarg28/proverb/actions/runs/52114335827)
  passed the model, incremental and reproducibility jobs. Repository
  checks passed up to the guard against main. The checker cost on small
  grew 5.84% and fill grew 7.61%. The two increases were nearly equal
  in instructions as the exported prelude grew.
- Check the embedded prelude once at load time in a scratch store,
  then reuse that admission only for the shared definition and
  inductive layers. A regression test detaches and corrupts a proof,
  changes a type, withholds a declaration, adds a reservation and
  supplies a bad client. The detached proof and bad client fail
  admission. The four focused tests passed, including JSON and printer
  agreement on the corpus and the prelude numbering check. The
  before and after measurements are pending.
- A byte reader can now declare the source of the memory operation
  as `&[u8]` and quantify only over the result. The Lean signature
  test accepts it and rejects `&[u16]`. The interpreter probe passed
  in both byte orders. A Proverb caller read a u32 at byte offset 1
  on all three backends in dev and release. A separate round trip
  through the consuming operation preserved the NaN payload on all six.
- Proved `Layout.same_array` in the checked prelude. Two element
  layouts with the same size and alignment give arrays of the same
  size at a common count, even at zero or on overflow. Added four
  model cases, including a rejection for unequal counts. The Lean
  build completed 218 jobs. Rust agreed with all seven array-size
  fixtures, and the prelude, printer and JSON tests passed with the
  new count of 1,488 programs.

### Signed bytes in the checked prelude

- Proved the round trip through two's complement. For a signed
  integer in range, the unsigned code fits the full width and
  decoding it recovers the integer. The negative case uses the
  complement of the stored bits, including at the minimum value.
- Lean built 218 jobs. The Rust kernel agreed with all six exported
  cases. The minimum, minus one, zero and maximum pass. A wrong code
  and an input below the minimum fail. The JSON and printer round
  trips and prelude numbering test passed with 1,494 programs.
- [CI on a367ff56](https://github.com/nikhilgarg28/proverb/actions/runs/52124478837)
  passed the Rust suite, model comparisons, compile-time check, incremental
  checks and C reproducibility. The remaining failure was the pull request
  guard against main. Checking c7bade3b locally above the two prerequisite
  branches and main, with the expectation changes allowed, found zero
  errors in 288 changed files. The repository check found zero errors and
  three warnings across 1,191 rules, 2,767 examples and 353 issues.

### Machine steps for a view

- Proved the alignment of each element from the base alignment and the
  element stride. A read lowers to a single raw read of the destination
  width and alignment at its byte offset, also for readers with padding.
- Proved that a write lowers to one raw write at the destination
  alignment. It leaves the block's tag, exact type records and bytes
  outside that part unchanged. The original run is still readable, and
  the destination reader sees the value written. This covers a write
  spanning several source elements as well as part of one.
- `lake build Proverb.Machine.ByteViews` passed (15 jobs). This is the
  machine argument. The core projections, source accessors and generated
  code remain to be connected to it.

### Indirect access in C

- The C11 backend uses `memcpy` for the value of an indirect access,
  including a forwarded loan or a slice element. Taking an address for
  another loan still points to the original storage. The generated file
  needs no special aliasing flag.
- Tested a write of a word, a write of half of it through another pointer,
  then a read of the word through the first pointer. The compiled C must
  give the result of the same two writes by `memcpy`. With the system C
  compiler at `-O3 -fstrict-aliasing -fno-inline`, the new test passed.
  Replacing the emitter by its parent version made the executable fail
  the comparison.

### Coercions and the logical part of memory

- In `Proverb.Coerce`, a nominal part has its own encoding. The
  sequence of fields of an array or slice concatenates those of its
  elements. A proof wrapper adds none, and neither does an array of
  length zero. Equal parts give equal sequences for any such encoding.
- `Proverb.Machine.Coerce` applies this once to bytes, including
  provenance, and once to logical fields. Given a representation of
  each type by these encodings, the ordinary decoder round trip proves
  that a read as the other type succeeds. The return condition gives
  the same fact after a write. No permission is copied.
- `lake build Proverb.Machine.Coerce` passed. In a separate copy,
  replacing the original logical fields with an empty record prevented
  the read proof. This checks the consequence of the matching rules.
  Generating those matches in the compiler remains open.

### Runtime checks of borrowed runs

- `Proverb.Machine.ByteCuts` cuts the source at the first aligned
  element. The middle consists of complete groups of elements of
  both types. The proof accounts for all source elements and proves
  each destination read from the bytes in the original block. A
  successful checked view gives the length, alignment and a read of
  those same bytes. The proof assumes the checker's equivalence to
  validity. It does not infer invalid bytes from a failed address test.
- `python3 run-tests.py byte-cuts` passed. The test compares 8,800
  cuts with an exhaustive search of subranges and exercises 26,400
  combinations of runtime checks at offsets 0 through 15. Supplying
  zero in place of the observed address made the test fail at address
  33 for an empty slice with a two-byte stride. These are model tests.
  Lifetime lowering and tests against native code remain to be done.

### Readers and consuming conversions

- Added the executable readers in `foundation::mem`, including the UTF-8
  test, and the generated readers for records and tagged payloads. A
  record test reads only the preceding fields it uses. Its proof has to
  give both directions of the field's condition. The tag selects the
  payload before its fields are read.
- For a repeated field the layout calculation used by the proof has to
  keep its form through substitution. Otherwise the evidence checked for
  `[T; N]` and the evidence obtained for `[u8; 4]` disagree, even though
  their sizes at that instance are both four. Kept the structural
  calculation for those bindings in the kernel.
- Added `IntoBytes::transmute` and the proof steps for a producer and
  an all-bytes reader, for parts, and for bounds on a tag, a boolean or
  a character. The test with two booleans needs the bound on the right
  as well as the left of a conjunction. Integer sums use the target's
  byte order in the generated primitive implementations.
- Compared 8,167 reads of 528 types with the Lean reader and the
  independent decoder. 1,114 succeeded and 7,053 failed. Also compiled
  and ran the generated checks on the host. The numeric conversion test
  tries every pair of equal-width numbers, including signed zero,
  signalling and quiet NaNs. It returned 42 in dev and release on C,
  LLVM and Cranelift. So did a representation copy from offset one.
- Cross-compiled C for s390x, linked it statically with GCC and ran it
  under QEMU, once with native 128-bit integers and once with the
  portable pair of halves. Both printed `89abcdef`, `1234abcd` and
  `0102030405060708090a0b0c0d0e0f10`. Reversing the members in the
  portable declaration reversed the halves of the last line. CI runs
  both versions.
- Inspected three conversions in C output compiled by Clang at
  `-O3 -fomit-frame-pointer`, keeping an out-of-line copy of each
  function. On x86-64 the 32- and 64-bit conversions take one move
  apiece and the 128-bit one takes two. On AArch64 all three are a
  return. The 32-bit result is in a general register in Proverb's C
  representation. The Rust comparison uses a floating-point register
  and a move into it. Neither emits a call to copy the bytes.
- Re-ran the marked rejections. Thirteen more errors are reported on
  their marked lines, including all three guards with no bytes. No
  previously reported error stopped being reported. Two still stop
  early. The over-limit round trip needs the general uniqueness law
  and the excessive slice length needs the proof of its bound.
- Ran the 112 accepted programs in the five affected directories
  through erasure. Fourteen leave the gap list, including a padded
  record, the zero-width unit field, the two boolean fields, the
  generic target and both sides of the Unicode surrogate range.
  The homogeneous generic writers still need the case where the
  outer layout is too large. The two examples with views of a
  record or of text wait for the view operations.

### Pointer tags in the machine

- Proved the round trip for every mask and word width. A tagged word
  keeps the block and the identity of a zero-sized cell as provenance.
  Its offset and tag are recovered from the bits. The proof does not
  require different blocks to have different base addresses.
- Proved the arithmetic tests for low and high masks. Checked a high
  tag, a noncontiguous tag on a null pointer, and two locations with
  equal addresses after the address calculation wraps. Replacing the
  identity with zero broke the proof and both equal-address tests.
  `lake build Proverb.Machine.Tagged` passed after restoring it.
  This is the model step. The backend tests still have to follow.

### CI on 41521a2e

- Clippy passed and the Rust suite ran 1,894 tests. Two failed.
  The call that takes a struct through a pointer still returned 7 in
  both modes. Its C test looked for a typed load before the call.
  Check that the byte reader supplies the local and the call still
  takes that local.
- Reproduced the other failure with Ubuntu 24.04's GCC
  13.3.0-6ubuntu2~24.04.2. The unchanged `tuple-of-places` program
  returned 1 at `-O2` and `-O3`, and 22 at `-O0`. The same C gave 22
  on Debian GCC 13.3 and 14. Disabling strict aliasing did not help.
  The failure depended on fortified `memcpy` and went away with
  `-fno-tree-fre`.
- Emit indirect stores through a loop over unsigned characters. The
  source is a distinct typed local, so even a self-assignment reads
  the old bytes first. Ubuntu GCC now folds the entire program to
  returning 22 at `-O2`. The strict aliasing test still passes on
  both Ubuntu and Debian. No build flag or source verdict changed.

### CI on 4d46bfaf

- Clippy passed. Of 1,917 Rust tests run, 1,907 passed and 10 failed.
  Six more were skipped. Neither C regression from 41521a2e recurred.
- Seven failures stopped at `foundation::mem::read_byte` with a
  replacement standard library. The two byte loads in the scalar and
  UTF-8 readers used brackets, which call `std::ops::Index`. Use the
  same element projection as the slice accessor. The Core checker
  still requires a proof that the index is in range. The replacement
  library tests exercise this dependency without changes to the tests.
- Two generic record readers failed to prove a generated obligation
  (P0312). The call to `first` on a boxed point failed Core's bound
  evidence check (P0907).
- The model exported 1,494 programs and the check of the working tree
  failed. Print the affected paths on failure so the next run shows
  which programs differ.
- Against 6537054e, the package used 19.46% more instructions in name
  resolution and 9.40% more in type checking. Both exceed the 5% limit.
  The small and long Core checks used 36.87% and 11.04% fewer.
  Proof filling used 48.38% fewer. The standard library check cost
  4.46% more per line.

### Array loans, writing through views and zero values

- A borrowed slice supplies the bound on its byte length. An arbitrary
  logical snapshot does not. The limit is a Foundation constant chosen
  for the target's pointer width, even with an empty replacement std.
  Keep the ordinary folded layouts for field bounds, and preserve the
  structure of layouts in associated bindings and named snapshots.
- Both generic reader regressions now pass, as do the isolated library
  proof test and all seven driver regressions from the run on 4d46bfaf.
  The last group includes the boxed point, which returns 42.
- Added shared and exclusive array loans, including zero-width elements,
  and checked the address and length of the original run through erasure.
  Two executable examples agreed with Lean in 12 native runs. The
  generated view tests also agreed on six seeds with GCC and Clang in
  72 native runs, including the sanitizer builds. CI requests 64 seeds.
- Zero constructors now prove the selected variant's fields and the
  record's proof fields. The driver tests include a bad proof field and
  a conflicting borrow. The Lean kernel tests and local runs of the
  zero and nested-view tests passed.
- On 2e3297a2, the compile-time gate measured +19.44% for the package and
  +9.37% for types. Local profiles show the extra generated declarations
  in both stages, including the cost of parsing their token streams.

### Returning the source after a failed check

- The ordinary body of `IntoBytes::try_transmute` checks the borrowed byte
  slice, proves that it contains the receiver's bytes, ends the loan, and
  either consumes the source or returns it. The proof of uniqueness now
  covers the remaining fixed-width scalar types and target words.
- As for Option, std re-exports Result from Foundation. Its inherent
  method `or_abort` uses the same sealed Abort permission and primitive,
  now re-exported too. The entry still receives the roots from std.
- The bool, tagged enum and vec push examples check. Different sizes
  still fail with P0312. The enum test runs on all three native backends
  in both profiles. It ignores the unused payload, rejects a bad
  boolean and an unknown tag, and verifies both bytes on each failure.
  The empty replacement std also passed the library check.

### Exported layouts and array loans

The model job on 2e3297a2 ran 43 Lean executables, the random layout
comparison, the byte reader comparison and the s390x test successfully.
The clean-tree check identified 52 pairs of stale exports. Regenerating
all 74 declared-alignment and target-layout programs with Lean changed
only those 52 pairs. Every verdict, error and proof fill stayed the same.
The five new loan and view fixtures exposed a missing serde name for
`core.check.array-loan`. After fixing it, the Rust prelude, printer and
JSON round-trip checks passed on the 1,499 programs.

### Source examples through 41ef7e3c

Rebuilt the test harness in a separate checkout of 41ef7e3c. In
`bytes-class`, `coerce`, `fn-contract`, `layout-repr`, `transmute` and
`types-slice`, 20 of the 48 recorded gaps now pass through erasure
(117 positive programs checked). Of 173 error marks, 14 more now report
the intended code on the intended line. None went backwards. The
remaining gaps include the generic round trip, checked lifetime views,
coercions, owned memory, tags and reading a union's common bits. These
counts include examples from earlier RFCs in the same directories.

The repository job on 2e3297a2 ran 1,917 tests. Its ten failures are
the same seven build commands, two generic byte readers and one
library proof test as on 4d46bfaf. All ten passed locally with the
fixes above. The next CI run still needs to verify the full suite.

### Address observations

The numeric address is the base of a block plus its byte offset, reduced
to the target word width. The block and offset are still available
separately through the location. Observing a number gives no way to
construct a pointer. An absent pointer has numeric address zero.

A run taking the difference of two addresses in one allocation returned
12 in the model before and after erasure, in both byte orders. The
differential runner checked all six native runs. A second program
allocated aligned storage, observed its address across a cast and freed
the original pointer. It returned 42 on C, LLVM and Cranelift in both
profiles. The printer, prelude and JSON round-trip tests passed for
1,500 programs.

### Cost of resolving derives

The 20-copy name-resolution case used 8,282,825,779 instructions on
6537054e and 9,958,228,370 on 4d46bfaf. With the parser and derive
changes in 8eba4b23 and the address and view work in progress, the same
Callgrind run used 9,506,993,810 (+14.8% over base). The single-copy
type check went from 4,638,741,512 to 4,924,540,864 to 4,804,977,001.
These targeted runs use the package from the benchmark. They still
leave the cost of the code emitted for each field to investigate.

### Checked lifetime views

Both shared and exclusive views check alignment, byte extent and the
target reader. A zero stride on a slice fails even at length zero.
Sized unit still has a well-defined extent. Exclusive failure returns
the original loan. The relation on success witnesses the byte sequence
of both snapshots, including representations that a value comparison
would lose.

The Lean executable passed 8,800 slice cuts and 26,400 view checks.
A native offset and length sweep (16 by 34) and an exclusive write and
failure test each passed in both profiles on all three backends. All six
focused driver tests passed after fixing the source stride check. Among
the six litmus directories above, three more positives now erase and
the failed projection reports P0312 at its mark. All 173 marks stayed
the same or improved. The four type and coverage snapshots passed.

### Measured cost through 8ab6dcc3

The four new entries in perf/log.jsonl are the small and long cases
before and after sharing checked prelude definitions. With one worker,
56b51bbd to a367ff56, the small case went from 252,867,077 instructions
to 143,116,884, the long from 795,026,193 to 683,700,290. Each long
case has "+changes" because the preceding small case had appended to
the log. That log is the only change in each checkout. A workspace
restart interrupted the first after-long run. These are the complete
runs on the same CPU model. Use instruction counts here, since elapsed
times varied with load.

In the separate name resolution comparison above, sharing two field
proofs in generated readers brought the 20-copy run to 9,367,236,652
instructions (+13.1% over 6537054e). All five targeted reader tests,
including generic layouts, guarded fields and ignored padding, passed.
The four type snapshots and the 118 positive programs and 173 marks
in the six directories had no regressions. The CI gate on 283d9141,
before these changes, reported +19.93% for name resolution, +9.92%
for types, +4.58% for std per line. Both package rows need more work.

### Aligned lifetime cuts

The two align_to methods follow the cut proved in Machine.ByteCuts.
Find the first aligned address in source steps, then take whole groups
of size b / gcd(a, b) in source elements. This avoids multiplying the
two strides. A zero stride leaves the source in the prefix. Shared
references carry a proof of cut_model via the snapshots of the three
ranges. Exclusive references come from two disjoint splits. As with
try_view, the trusted step extends the loan of the tested place.

All four new driver tests passed. The three executable examples returned
42 in both profiles on C, LLVM and Cranelift. They cover 16 starts by
34 lengths, three-byte elements grouped into two-byte elements, an empty
middle for a slice of units, and writes to each of the three pieces.
Making the model use alignment one for every cut failed at address 33
and length two for a two-byte target. The new positive example checks
the returned proof. The bool rejection now reports P0225 at its mark.
The six directories have 119 positive examples, still with 25 gaps,
and 173 checked marks with no regression. Clippy passed on all targets
of the workspace before adding the driver tests.

### Structural type identity

The same_type intrinsic compares the same tree of keys as typeid.
This distinguishes a signed from an unsigned word, names from each
other even on records with identical fields, and lengths and const
arguments from each other. The logical term for an array or a const
argument was missing the key of its length. Generic callers that pass
open arguments to the intrinsic specialize, including through calls
to other generic functions. A shared layout witness alone would lose
the distinction.

The new model program agreed before and after erasure and in all six
native runs. The three driver tests passed. Two more reject marks
report their code at their line and the Vec comparison now erases.
The example that uses the result to coerce still needs that operation.
The prelude, JSON and printer checks passed on 1,501 programs after
updating the count for the new one.

### Checking the integer readers in Lean

On 283d9141 the comparison of the library with Lean ran out of time
on decode128. Replacing one large arithmetic proof by a chain of
congruences for the weighted digits got past it, then the last four
judgements of read_code64 timed out. Prove the same chain separately
from the code that reads the bytes. No time limit or trusted assumption
changed. Locally, xtask diff-library accepted 4,632 definitions, 345
inductive types and 12,049 judgements, with 13 declarations unfinished,
and rejected both wrong definitions. Both library snapshots passed.
The local pr-check against the stacked base reported no errors with
the 12 expectation changes allowed.

### Comparing the parts of two types

The comparison in Core records the row taken at each step, including
which side loses a wrapper or joins an array. It tries the later rows
when an inner comparison fails. Classification uses the declaration,
and lookup at a call uses the module boundary that gates opening the
record. The Core and Lean formats keep the chosen field position.

All five matcher tests passed. One lists the parts of 10,000 generated
pairs separately, with nested wrappers around the arrays and their
elements, and compares both directions for one join or cut. The others
cover proof-bearing common wrappers, private fields in a sibling
module, units passed for a type parameter, empty groups, overflow and
facts supplied in either direction. These test comparison only, before
the call obligations and the backend tests. The Lean exporter, runner,
erasure and library comparison executable built. The prelude, printer
and round trip agreed, and workspace Clippy passed with warnings denied.

### Parsing generated declarations and resolving a single name

Store the token cursor at an open event so a close finds the final
token directly. Resolve a bare name without setting up a walk through
modules. The diagnostic for a module used as a value is shared. The
20-copy Callgrind run took 9,215,881,470 instructions, down from
9,367,236,652 and still 11.3% above the base. The resolver unit tests
and all tests in the syntax and formatter crates passed.

### Rust CI on 283d9141

The run completed 1,926 tests with three failures. Test the path of
Abort in the trust report as a declaration in foundation::perm. The
client still imports it through std::perm. Check the two P0297 messages
including the name of the offending field. The additional source file
in the library moved the fixture file IDs from 65 to 66. Two snapshots
also name the new home of Abort and one now has the typed tree for the
Pair model constructor. No program, error code or rejection changed.
The trust-report case, the byte-classes UI case and the full typed-tree
fixture test passed on rerun.

### Calling Coerce and running it

The four relations are opaque. At a call, the model and Core compare
the two types before search. They consult visible fields and facts
already in scope, check the target's proof fields and prevent writing
back through a source whose invariant could be lost. The mismatch
diagnostic names the inner pair. This step handles direct guards and
the length of corresponding slices. Obligations under binders and the
remaining equations on results still need work.

Coercion has its own memory operations. It preserves typed cells,
including pointer cells. A reference retains the original data address
and changes a slice length by the group count, never by dividing byte
sizes. The descriptor of a newtype around text travels by value. The
model's two triples of units become six units and then three pairs.
The six backend runs on this case agreed with the model. Eight driver
tests passed, including both profiles on C, Cranelift and LLVM for
zero-sized parts, a text wrapper, mutable regrouping and a generic call
guarded by same_type. The Lean build included the kernel tests, both
runners and the library checker.

Of 119 accepted programs in the six affected directories, 104 now
reach erasure. The only remaining positive coerce gap uses Vec.
The empty Vec negative case also needs that method. In the empty-array
negative case, RFC 0101 rejects the bare `prove!(_)` with P0270 before
the intended P0312. A separate run with just `_` reached P0312.

The owner allows a documented compile-time-change exception if the
measurements still call for it after optimization. Keep collecting
the stage costs and record the explanation on the pull request.

### Reaching the empty-array proof obligation

With the owner's approval, wrote `_` in place of the bare
`prove!(_)` in coerce/empty-arrays-say-nothing.reject.prvb. Its claim
and expected error P0312 are unchanged. The type checker now hands
the goal to Core, and the marks test records P0312 as reported.

### Coercion inside a contract

Compare the exact type arguments selected by an entry, independent of
their order. Inspect the end of an implication or quantifier. Rebuild
its binders around the obligations for its elements. Give back the
original relation and the equations for fields, matching sequences
and one level of grouping. Each index has a proof of its own bound.
Only a loan supplies the bound on the byte count, even when a caller
passes the very same snapshot to an ordinary generic function.

All eleven coercion driver tests passed. The generic helper, projection
and cut cases ran in both profiles on all three backends. The cases
without the element proof and without a real loan failed with P0312.
Workspace Clippy passed. The Lean suite now checks a private field,
a wrong array count, the two length obligations and a quantified
entry at reordered parameters directly in the model. The library
comparison through e785b2de accepted 4,636 definitions, 345 inductive
types and 12,049 judgments with 13 unfinished declarations. It
refused the two deliberately wrong definitions.

### Compile-time gate on 3b056a94

The CI counts against 6537054e put package resolution at +11.82%,
types at +8.93%, std per line at +9.70%, short functions at −36.63%,
long functions at −10.77%, source at −9.97%, elaboration at −0.14%
and hole filling at −48.44%. Compared with 283d9141 the package
increase fell from +19.93% and types from +9.92%. The generated
readers and proofs and the checking of the library's byte laws still
have a cost. Documented the owner's exception and applied the
compile-time-change label to PR 914. Repeat the measurements at close.

### Owned memory, exact type records

Machine/OwnedCast.lean models the change to the records separately
from the transfer of the permission. A partial conversion changes
the exact type at each initialized cell, preserves the ghost and its
holdings and leaves the other cells alone. The key includes the cell
index at stride zero. With the source encoding and matching parts,
observing the destination gives the destination value.

Recasting a carve changes the keys as well as the types. Validity of
the live prefix suffices for reading every target element, including
one with padding. Spare capacity stays uninitialized. Records outside
both sets of keys are unchanged, as are the raw block and its tag.
Retiring only the old plain records preserves the holdings. Lean
checked these proofs. Omitting the change of type in a separate copy
broke the proof of coerce_full. The std permission operations and
container methods still have to be connected to these results.

### Generic laws and full cell permissions

The two directions of a match, the layout equations and the two
element laws travel together in `coerces`. A pair with the same parts
is a unique image in either direction. The witnesses remain private,
keyed by the exact types. All six named laws are checked logic
functions. The client in coerce/laws uses the laws without seeing a
field. The bound for each index is explicit on both lists in
`parts_each`, whose conclusion already equates their lengths.

The machine steps for changing records have no run-time data. Both
Core checkers require erased by-value permissions, including the
carve for a recast. The Rust test rejects a borrowed input, a missing
carve, a call that is not erased, and data in either direction. Lean
also rejects interchanging the signatures or dropping erasure.
`heap::coerce_cells` casts the pointer separately and transfers the
full permission. A trusted declaration that returned Grants in Heap
would violate env.birth because it contains a sealed Corp claim. The
operation on records is a memory primitive, like taking and storing,
and the restriction on trusted declarations is unchanged.
coerce/cells-prefix checks a conversion beside the untouched suffix.

The run at 3b056a94 passed 1938 of 1942 Rust tests. The four failures
now pass locally. The pointer test asks for the block address, Exists
comes from the prelude, and the recorded diagnostics use the same
mode as their Cargo test. An earlier local helper collected locals in
that test and recorded three extra P0225s. No decided program or
expectation changed in those fixes. Workspace Clippy passed with
warnings denied. Before the new permission operations, the kernel
suite passed 1218 programs and diff-run compared 480 programs in 3522
backend runs with no disagreements (67 skipped, 30 policies refused).

### Box and a full singleton

Box now unseals its full cell, changes it through the one-element
case of coerce_cells and seals it with the new value. The element
law identifies that value. The equations from coerces_layout let
the checked body reuse the same Spent, issuer and receipt. No call
to the allocator or instruction to copy an element is needed.

The new example reads 41 through the newtype, writes 42, converts
back and consumes the box. It returned 42 on C, LLVM and Cranelift
in both modes. The 173 diagnostic marks in the six affected groups
and the known source gaps for 122 positive examples are unchanged.
The prefix example now imports Goal directly. The standalone driver
accepted the qualified annotation but testkit resolved the proof
parameter differently. Both now check it. The earlier kernel run
also finished its JSON pass, 1090 of 1090.

### Incremental method lookup

The incremental job at 373a0399 opened nine standard function headers
on the fresh method edit. Five were opened solely to look up the
declarations of lend, lend_mut, coerce, coerce_ref and coerce_mut for
the revision key. The image directory already records those locations.
Use them directly, keeping the same unshifted identity for local rows.
The typed-image test checks every location against the full index,
including the appended row and a missing row, and records zero decodes.
It passed. The eight-header limit stays in place.

### Vec, model methods and recutting a run

Vec::coerce_inner opens a LiveRun, transfers the full grants through
coerce_cells, and proves by induction that each live element corresponds
and each spare slot is empty. It reuses the pointer, receipt, capacity
and spare count. The new normal and zero-size programs exercise pop,
push, conversion back and release, including a generic transparent type.

The empty-vector example in the RFC stays as written. Chapter 5 makes
a place in a proof denote its model. Vec now declares the sequence of
its element models, and the two forms of the call, v.len() and
model!(v).len(), both select Seq's logic method. Vec::model_len connects
it to the list of snapshots. Both construction and runtime length give
the matching facts. The model omits capacity. Calling capacity in a
proof still reports P0230. An implementation may repeat the type's
bounds, including inherited ones. Lean and Rust both apply a model to
the bound witnesses its snapshot uses, in snapshot parameter order.
This matters for the issuer of the receipt. Method selection uses no
collection name. See also issues/heap-library-litmus.md. The accessor
and alias clients now reach their separate update, indexing or range
gaps. The decided programs and their expected outcomes did not change.

A bounded list of snapshots can now form a slice snapshot. The length
proof is an argument to the pair constructor in Core. Heap and Vec
share one definition of the values in live slots. The checked recast
wrapper keeps the address and changes the full grants and Spent at
once. Its private erased operation corresponds to recast_run. The next
step is to use that wrapper in the two owners.

Checked the standard library, both model bound tests, all 17 driver
tests for coercion and models, four typed inventories, 258 marks and
169 positive programs in the ten affected groups. The original
empty-vec-size now reaches P0312 at the call. Clippy passed on all
targets and the Lean tools built. The 4096-function method edit
from the incremental job passed check_timeline on all six AOT and
Jitter samples, with four headers decoded each time (limit eight).

### Recasting a box

Box::recast takes a valid encoding of a value of the new type, with
the same nonzero size and alignment. The heap singleton adapter uses
the run operation with one live cell. The proofs connect the single
value to that slice's encoding and recover the read of its one
element. The box keeps its allocation, address and allocator receipt.
The allocation alignment is recorded for both filled and vacant boxes.

The new program reads a u32 as an i32, writes through that box and
takes the u32 back. It returned 42 on C, LLVM and Cranelift in dev and
release. The driver also rejected a zero size, a change of alignment,
a change of size and unconstrained bytes for bool. Checked the library,
three box tests, the four typed inventories, 258 marks and 170 positive
programs in the affected groups. The mark and gap lists did not change.

### Recasting the live prefix of a vector

Vec::recast uses the live slots' sequence of bytes. It requires nonzero
strides, the same alignment, divisibility of the live bytes and validity
when the bytes fit. Vec and Parts retain the erased allocation bound.
This proves both multiplications safe and discharges the slice length
bound without asking the caller. The allocator, receipt, original
alignment and byte count survive the change in stride. A spare byte
that cannot be given to an element returns the original vector.

A hole for the implication from fits to valid may now use the partially
applied FromBytes law. Its domain and conclusion are checked against
the entire goal. A weaker premise and arbitrary bytes for bool both
remain rejected. No Vec name or special case was added to the compiler.

Both original mem.recast examples now have their decided answers. The
new programs check an RGB buffer as bytes, failure with three live bytes
and four allocated, and a zero-capacity vector growing before and after
a second recast. The test allocator checks requested sizes and alignment
at allocation. At free, Raw carries the same location and size in Bytes
and Receipt, and the allocator checks the receipt's alignment against
the original block in a proof. This part is erased. The machine free
operation receives just a pointer.

C, LLVM and Cranelift returned 42 for all three in dev and release.
All 24 driver tests passed. Reran the growth test with the checked
allocator, the typed inventories and the positive gap scan after the
test change. Checked 258 rejection marks and 173 positive programs
across the ten affected groups. Workspace Clippy passed with warnings
denied.

### Pointer tags in one word

Tagged carries an optional pointer at run time. Its original pointer
and the tag are logical. The mask is a constant parameter. The Lean
machine proof separates provenance from address bits, proves recovery
for an arbitrary mask and gives the arithmetic forms for high and low
masks. The source interpreter and both erasure strategies recovered a
pointer, used it to access memory and returned the tag for masks 7, 5
and the top bit.

LLVM uses a non-inbounds byte offset and llvm.ptrmask. In release IR
for callable low and high mask probes with a variable pointer, both
instructions survived and neither probe contained inttoptr. C updates
the object representation of the pointer with unsigned bytes. Cranelift
uses word operations. A tag on None, a low tag, a high tag and a mask
with a gap all returned 42 on all three backends in dev and release.
The live probes changed a cell through the recovered pointer and read
it through the original.

The original tag examples pass, including P0312 for an oversized tag.
All four tag driver tests and workspace Clippy passed. Checked the
typed inventories, 258 rejection marks and 175 positive programs.

### Low bits from a grant

Machine.Tagged.grants_aligned proves that alignment of the allocation
base, the first cell's offset and the machine word modulus suffice.
Grants::aligned borrows the run and requires the same location and a
positive count, at any fraction. The private machine operation erases.
Both Core checkers reject an ordinary runtime argument in place of
the borrowed permission.

The empty run test reports P0312. The live program uses the grant for
the low two bits without inspecting the address. A separate helper
worked with an inferred tag bound. In the full allocation branch the
direct call needed an explicit proof that 2 < 4. With that proof it
passed the driver test and returned 42 on C, LLVM and Cranelift in dev
and release. The four typed inventories passed, with 259 rejection
marks across the ten affected groups and no new positive gaps.

### CI on 83d23aa2 and fixes after the pointer tests

Incremental and reproducible builds passed. The repository test job
ran 1,960 Rust tests, with 1,953 passes and seven failures.

Four tests counted 1,502 exported programs against an outdated
constant of 1,501. Kept the equality check and counted the tracked
programs excluding the prelude. The printer, JSON round trip and
serial checker passed locally. The standard library test passed with
the unused proof binder in singleton_valid marked as implicit.

The coherence diagnostic points to Vec three lines later after the
addition of its model. The package resolver test passed with that
location updated. The litmus resolver no longer reports 22 missing
imports under coerce. On this branch three pointer-tag programs also
find their imports. Replayed resolution for all 25 and for seven new
programs before removing those entries.

### Reading common bytes in fixed unions

The Lean machine's common read requires coverage in each variant and
a separate validity proof for the destination. The Core checkers
intersect the visible data ranges of the variants and track whole
pointer words separately. The relation carries both exact types.
Equal layouts alone would let u64 stand for usize on a 64-bit target.
A zero-byte read needs no address calculation. The source interpreter
follows the active payload. Both erasers copy the selected storage,
using a pointer temporary to observe a word as an address.

The four decided union examples pass. Added two runtime examples and
two refusals for padding and bool validity. The programs cover a number,
a pointer, Some and None, and a field in a nested array. All twelve
C, LLVM and Cranelift dev and release runs returned 42. So did the four
C runs with GCC AddressSanitizer and UndefinedBehaviorSanitizer, with
both libraries verified in every executable. Both driver tests and
both Rust range tests passed. The Lean union test passed in the source
interpreter and after both erasure policies. Workspace Clippy passed.

The reader proves common_len. Opening common_bytes to the equations
for each variant is still outstanding. A sparse array requiring over
1,024 separate ranges currently leaves the coverage question open.
The preceding full kernel run through pointer tags passed 1,218
programs and 1,090 JSON round trips. All four corpus tests that failed
in CI on 83d23aa2 passed locally, including the parallel comparison.

### Build refusals in the litmus harness

The driver was already refusing Block<100> at build time. The test
harness stopped after Core, before the bad alignment was encountered.
For a P0901 mark it now runs erasure, keeping the statement origin to
check the line as well as the code. All seven such marks report the
expected error at their exact line, including line 11 of the align
parameter example.

### Float equality and the representation

Logical capture maps the two signs and all payloads of a NaN to one
code, preserving the other bit patterns including signed zero. A
snapshot retains all the bits. This implements the strict equality
needed for bytes.value. It leaves arithmetic and IEEE comparison
outside this change.

Checked f32 and f64 with distinct NaN payloads, both zeros and both
infinities in Lean. The driver proves byte equality from snapshot
equality, rejects the same claim from model equality with P0312 and
preserves the NaN payload in all six runtime configurations. Both
driver tests and workspace Clippy passed. Of 261 marks in the affected
directories, only the float example changed from the preceding check.
The remaining RFC 0111 diagnostic gap is the generic round trip over
the size limit.

### One value per successful read

TryFromBytes now carries the uniqueness proof. The public reads_one
lemma projects it, including for an abstract element type. Array and
slice proofs compare the snapshots pointwise. Derived records compare
the fields and derived enums use the tag to rule out different
variants. The supertrait dictionary has to keep the layout of a type
argument through projection, including the element layout of a slice.
Both Core checkers now use the binding in scope for that comparison.

All 19 accepted derive examples checked. Of the 48 byte-class driver
tests, 47 passed together and the remaining signed tag test passed on
rerun after exposing the word-width arithmetic to the proof. The signed
case ran on all six backend/profile pairs and checked for i686 too.
Removing the layout premise from the new generic test gives P0312.
The Lean kernel built and all four typed inventories were checked.
The over-limit example now stops at the missing reads_bytes import.

A development helper rechecking a client with an unsealed library and
an empty std exhausted its stack on a negative isize tag at 64 bits.
The same input checks with the ordinary driver and an 8 MiB stack.

### Checking the result of Tagged::get

Reproduced the proof-library timeout from CI on 5bf0ebce. Returning the
expanded definition of inside made Lean check the mask arithmetic in
the generic getter. Keep inside in both result contracts as in ptr.tag.
With a concrete mask of 7, the caller proves n < 8 and cannot prove n < 7.

Checked all seven tagged-pointer examples, the four tag driver tests
and workspace Clippy. With the generic read and write proofs also in
the working tree, the Lean comparison went from the same timeout to
accepting the library (4,832 definitions, 348 inductive types and
12,488 judgements, with the existing 13 unfinished declarations).
The two intentionally wrong definitions were rejected. No time limit
or exception changed.

### Reading and writing the same bytes

IntoBytes and TryFromBytes now share the relation between a byte list
and a snapshot. Each writer proves both directions of its equation
with that relation and each reader proves that reads expresses it.
This gives reads_bytes and bytes_read at an abstract type. Combining
the two with reads_one gives there_and_back, with the layout premise
on the original type. A reader alone can still ignore padding.

For a slice, fits at its own byte count reduces to a positive stride.
The checked slice lemma recovers the count by division and proves the
remainder is zero. The compiler passes the element dictionaries to
that proof, including the common supertrait once. For repeated generic
fields a derive uses the same multiples of the stride as an array.

The decided round trip now checks and the over-limit example reports
P0312 at the intended call. The new client test uses FromBytes through
its supertrait and checks a generic slice in both directions. Removing
the positive-stride premise gives P0312. The generic reader test and
the four typed inventories passed, as did workspace Clippy.

### Resolving the proof helpers in an isolated package

The command line checked all 19 accepted programs deriving a byte
reader, while the isolated litmus harness could not resolve the
qualified name of check in a generated proof. It reported P0100
before reaching the proof. Import the proof module once under a
fresh name, then refer to both Goal and check through it.

The isolated front end checked all 19 programs. Lean accepted 4,833
definitions and 348 inductive types in the library with the round-trip
proofs. It checked 12,488 judgements, left the same 13 declarations
unfinished and refused both deliberately wrong definitions.

### UTF-8 evidence in a text snapshot

A text snapshot now pairs its list of bytes with both the bound on
their length and a proof of UTF-8 validity. The validator in the
prelude folds the byte list with the same states as the runtime loop.
The proofs for the empty list and a single step are identities. The
kernel checks that the transition in foundation agrees with the Core
definition even at an unknown byte. No axiom or extra search rule
is needed. A literal supplies a proof by reduction. The length rule
and linear arithmetic project the bound from the pair.

The first inline version exceeded the JSON depth limit. Factoring out
the byte comparison kept the depth at 112, unchanged from before this
change. All three Rust checks for the prelude, printer and exported
corpus passed. The library and the checked slice example built. The
kernel tests exercise raw byte lists as well as literals, including
overlong encodings, surrogate code points, a truncated character and
the two sides of the upper Unicode limit.

The full Lean build of the export, runtime, eraser and kernel test
executable completed. Its exported prelude matches the checked-in
file byte for byte. The isolated harness returned the expected 261
diagnostic entries. All three generic reader, writer and slice tests
that had failed during development passed together on rerun.

### Comparing the generic readers and the order of parts

On the intermediate compiler the full byte-class driver test had 44
passes and five failures. With the round-trip and import fixes all
five reruns passed, including the check that field bounds are available
only in the generated proof. The isolated harness gave the expected
results for 178 accepted sources. There were 17 recorded gaps in other
directories. The result files for positive cases, packages and 261
diagnostic entries were unchanged. Workspace Clippy passed.

Added a runtime comparison to complement the 10,000 type pairs checked
against a list of parts. Twelve examples with a fixed seed vary the
array dimensions and the wrappers around both arrays and elements.
After a join or cut they check each destination element against its
original position. The driver test returned 42 on C, Cranelift and LLVM
in dev and release. Changing only the first expected element in a
temporary copy made the C dev run return 0.

### Sparse arrays in a common range

A padded element can contribute a long suffix and a short prefix.
A read can cross the boundary between two elements exactly when it
stays inside those runs. Compute the position within a cell by the
remainder and check the full extent separately. Keep the two outer
ends of the array so a neighbouring field can join them. A pointer
word still requires one complete, aligned field of its own.

The old 1,024-range cutoff left both 4,097-element examples at P0312.
With this change both driver tests passed, including four refusals
for padding, an out-of-bounds read, a partial pointer and an offset
inside a pointer. The four accepted and four rejected union examples
gave their expected results. The Lean check compared 1,320 ranges in
a billion-element array to a separate byte-by-byte test, plus 16
pointer queries. The focused float, text and sparse checks reported
zero failures. The variant equation for common_bytes is still open.

The library comparison at bb3717f4 accepted 4,840 definitions and
348 inductive types, checked 12,488 judgements, and rejected the two
incorrect definitions. The same 13 declarations remained unfinished.

### Generic float models and the isolated reader

CI on d67225f7 ran 1,976 Rust tests. Three failed and a further six
were skipped. The formatter found foundation/mem/mod.prvb. The
half-reads program stopped at the proof that the converted float
occupied its slot. This affected both the isolated testkit run and
the executable fixture.

The logic passed to a generic function used the identity on a float
snapshot. The kernel already passed the function which preserves
the bits except for the representation of a NaN in the model.
Use the same function on both sides. An intermediate build then
exposed a name clash between the new writer law and Encode::encoded
in the isolated test. Rename the new law to representation_bytes.

The unmodified example returned 42 on C, Cranelift and LLVM in dev
and release. The isolated two_readers_rejoin_before_the_cell_changes_type
test passed. The repository format check and cargo fmt --all -- --check
both passed.
The four typed inventories and workspace Clippy also passed.

### A variant's bytes and a shared read

The Lean machine now proves that, on every covered range, reading
without a tag gives the same bytes as taking a part of the active
variant's representation. The proof allows any choice for padding.
It uses the address in target byte order for a whole pointer. A second
lemma shows that extending and truncating the result to the requested
length preserves it on that range.

Lean checked Machine/Common.lean. Changing the index in the target
address by one in a temporary copy left observe_pointer with an
unsolved goal. Connecting the variant equation to unfold! remains.

### Offsets in records with repeated generic fields

The round trip through a record of identical fields uses a stride.
The validity law names the offset of the field instead. The model
now proves the offset after a prefix of equal fields from the range
of the whole record. The generated proof reconstructs the prefix,
and Core checks the equality at the requested type.

The exported case at two strides passed. Removing the premise for the
whole range made Core reject its companion. The prelude check passed.
The first printer and round-trip runs failed because the two new cases
brought the corpus to 1,504 programs. With the count updated, all three
checks passed. The repeated generic fields test and the unchanged
c-one-type-generic example passed on the compiler using this lemma.

### A vector sum through a view

Compare two functions taking a seed and an element count. Both fill
4,096 words with the seed and sum the requested prefix, returning
zero for longer inputs. The second stores each word as four bytes.
Use an aligned record for the bytes since an arbitrary u8 slice does
not promise the alignment of u32. The count is a parameter so LLVM
cannot choose the number of iterations at compile time.

At e2076e21 with the reader changes in progress, the two x86-64
release LLVM functions had identical machine code, 328 bytes each.
Both summed four lanes at a time with llvm.vector.reduce.add.v4i32.
The new driver test for vectorized reads and the instruction sequence
passed. A C caller checked every length from 0 to 4,097 against
wrapping multiplication, using seed 0x9e3779b9 times (length + 1).
The same caller checked a Rust slice sum (rustc 1.101.0, -Copt-level=3,
-Cpanic=abort, -Ctarget-cpu=x86-64). Callgrind counted 13,314,359
instructions in each Proverb function and 13,325,614 in Rust. These
counts include filling the buffer. The two Proverb functions agree
also on the instructions of the sum itself.

### The Rust suite on f2fc96e1

Of 1,980 tests run, 1,978 passed and two failed. Six were skipped.
Both round-trip examples now resolve the helper they import from
foundation::mem. Remove their two obsolete entries from the resolver
list. The over-limit case still has to fail later, in proof checking.
The other failure was W0003 in the library. Pass the proof of the
index bound to sequence_part, where it is required.

The standard-library check passed locally. Both affected programs
resolved without a diagnostic, and all 140 rows of the updated list
match the output of the full resolver run in CI.

### A proof of validity from a read

Every TryFromBytes implementation now supplies the proof behind
reads_valid, including the implementations for slices and text. A
record uses the reads of its fields. For a checked field, start with
the evidence in the snapshot and transport it to every other reading
using reads_one. A later condition can index an earlier array under a
bound supplied by a previous proof. A numeric element in that condition
denotes the same Nat or Int as in the original proof field. Taking an
explicit snapshot keeps its previous meaning.

The unchanged check-uses-earlier-proof example first failed with P0312.
The generated condition had compared a snapshot of u8 with zero where
the stored evidence was about its model. All 19 accepted examples with
a derived reader now pass. Replacing the runtime test of zero with a
test of one in a copy of the example got P0297 on z. Changing the array
to signed bytes and indexing a nested array also checked.

Seven driver tests passed, including rejection after removing the read
premise. All ten run expectations in the four RFC examples that have
them passed on C, Cranelift and LLVM in dev and release. For an index
of four in an array of length four the reader returned false without
evaluating the next condition. The four typed inventories, the 261
diagnostic entries in the focused comparison, formatting and workspace
Clippy passed.

### Opening an indexed condition in another guard

Adding one more proof field after the indexed test gave P0300. Opening
the condition inside valid asked for the index bound again. When a
logic function already takes a parameter of exactly this type, use
the parameter at the current binders. The kernel checks this term as
it checks the result of proof search.

Both the extra condition and a three-condition example with two indices
into a nested array of signed bytes passed. Changing only the middle
runtime test to compare with one instead of zero was rejected with
P0297. The focused run before this extension produced the same list
of 17 outstanding positives in other features across 178 programs.

### Summing by value

Added a third function to the vectorized sum test. Its slice contains
four-byte arrays aligned to one. The loop converts each element to
u32 with transmute before adding it. The driver test checked the
sequence of optimized LLVM instructions and the vector reduction for
all three versions.

On x86-64 at 54a4b36f, the by-value version compiled to the same
328 bytes as the original word sum above. The same C harness checked
all 4,098 lengths against wrapping multiplication and a Rust sum using
u32::from_ne_bytes. Callgrind counted 13,314,359 instructions for
Proverb and 13,325,614 for Rust, including buffer initialization.

The library comparison for 094cad07 included reads_valid and 21
declarations of sound. Lean accepted 4,872 definitions, 348 inductive
types and 12,488 judgements. Both wrong definitions were refused. The
13 arithmetic declarations in lean-unfinished-judgements.md remain.

### Opening the bytes of a fixed union

An observation belongs to the declaration of the union, indexed by its
snapshot. Instantiate it at the source type, including through calls of
generic functions. Both kernels check the function's type. The two new
kernel programs differ in the type of the snapshot the function takes.
The second, which would use the observation of a different type, must be
refused even when the two layouts agree.

For a payload with a writer the equation selects part of its bytes. For
a pointer word it selects the digits of its own address. The choice of
variant is made on the snapshot and adds no tag to the runtime value.
Where there is no equation, use the original opaque observation. A list
of zeros would prove a false equality between unrelated snapshots.

Eight focused driver tests and five pointer and union tests passed.
These include opening a generic union, removing the padding of the
result within bounds, and refusing a shifted read, another pointer's
address and the false equality. The four typed inventories and the
diagnostic checks passed. Workspace Clippy found two test declarations
missing the new optional field. After fixing them it passed with
warnings denied.

### A handwritten implementation in the CLI

All 84 RFC 0111 rejection marks were reported on their lines, but
running the same programs through the driver reached the intended
error in only 83. In written-by-hand the method signature exposes
the private File. The resolver reported P0105 and the driver stopped
before type checking could report P0223 on the implementation.

When the only resolution errors are about exposed signatures, all the
names have resolved. Type check then, retaining both sets of errors
and stopping before elaboration if either stage failed. The driver
test checks this case and a program whose only error is exposure.
It passed. Typecheck, check and build all refused the original with
P0223 on line 12 as well as the signature errors.

### Choose a byte order before collecting names

The resolver inventory used to see both target definitions of one in
bytes-class/byte-order.accept.prvb together and record P0101. Select
the host target's declarations first, keeping the parser's diagnostics.
As before, validation of the attributes themselves belongs to the full
pipeline tests. Resolve the library once and each client beside it, as
the type and testkit suites do. The complete resolver inventory passed
in 24.56 seconds. That one P0101 left the list.

No RFC 0111 acceptance is left in the name or type error inventories.
There is one resolution record for a rejection and 35 type error records
for rejections. They test the actual errors at those stages. All 84
rejection marks in litmus_marks.txt are reported, the passing status
that litmus/README.md specifies and cargo xtask coverage counts. Keep
those passing entries. Removing them would fail the stage comparisons
and leave the marks out of coverage.

### Common fields inside a payload

A fixed record may have no writer because it has padding. For each of
its visible data fields the observation uses the writer or descends
into the field. Place each result at the field's offset, then round the
record to its stride. No fact about common_at changes. A range through
padding is still refused. A list recursor visits the elements of an
array with one copy of the equation. For a nested fixed union, select
its own active payload. For a nested enum with a stored tag, use that
tag's digits in the target byte order.

All seven focused driver tests passed, as did the four typed inventories
and the marked errors. The tests include an array of 4,097 padded
records, a tag of 91 rather than its ordinal, and an inner union with
a four-byte payload. Shifting a field one byte into padding, using the
ordinal, or using another payload each gave P0312. With padded fields
now readable, the test for a wholly opaque arm uses an ordinary record
without a fixed layout or writer.

All five core corpus tests passed, including checking, printing,
round-tripping the exports and comparing parallel checking with serial
checking. The sysroot test for optional binary fields passed as well.

### A readable field next to an opaque field

A record can have a common first byte and no representation equation
for the next field. Previously the missing writer hid both. For just
the unknown part, keep common_bytes of the field's snapshot at its
own size. This also keeps the observation of a nested union's unknown
member opaque. Neither case supplies a proof that the field is readable.

The equation for a pair of u8 and a record with no repr failed with
P0312 before this change. It passed afterwards. Replacing the second
field by zeros still gives P0312. All eight targeted tests passed,
as did workspace Clippy, cargo fmt and the Proverb formatter.

On d65e2975 the test with both layout oracles passed on all four
targets. The type, mark and positive checks covered the same cases
as before this extension. The local comparison against the combined
prerequisites and 6537054e passed with the expectation flag, 507 files
and 13 expectation changes. Against main the stacked design and build
still fail the guard. The repository check reported 1,191 rules,
2,784 examples, 353 issues, zero errors and three existing warnings.

### Explaining a private coercion boundary

The package test for a private transparent field reached P0312, but
the diagnostic named only the two types. When field visibility stops
the comparison it now also names the field that would have to be
opened. It does not print the hidden field's type. The package still
fails on the marked call and now identifies `n`. The driver tests for
both directions and the existing nested mismatch passed, as did
workspace Clippy.

### Running the ten specified outcomes in Lean

The interpreter and specialized erasure returned success on all four
programs. Sharing and the threshold policy first stopped while linking
std::vec::pack_run. The call to the erased heap claim contains a type
parameter. Like the compiler, the model must skip both the shared ABI
and the write of the erased result, even for a dynamic destination.

After the fix all four modes returned success for the ten checks in
the four programs. Each entry point returns the index of the first
failed check, or zero. The same checks passed on all six native
backend and profile pairs. The new focused test returned 42 directly,
specialized and shared, including a call returning unit and one with a
generic destination. The kernel test executable rebuilt. The instance
comparison passed on 891 Core programs and 260 source programs.

CI on f2fc96e1 reported 18 differences in type checking at each
pointer width. Rechecking those in the reference is still in progress.

### Closing measurements on 5e91e9d8

In [the CI gate](https://github.com/nikhilgarg28/proverb/actions/runs/52243693257/job/161559024016)
with the exception label removed, Callgrind gave these counts.

| Row | 6537054e | 5e91e9d8 | Change |
| --- | ---: | ---: | ---: |
| Short functions | 233,592,343 | 151,043,587 | −35.34% |
| Long functions | 778,281,747 | 698,934,243 | −10.20% |
| Source | 388,982,499 | 350,225,676 | −9.96% |
| Resolve package | 7,789,577,177 | 9,863,086,963 | +26.62% |
| Type checking | 39,832,957,203 | 46,661,309,307 | +17.14% |
| Elaboration | 1,115,721,572 | 1,119,537,031 | +0.34% |
| Hole filling | 178,028,670 | 94,775,404 | −46.76% |
| Std per line | 495,939 | 560,502 | +13.02% |

The 20 copies of the litmus package now expand and check the
generated byte readers and proofs. The resolver and type checker
still exceed the 5% gate, as does the library per line. The owner
approved the documented exception after profiling and optimization.
Restored compile-time-change on PR 914 and recorded the result there.
The gate itself and the incremental budgets are unchanged.

With temporary counters at the head check and the two branches of
the validity rule, checking the library with an empty main gave five
direct valid goals. The size step was tried five times and succeeded
five times. No goal reached the numeric step. The counters were
outside the checked-in tree.

The 66 accepted examples passed all 396 native checks, including
60 runtime expectations, on C, LLVM and Cranelift in both profiles.
For erasure the model comparison passed on 851 programs in each
of the specialized, shared and threshold policies.

### Looking up a member inside a module spec

The first Callgrind run on one copy of the 2,784-file package took
5,219,178,345 instructions in the type checker. Two of its hottest
loops collected the spans of every function body and body attribute
in a module spec for each name selected in it. They took 434,216,298
instructions between them. The lookup now descends through the items
that enclose that name. The whole-file check still collects the spans
once and uses them for all the names.

The new resolver test compares the two answers for every name in a
trait declaration, a default method with a measure and a function
with a contract. It passed. In a temporary copy, leaving out the
attribute check made the test fail at decreases.

### Numeric tags and fields without bytes

For an integer tag, construct the intervals in the source type's
model, including an interval through −1 and 0. Split a disjunction
from the right and transport each equality to the stored bits. The
endpoints of a word depend on the target. The two extreme runs for
isize and the upper run for usize passed with i686 as the target.
With 64-bit words the same signed condition fails at the conversion.

The proof of valid uses each field's validity on its own part.
Even a field of size zero needs FromBytes. A unit, an empty struct
and a zero-length array passed. Replacing the empty struct's
FromBytes by TryFromBytes failed with P0312, as did the existing
example with an impossible proof field.

Both new runtime programs returned 42 on C, Cranelift and LLVM in
dev and release. Widening the first, middle or last signed interval
by one, or the unsigned interval ending at 255 by one, made the
corresponding conversion fail with P0312. The five focused reader
tests, the four stage snapshots and the marks test passed.

### Two failures in the Rust suite on 5e91e9d8

The [repository job](https://github.com/nikhilgarg28/proverb/actions/runs/52243693257/job/161558774770)
ran 1,992 tests. Two failed and six more were skipped. Both failures
reproduced locally.

A private dependency in the result of a public function gave P0105
and then a type error about a different package instance in the
function body. Checking the body after a failed resolution was a
regression. Stop as before. A method exposing a private type can
still have an illegal impl header. Check just that header with the
ordinary class rule. The private File example reports both P0105 and
P0223, and a public function exposing a private type still fails.

The alias test now reports P0105 alone. The command-line regression
test for the handwritten byte class also passed.

### Arguments of a relation on elements

The slice conversion in a generic function with an element proof
failed at coerce_ref. A trace of the two terms showed two extra
arguments in the obligation, the union observations of T and U.
They belong in a substitution that also handles common_bytes. A
call of takes has the ordinary eight binders per type, then the
snapshot. Construct that application directly in Lean and Rust.
Check both exact types and the snapshot in the model test.

The negative test also used to get P0312 in the generic helper.
It now requires the error at the call that lacks the element proof
and rejects an error inside the helper.

The focused Lean test returned true. Calling the old relation
builder in a temporary copy of that test returned false. The
generic program ran in dev and release on all three backends.
The negative test passed at pass(&a) and the test of a snapshot
without a real loan passed too.

### Cost of an eight-field derive

A single-threaded release check of 200 repr(C) records, each with
eight u32 fields and Copy, took 0.626 CPU seconds at the median of
five runs with a warm library. Adding IntoBytes, TryFromBytes and
FromBytes took 132.879 CPU seconds in one run, about 661 ms more
per record. Wall time on the shared host was 436.884 seconds.
The timing report attributed 115.208 seconds to the chapter 13
front end and 276.089 seconds to checking the resulting declarations
and bodies. This is well over the 1 ms threshold for profiling.

Callgrind on a smaller pair of records counted 960,820,431
instructions for Copy and 5,045,043,141 for all four derives.
The second profile spent 2,915,785,921 instructions filling holes
in logical terms, including 2,496,907,399 finding proofs. The
generated checks, readers and writers carry checked proofs for
each field. Bypassing proof checking would change the trust model.
The cost of deriving these classes remains a performance issue.

The other workload had 1,000 functions, each converting a u32 into
a transparent wrapper. A call to an ordinary wrapper constructor
requiring proofs of x === x and x <= u32::MAX took 1,435,494,926
instructions for the whole file. With x.coerce() the file took
1,574,046,938 instructions, 9.65% more. Five checks per file took
median CPU times of 0.626 and 0.662 seconds respectively. Both
Callgrind runs reported a brk segment warning and completed.

### 2026-12-28, source type comparison

Carry the origin of each expansion and the scope of method imports
to the reference checker. An implementation rejected at a derive
does not supply a second diagnostic for each of its generated
members. A separate field check still has its own origin. Resolve a
method of a captured place on its declared model and keep snapshot
indexing logical inside a runtime function. A generic parameter has
its implicit Model evidence at a qualified call too.

For Zeroable, check just the variant selected by zero. Account for
an implicit tag after a negative number, and for the pointer options
that permit zero. A string or unsized slice cannot be zeroed by
value.

The focused 64-bit comparison covered 56 programs, including the
previous disagreements outside the library and a reduced generic
read from the library. Rust and Lean agreed on 6,140 types and 18
errors. Functions that the reference does not yet represent, such
as those requiring unsupported trait evidence, were reported
separately.

### 2026-12-28, parameters on a numeric tag proof

A fieldless enum may have a type parameter. Its reader had the
parameter and its bounds but the numeric lemma was missing. Give
the lemma the same parameters and constraints. The two-tag case
passed for a fieldless enum and for one with a unit payload.
Widening the condition from n < 2 to n < 3 failed with P0312.
The target-selection driver test passed too, including the emitted
big-endian code. Workspace Clippy passed with warnings denied.

### 2026-12-28, repeated measurements and source checks

After the change to module spec lookups in e81e0847, the same
single-copy package took 4,767,807,254 instructions in the release
type checker, down 8.65% from 5,219,178,345. Both Callgrind runs
measured the check after resolution, on the same 2,784 files. The
corpus includes rejected programs. Each run reported 311 resolution
errors and 741 type errors. This measures one copy locally. The
gate above measures twenty copies against main.

The 32-bit comparison also agreed on all 6,140 types and 18 errors
in the 56 focused programs at 7837d3b5, with the unsupported functions
reported separately. Checking that commit against the combined trees
of 603, 605 and main at 6537054e gave 508 changed files, no errors
and the same 13 expectation changes with the allowance enabled.

### 2026-12-28, running the chapter 13 corpus locally

The model and backends agreed on 480 programs in 3,522 runs.
Of the programs, 100 also ran with shared generic bodies. A further
28 for other targets were compared only with the model's erasure.
There were 30 policy refusals and no blocked erasures. The 67 skips
were 60 calls without an executable body, one program out of fuel,
one absurd statement and five invalid memory operations.

The first local run had overflowed the stack with the interpreter
compiled without optimization. For this run the generated C of
CoreSpec.Run and CoreSpec.IRRun was rebuilt at -O2. A separate
control program still ran out of fuel in each of the four modes.
The run started before the final changes to the record derive.

### 2026-12-28, joining checked fields

The two slowest holes in a trace of two eight-field records proved
that all field tests together meant validity of each field and then
proved that again under the size and layout conditions. They took
26.26 of the 40.17 seconds spent in holes in that trace. These are
elapsed times from an instrumented dev build.

For ordinary sized records with several fields, name each prefix of
the test once. Conjoin its proof with the next field's and reuse the
result under the layout condition. Both helpers are ordinary logic
functions with checked bodies. Omitting any of the three premises
of either helper made its proof fail with P0312 in isolation.

Two single-threaded dev checks of eight records with eight u32 fields
took 39.42 and 38.48 CPU seconds before the change. Reusing just the
last proof took 25.81 and 33.93 seconds. With the prefix proofs the
times were 21.94 and 21.31 seconds before relocating the helpers to
the end of the module. These checks have warm standard libraries.
The larger release workload above is separate.

The new eight-boolean example accepts a valid record and rejects a
2 at each position. Replacing a bool by a u8 at position 0, 3 or 7
in separate copies made the test return 2, 5 or 9 instead of 42.
All five reader programs passed in dev and release on C, Cranelift
and LLVM. The library gained two typed trees and fifteen parameter
entries. All four inventory checks passed after updating the count
from 7,477 to 7,479. Workspace formatting and Clippy passed too.

### 2026-12-28, checking the reader optimization

Cachegrind on two eight-field records counted 34,095,394,322
instructions before the change and 22,381,658,655 with the new
proofs, 34.36% fewer. Both checks ran with one thread and a warm
library. These are dev builds of the compiler crates. A temporary
driver used the system allocator and omitted the CPU timer on both
sides, since the ordinary driver faulted in the timer under Valgrind.
Valgrind reported a brk segment warning on both runs. Both programs
checked successfully.

After the move to the end of the module, the library comparison
against Lean accepted 4,877 definitions, 348 inductive types and
12,488 judgements. Both wrong definitions failed. The list of
13 unfinished declarations is unchanged. The five focused reader
tests, four type checks and rejection marks passed again, and the
recorded results for the 178 accepted sources in the selected groups
were unchanged.

### 2026-12-28, release measurements after the field proof change

The release compiler for 1ffc2448 checked 200 eight-field records
with all three byte derives in 47.023 and 47.025 CPU seconds in two
runs. The median for Copy alone over five runs was 0.459 seconds.
The difference is about 233 ms per record. This remains a large cost.
The earlier release executable used for the profile above took
84.812 CPU seconds for the same 200 derives in an adjacent run.
It was built while other changes were in progress, so the comparison
covers more than the field proof change.

On two records the corresponding release crate profiles were as
follows. Both temporary drivers use the system allocator and leave
out the CPU timer. As before, Callgrind reported a brk warning.

| Instructions | Earlier profile | New profile |
| --- | ---: | ---: |
| Copy | 960,820,431 | 961,411,427 |
| Copy and the three byte derives | 5,045,043,141 | 3,363,566,935 |

The total fell 33.33% and the difference over Copy fell 41.18%.
FactSearch::solution accounted for 773,892,971 instructions in
the new run. On the 1,000-call examples the medians of five checks
were 0.300 CPU seconds for the constructor with two proofs and
0.303 for coerce.

### 2026-12-28, empty sysroots against 6537054e

Built both release compilers on this machine. Ran proverb std build
three times each with a fresh sysroot and cache directory on every
run, in the order main, build, build, main, main, build. Every run
produced four images, both word widths and both byte orders.

| Revision | CPU seconds in run order | Median CPU | Median elapsed |
| --- | --- | ---: | ---: |
| 6537054e | 43.931, 53.908, 57.084 | 53.908 | 37.342 |
| 1ffc2448 | 64.947, 69.553, 59.164 | 64.947 | 45.441 |

These are whole builds, including the new declarations and proofs.
The two source trees have 86,670 and 96,712 lines of Proverb under
foundation and std respectively. The median CPU increase was 20.48%.
This does not isolate the cost for an unchanged library. The CI row
per line above and the approved compile-time exception still apply.
The first separate cold runs gave 71.174 and 71.208 CPU seconds.
The variation is why the gate uses instructions.

### 2026-12-28, checking the library as source

Before the two field helpers, the 64-bit reference comparison agreed
on 122,876 types and no errors in the library. It listed functions
whose metadata it cannot represent separately. All three exposure
tests in the local Rust run passed. The manifest comparison requires
the Lean reference and has its own CI step.

The expanded comparison at 1ffc2448 agreed on 8,853 types and
18 errors in 60 programs at each of 32 and 64 bits. The four
additional inputs exercise a boolean check at every field, paired
records and the two generic tags. The reference listed unsupported
functions separately on both targets.

### 2026-12-28, CI on 7837d3b5 and the release client run

The [repository job](https://github.com/nikhilgarg28/proverb/actions/runs/52255367993/job/161596208532)
passed all 1,996 workspace tests it ran and skipped six. The library
unit tests, source and serialized proof replays and repository checks
passed. The last step saw the design and build together against main.
Against the combined prerequisites at 681b6265, the local guard gave
zero errors and the same 13 expectation changes.

The local kernel run started at 5e91e9d8 finished with 1,222 of
1,222 programs behaving as specified and 1,094 of 1,094 surviving
the JSON round trip.

Reran the clients with the release compiler after the field changes.
All 66 accepted programs passed on C, Cranelift and LLVM in dev and
release, 396 checks. Calling the specified functions in four of those
programs separately checked all 60 runtime results. All 84 rejection
files had the expected codes and the mark test checked the lines.
All 53 package checks passed, including the eleven rejections.

The independent decoder and Lean agreed on 8,167 inputs over 528
types, accepting 1,114 and rejecting 7,053. The native sample checked
518 reads, including twelve records, five arrays and four enums.
The s390x driver test passed with both the native and portable 128-bit
representations under QEMU.

The [model job](https://github.com/nikhilgarg28/proverb/actions/runs/52255367993/job/161596441138)
passed. Lean and Rust agreed on 9,373 parse trees, 21,380 parser
rejections, 1,024 configuration predicates and 420,561 names. Both
type comparisons covered 3,319 programs and 288,375 types, with
1,887 errors at 32 bits and 1,885 at 64 bits. There were no
disagreements among the cases covered by the reference.

The library proofs, dependency visibility and target comparisons
passed too. The execution step reported 3,522 runs on 480 programs,
with 67 skips, 28 other-target comparisons limited to erasure and
30 policy refusals. All 200 planted mistakes were caught. The 200
generated programs gave another 1,200 backend runs. Both GCC and
Clang sanitizer runs over the 64 view programs passed, 384 backend
runs each.

### 2026-12-28, retiring the old result inference example

RFC 0111 calls for replacing the RFC 0003 package
`fn-determined/expected-result-does-not-fix.reject.json` with
`fn-contract/result-index-from-context.accept.prvb`. Both compiler
tests now use the accepted example. The old package was still on
disk. The release compiler accepted its unchanged source and the
replacement. The companion example `result-index-not-from-scope`
was rejected with P0201 on line 17, where the caller has the
permission but no use of the result fixes the lifetime.

Removed the obsolete rejection. The earlier note about editing
RFC 0003 was mistaken. Accepted records preserve historical paths
and the repository checker permits a later RFC to retire a case.
With the old package removed, xtask check reported 1,191 rules,
2,784 examples, 353 issues, zero errors, three warnings and no
diagnostic leaks. The owner sets expectation-change for this
removal along with the other changes listed on PR 914.

### 2026-12-28, chapters and trust inventory

The fixed layout rules and type identity are in chapter 2, conversions
and views in chapter 6 and the byte classes, pointer tags and ownership
operations in chapter 9. The rules about calls are in chapter 18.
Chapter 111 links to each so that references from accepted records
still work. The entry for trusted.transmute in design/TRUST.md points
to the scalar model and the reader laws.

The move preserves every rule identifier and every example. The
editorial record lists the affected rule regions, including changes
to headings. RFC 0111 remains the authority for their meaning.

The build log records the approved exception to the compile-time
gate. The litmus ledger retains correct rejections, as the coverage
rules require. No RFC 0111 example relies on a recorded failure of
an accepted program or a different diagnostic for a rejection.
