# Build spare values, small tags and the order of fields

- **Kind:** task
- **Status:** open
- **Rules:** `layout.spare`, `layout.spare.read`, `layout.order`, `layout.enum`, `layout.enum.spare`, `layout.enum.absent`, `mach.value.size`

## Goal

[RFC 0212](../design/rfcs/0212-spare-values.md), accepted 2026-12-30. Read
[chapter 212](../spec/212-proposed-spare-values.md) first: it has the exact rule.
[The spike](../spikes/spare-values/README.md) has it in 230 lines of Python, compared with rustc.

## When to start

After PR 994 (`repr`, `transmute` and `coerce`) is on main. It contains PR 914, which is not to be merged by itself. It
rewrites the files that this work changes: about 290 added lines in the kernel's `chapter13/layout.rs`, 700 in the shared
generic code (`body/shared.rs`), 330 in the Lean `Integers.lean`, and the tags in `native_layout.rs` and all three backends.
It also brings what this work needs: types with a fixed layout, tags of any width, and a test that compares random
layouts between Lean, the kernel, the backends and a C compiler.

Only milestone 0 can go earlier. If PR 994 takes much longer, stack on its branch and not on PR 914's.

## Milestones

Each is a pull request of its own, green on every suite. In each, the Lean model comes first, then the kernel, then the
backends.

| Milestone | What users get | Needs |
|---|---|---|
| 0. Measure and prepare | nothing | |
| 1. One layout rule for enums | small tags, `Option<bool>`, `Option<char>`, `Option<Static<[T]>>`, several variants with data | 0, PR 994 |
| 2. Shared generic code | faster development builds | 1 |
| 3. Bounds in proof fields, and `NonZero` | `Option<NonZero<u32>>` in 4 bytes, and own types | 1 |
| 4. The order of fields | smaller structs and tuples | 1 |

Milestones 2, 3 and 4 don't depend on each other.

### 0. Measure and prepare

- Record sizes, code size, compile time and run time on main: `bench-gate`, and a new benchmark that matches on
  `Option<T>` in shared code, with a pointer, a `u32` and a `bool` for `T`.
- List every proof in `std`, `foundation`, `litmus` and the examples that names a size, and every trusted body that
  assumes an offset or a tag.

**Done when** the benchmark and the two lists are in a pull request. They are in
[PR 1089](https://github.com/nikhilgarg28/proverb/pull/1089): the lists are in its description, and
`perf/runtime/option-match/run.py` measures again after each milestone.

### 1. One layout rule for enums

- **Lean.** `Layout.lean` and `Integers.lean`: a layout carries its spare values (offset, width, count) in the place of the
  flag for a pointer. `nullVariant` goes away. Prove that the variant read back is the variant written, for a tag and
  for spare values, and that writing one variant doesn't need bytes outside the enum.
- **Kernel.** `core/src/chapter13/layout.rs`: `Layout::Known` gets the spare values, and `either` and `tagged` become the rule of
  `layout.enum`. `layout_size<Option<T>>()` stays stuck for a parameter `T`.
- **Backends.** `codegen/src/native_layout.rs` computes the layout once, for all three. `null` in the layout becomes
  "tag at an offset, or spare values at an offset". `erase/src/ir.rs` (`nullable`, `sole_pointer`, `IsPointer`) follows.
  C needs explicit padding in its unions, since a variant can now lie after the number. Constants in static memory
  (`static_parts`) write the spare value.
- **Shared code** computes the new layout on each call, which is correct and enough for this milestone. The
  type's record gets offset, width, first value and count in the place of the flag.
- These tests state sizes that change here:

  | Test | Now | Then |
  |---|---|---|
  | `align-inside-option` (RFC 0111), generated `declared-alignment-the-size-of-an-enum-with-a-pointer-aligned-to-64` | 128 | 64 |
  | generated `const-parameters-a-type-parameter-s-struct-aligned-over-a-pointer-or-nothing` | 128 | 64 |
  | generated `size-two-pointers-keep-their-enum-s-tag` | 24 | 16 |
  | `driver/tests/declared_alignment.rs`, `Option<Held<16>>` | 32 | 16 |
  | `source-runs/layout-sizes.prvb`: `Color`, `Shape`, `Small` | 4, 24, 8 | 1, 16, 4 |
  | the same: `Option<Snap<u64>>`, `[Option<(u8, Color)>; 3]`, the `Option` of two pointers | 4, 36, 24 | 1, 6, 16 |
  | unit tests in `codegen/src/native_layout.rs`: enums around a pointer, and `a_word_is_a_pointer_only_where_every_variant_has_one` | | see PR 1089 |

  Search again when PR 994 is on main. The Lean comment that an aligned pointer leaves nothing for null to be told by goes.
- Development and release builds must agree, since a value can pass between shared and specialized code.
- Nothing tells LLVM that a field is always in its range (`!range`, `nonnull` on loads from a struct with a proof field).
  Today a load of a `bool` has a `!range`. Reading the variant of an `Option<bool>` must load a plain integer instead.
- The compiler's own types keep their layout: the result that C sees (`CResult`, `CPayload`), whose union is marked internal
  today, and the record of a thread's job. They need an explicit fixed layout before milestone 4 orders fields.

**Done when**

- [ ] The examples of `layout.spare`, `layout.enum`, `.spare` and `.absent` pass on C, Cranelift, LLVM and the Lean interpreter.
  Those that also need an order of fields wait for milestone 4: `size-computed`, `spare-value-near-an-edge`.
- [ ] The random layouts of PR 994's test, extended with enums without a `repr`, agree between Lean, the kernel and the
  backends, on 64-bit and 32-bit targets. At least 10,000 of them agree in size with rustc.
- [ ] A test writes each variant of random enums, reads it back, changes a payload through `&mut` and reads it again.
- [ ] The same for enums of 257 and of 65,537 variants, whose tags have 2 and 4 bytes.
- [ ] `diff-run --fuzz` finds no difference between backends.

### 2. Shared generic code

- The caller passes a ready layout for each enum type that a shared function derives from its parameters, beside the
  records of the parameters. Nested types such as `Option<Option<T>>` get their own.
- For types from a trait value the layout is computed on the spot, as in milestone 1.

**Done when** `is_some` in shared code is at least as fast as in milestone 0, code size in development builds has grown by
less than 2 percent, and the incremental suite shows that a change to a type rebuilds the layouts derived from it.

### 3. Bounds in proof fields, and `NonZero`

[RFC 0219](../design/rfcs/0219-niches-from-proofs.md) is accepted. It
replaces the attribute `#[spare(..)]` of RFC 0212.

- The elaborator reads the proof fields (`layout.spare.read`) and gives the kernel the comparisons with a proof for each (`core.check.spare`). Core programs in
  `litmus-chapter13/`, which are made from the Lean model, have to show that it refuses a wrong proof, and that a bound outside the
  field's type rules out only values of that type.
  This goes into the struct's interface before erasure removes the proof fields, and into the Lean model's declarations.
  The kernel checks the proof: a run without one would make reading a variant wrong.
- Where a run depends on a const parameter, the proof is generic, and the kernel computes the run once the parameter is known.
- The core's walk for `core.check.const.order` follows the constants in a struct's bounds, and starts also where only a bound has one.
  Without that, `read-circle-with-parameters` could prove False.
- The layout of an `Option<NonZero<T>>` in shared code needs to know which integer type `T` is, if any. A record of a type says so.
- `T::zero_value()` needs a proof for each integer type that it is 0. `std/num/README.md` says "No niche layout is assumed", which goes.
- The variant is read before the payload's destructor runs. Test it with a destructor that leaves the field out of its range.
- A view of an `Option<Nanos>` as an `Option<u32>` compares the two layouts, which differ.
- Search `std` and the tests for structs with such bounds: enums around them change their size too.

**Done when** the examples of `layout.spare.read` pass, and `Option<NonZero<T>>` has the size of
`T` for all twelve integer types in development and release builds.

### 4. The order of fields

- `layout.order` in Lean, in the kernel and in `native_layout.rs`, for every type without a fixed layout.
- The generated example `size-a-struct-is-laid-out-with-padding` and the structs in `layout-sizes.prvb` get their new sizes.
- Go through the list of trusted bodies from milestone 0. One that assumes the declared order gets `repr(C)`.
- Debug information and error messages keep the declared order.

**Done when** the examples of `layout.order` pass, the random layouts agree with rustc except for tuples, and the benchmarks are
no slower than before.

## What is easy to get wrong

- **Spare values around the end of a tag.** If the first variants can't exist, the numbers in use start above 0, and the
  spare ones wrap around from the largest number to 0. Subtracting the first number and masking handles it. Lean, the
  kernel, the records and the backends must all count this way.
- **The spike is not the rule.** It has no 32-bit targets and no size limit. Where it is silent, the chapter counts.
- **The order of the tie rules.** A simpler order of fields differed from rustc for 23 of 3,200 types.
- **Drop and moves.** Moving out of a payload leaves its bytes, so drop flags must not be derived from them.
- **A payload with no bytes.** Its variant still needs a spare value or a tag.
- **Writing order.** The number can lie inside the payload. The payload is written first and never overwrites the
  number of another variant.
- **Sizes over the target's `isize`.** A variant over the limit first becomes one without bytes, as in the kernel today. Then
  both layouts are computed, one is chosen, and only then the limit applies to the enum. The kernel and every backend need the same order.
- **Wide tags.** A tag has 1, 2 or 4 bytes. It grows only to an alignment for which the target has an integer type of that
  size and alignment, so to 4 and not 8 on i686, and never to a raised alignment such as 64.

## Out of scope

Spare values in padding, spare values of floats, more than one number per type, and ranges told to LLVM.

## How it is verified

Besides the points above, for each milestone: `cargo xtask check`, the full test suite, `lean-compare`, `diff-run --fuzz` and
`bench-gate`. The two decided examples whose sizes change come with the RFC, and the lists of recorded results follow as
each example starts to pass.

## Log

### 2026-12-30, project thread

Written with the RFC, at the owner's request. Nothing is built.

### 2026-12-30, PR 1089

Milestone 0. Reading the variant in shared code takes 18 to 19 ns with everything around the call, and 3.4 to 3.6 ns in
specialized code. The lists of tests and of assumptions grew, and this plan with them.

### 2027-01-01, notes for milestone 1

From reading the code at a3fb428d62. No compiler code is written, and nothing below was tried.

**rustc's choice of values.** Chapter 212 leaves open which spare value stands for which variant, so following rustc changes no
rule. `Niche::reserve` in `compiler/rustc_abi/src/lib.rs` decides it, and is the same in 1.101.0 as in the newer revision
that RFC 0212 links to, except for how it retypes a `bool`. Let `start..=end` be the values in use, which may wrap around, and `count` the
number of variants to store:

- If `count` is 1 and the range isn't exactly `0..=1`: take `start - 1` or `end + 1`, the one nearer to 0 as a signed
  number, and `start - 1` if they are equally near.
- Else if `start > end`: after `end`.
- Else if `start <= MAX - end`: before `start` if `count <= start`, else after `end`.
- Else: after `end`, unless `end + count` wraps around to one of `1..=end`. Then before `start`.

The first value taken stands for the first other present variant, and the next ones follow in the order of declaration. By this rule
`None` of an `Option<bool>` is 2 and of an `Option<char>` is `0xFFFF_FFFF`. A count of spare values is not
enough to compute this: a layout has to carry `start` and `end`. Proofs need only the offset, the width and the count.
The test should compare the bytes with rustc's, not only the sizes.

**A possible shape for the Lean prelude and the kernel.** `layoutTerm` writes the layout of a generic type as a term over its
parameters' layouts, and replacing a parameter has to give the term of the type there. So the rule has to be a definition that
computes, and not an opaque constant.

- The pointer flag in `Layout` and in `Layout.Parts` becomes offset, width, count and "has no values".
- After a tag, the fields are placed one by one from the tag's end. `(u8, u32)` takes 8 bytes after a tag of 1, and 12 if it is
  placed as a struct. So the definition for an enum needs each variant as a function that places its fields from a
  given start, and not the variant's layout.
- `Parts` also needs the alignment of the first field, for the growth of the tag. The growth depends on the target's
  integers: on i686 a `u64` is aligned to 4 and a `u128` to 16, so one largest size is not enough.
- `Layout.placed` is also built in `elab/src/from_typed/search.rs`, for the proofs about offsets.

**Traps**

- The IR doesn't say that a variant can't exist. Erasure has to record it, also in the records of types that shared code gets.
- Whether a variant is absent is judged from its parts as placed, before the size limit turns it into an empty layout. One
  that is over the limit stays present.
- A function pointer and the pointer in a slice get a spare value too. Today only `Ptr`, `extern fn` and `Static` of a sized type do.
- A part in a cell gives none (`cell.bytes`). `Program::sole_pointer` and the Lean `isPointer` test for this. I saw no such test in
  `core/src/chapter13/layout.rs`, so check what the kernel says of an `Option` around a cell that holds a pointer.
- Chapter 212 doesn't say plainly whether the tag of an enum with a `repr` has spare values. Settle this before building it.
- `lean_erase.rs` compares the IR of Lean and Rust, so the code in `body/shared.rs` needs the same steps in `Erase.lean`.
- PR 1329 changes many of the same files, among them `layout.rs`, `shared.rs`, `Erase.lean`, `Kernel.lean` and all three backends.
- Since PR 1325, the build updates `rule-unbuilt.tsv` and `rule-status.tsv` (see `AGENTS.md`).

**Until milestone 4** fields stand in the order of declaration, so types with several fields can differ from Rust's. Some tuples differ after
it too, since rustc keeps a tuple's last part last.

### 2027-01-01, milestone 1

Built on all three backends and in the Lean model. The rule is one function in `compiler/crates/target_config/src/layout.rs`
and one in `lean/Proverb/SpareValues.lean`. The kernel, `native_layout.rs` and the model's `Layout.lean` call them. Shared code
calls a function `$layout.enum` of the program, which both erasers write out step by step.

- The variant that a number stands for is rustc's choice, checked byte by byte.
- **Open: does the tag of an enum with a `repr` have spare values?** Rust gives it some. Chapter 212 says that such an enum
  stores the tag that it names, and doesn't say whether that tag has any. This build gives it none, which can change later without breaking a proof about
  the enum itself. An `Option` around it is larger than in Rust until then.
- Among fields with equally many spare values the first is taken. rustc takes the last one in some cases, where the first has bytes on
  both sides of its number. This belongs to the order of fields, in milestone 4.
- Two mistakes that the comparisons found: a declared tag of type `u32` was not seen as one, and the record of an associated
  type still had its old form in a trait's table.
- `PartsContract.lean` names the layout of a slice's handle. After a change to a layout's term, run `PartsContractMain.lean --write`.
  Otherwise `coerce` finds no proof and says P0312 with no other hint.

### 2027-01-01, milestone 2

Built together with milestone 1, in the same pull request. Milestone 1 alone made shared code compute the layout of a generic enum on
each call: 176 to 204 ns for a call that matches an `Option`, against 18 to 19 ns before.

- A shared function takes one more pointer for each enum in the types of its parameters and its result whose layout depends on a
  type parameter: the type itself, and those in a tuple, in an array and in such an enum. `Option<Option<T>>` gives two. It points
  to the words that `$layout.enum` writes for that type, at the same places.
- A caller that knows the type passes the address of a static (`Table::Enum`), whose words are `EnumOf(type, i)`. The
  backends fill them in from `native_layout`. Another shared function passes on what it was given, or the table that it computed.
- **Still computed when the function starts:** an enum that only a function's body or a struct's field names, one in the entry of a
  member table that serves several types, and one of an opened trait value. The first two could be passed too. That needs a
  list of what each body uses, and so a caller that depends on more than the signature. No program was found where it matters.
- `perf/runtime/option-match/run.py` gives 14 to 18 ns per call in a development build, against 18 to 19 ns before milestone 1, and
  3,324 bytes of code against 3,362. Counting a `Range<u32>` by a generic loop over `next()` takes about 14 ns per step against 9, since
  reading the number of any enum is more work than reading the old tag of 4 bytes. A generic loop that matches an `Option<T>` from a call
  got about a third faster.
- The code of 141 small programs from `litmus/`, as development builds, went from 554,078 to 576,618 bytes, by 4 percent. Six programs
  contain `$layout.enum`, which adds up to 9 KB once per program, and the other 135 together got 22 KB smaller. So the limit of 2 percent
  holds for a program of some size, but not for a very small one that computes a layout.
- Editing a type in a live session rebuilds the layouts that hold it: `chapter13_live_edits_of_types_reach_the_layouts_passed_to_generic_code`.

### 2027-01-01, milestone 3

- The rule for the run of ruled out numbers is written twice, `SpareValues.conditioned` in Lean and `layout::conditioned` in
  `proverb_target`. Lean proves that no number that meets the conditions is dropped (`kept_sound`), and the Rust one is compared with a
  count of all numbers of a byte.
- Left for the work on constants with arguments (RFC 0213, PR 1210) and on const parameters of other types (RFC 0211, PR 1142): the
  examples whose bound is such a constant or parameter. Everything else in `layout.spare.read` is built without them.
- **Found:** `layout.spare.read` says that `5 - 10` on `Nat` is 0, and `logic.hole.linear.split` says so too. The compiler proves
  `a - b === -5` for these and refuses `a - b === 0`: `Nat - Nat` is the `Int` `Int.subNatNat`. Nikhil is asked which should hold. The
  build gives a bound the value that it has in the proof. With that, `read-subtraction.accept` has no spare value and would change.
- **Built.** The elaborator reads the proof fields (`number_bounds.rs`) and gives the core a list of conditions with their proofs, which
  the kernel checks (`core.check.spare`). Layouts use only that list. For a field whose type is a type parameter, as in `NonZero<T>`,
  there is a list for each integer type that meets the parameter's bounds. The record that shared code gets of a type has one more word:
  which integer type it is, or 0.
- `size_of` in a constant is computed from the source (`types/src/constants/layout`), so it reads the bounds there as well. A
  constant that needs its own size is refused now (`const.eval.order`).
- `Option<NonZero<T>>` has the size of `T` for all twelve integer types, in development and release builds, also from shared code.
- 35 of the 51 package examples behave as decided. Three wait for the order of fields, and the others for the parts listed above, for
  constants that a trait declares, for the snapshot type of a function pointer, or for the limit below.
- **Limit:** where `T` is not known, the kernel has no layout for `NonZero<T>` at all, so a statement about its size is
  refused as not supported. Its size is the size of `T` whatever the spare values are, so that could be proved. `nonzero-of-parameter.reject`
  and `read-equal-layouts.reject` are refused for that reason and not with the message that they ask for. No program in `std` or the tests
  needs it.
- No destructor can leave a bounded field out of its range: a write to a field that a proof depends on is refused (P0313).
- `Vec`'s bound on its capacity is left for the work on conversions without a copy, which is what it is for.

### 2027-01-02, milestone 4

- The order of the fields is written twice, `SpareValues.place` in Lean and `layout::place` in `proverb_target`. 15,000 random types lie
  as rustc 1.101.0 lays them out, every field of them, and the two agree on 80,000 random types. The kernel's own terms, which
  `layout_size` unfolds to, agree with the rule on 699.
- Struct and enum declarations of the erased program have a new mark, `fixed`: the fields lie as they are declared. It is on types with a
  `repr(C)`, on what a foreign function gives back, and on the compiler's own type records and trait tables, whose order the generated code
  writes out.
- rustc keeps the last part of a tuple at its end. Here a tuple has the layout of a struct with the same fields (`layout.order`).
- The C backend declares the fields of a struct in the order in which they lie, so that C gives each the same offset.
- **Shared code:** where the order of the fields is the same for every type argument, as in `Vec`, whose 21 fields depend on its parameters
  only behind pointers and in proofs, the offsets are constants of one type made for that (`form`). A struct or a tuple
  whose order depends on a type parameter is passed like an enum: the caller gives its size, alignment, spare values
  and offsets. Without this, `push` on a `Vec` took 8 µs in a development build and a call that takes a generic struct up to 1.7 µs.
- On an M-series Mac, development build with Cranelift, before this milestone and after it: 32 million `push` 52 s and 21 s, a call
  that takes and gives back a generic pair 27 to 30 ns and 20 ns, one that reads a field of a generic struct 20 ns and 13 ns, a
  step of `for` over a range 23 ns and 30 ns.
- **Still computed when the function starts**, as for enums: a type that only the body of a shared function names, one in an entry of a
  member table that serves several types, and the spare values of a generic struct with a fixed layout.
- The size of a struct may now be smaller than the sum of its parts in the order declared. Of the tests, `layout-sizes` asserted such a size.
- The short range loop on Linux x86-64 gave the same Cranelift IR and instructions before and after the change.
  Over twelve paired runs of nine million additions, alternating the first executable, the medians were 21.42 and
  21.38 ns per item for ranges of three, and 14.10 and 14.39 ns for ranges of 300. The short loop pays for starting
  and ending a range a hundred times as often. The earlier difference on the Mac remains unexplained.
- A shared body has to preserve the outer type constructor of an argument such as `Ptr<T>` in `Slot<Ptr<T>>`.
  Replacing the whole argument by a byte gave the wrong stride. Removing the fix makes the new test fail in C.
- On the joined tree the two erasers agreed on 1,183 programs for each of the three sharing policies.
