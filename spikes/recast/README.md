# Spike: conversions as values (`Recast`)

Question: does the design of [RFC 0258](../../design/rfcs/0258-recast.md) work with today's compiler, and where does it stop?

**Answer: the core of it holds.** A conversion can be a logical struct with a map, one function can use it for any two types, and the
proofs about bytes that the library needs go through. The compiler lacks three things: proof fields in logical structs,
finding the proof through a `Recast`, and `bytes` itself.

## Running it

```sh
./run.sh path/to/proverb                                  # all programs, under a minute
./run.sh path/to/proverb programs/mixed-widths.accept.prvb
```

The end of a name is the expected verdict. A `.run` program also has to exit with 42. All 24 gave it on 2027-01-02, x86-64 Linux, with a release
build of the branch `claude/convert-at` at `54ef755cd4`. It is older than small enum tags (#1352). Nothing here ran on C, LLVM or ARM.

## Programs

**The API over today's `reinterprets`**

| Program | Shows |
|---|---|
| `struct-with-map`, `when-map-then` | `Recast` without its proofs, and `then`, for logical parameters |
| `map-and-proof-apart`, `transmute-by-generic` | `transmute_by` for any `A` and `B`, the proof beside the struct |
| `map-passed-itself`, `map-through-helper` | A call that runs. `_` finds the proof because the map is passed itself |
| `map-swapped` | Two fields swapped in the map: P0312 |
| `proof-through-recast`, `proof-through-logic-fn` | The same right conversion, with the map inside a `Recast` or behind a logic fn: P0312. **Gap** |
| `struct-with-proof`, `recast-with-same` | No logical struct can hold a proof: P0300. **Gap** |

**Proofs over bytes, with `bytes` written by hand**

| Program | Shows |
|---|---|
| `covers-transitive` | What `then` needs |
| `flatten-bytes` | The bytes of a nested array are those of the flat one, for any element |
| `mixed-widths`, `mixed-widths-swapped` | `u8, u8, u8, u32` to `u16, u8, u32` with padding. With the two bytes of the `u16` swapped it is refused |
| `number-lemmas` | `_` proves the arithmetic of a `u16` from two bytes |

**Checks at run time**

| Program | Shows |
|---|---|
| `check-trait` | The trait `Check`, and generic code that uses it |
| `check-then-proof-field` | A condition or a check function gives a proof field |
| `check-then-when` | `x == 0` doesn't prove `v === snap!(0u8)` for the snapshot `v` of `x`: P0312. **Gap** |
| `order-of-snapshots` | `v < 2` on a snapshot: P0300. **Gap** |

**`repr`**

| Program | Shows |
|---|---|
| `repr-c-both`, `repr-c-and-transparent` | Known layouts with equal bytes convert, also with different `repr`s |
| `repr-c-one`, `repr-none` | Without a `repr` on both sides the layout is unknown to proofs: P0312 |

`rust-bytes.rs` prints how rustc lays out some types. With 1.101.0 on x86-64 a `Vec` is capacity, pointer, length. Run
it with `rustc +1.101.0 -O rust-bytes.rs && ./rust-bytes`.

## Not tried

References, cells, `lends`, `keeps`, `aligned`, runs of slots, `is_utf8`, and everything about Rust's `Vec` and `Box`.

## Proofs for the draft

[Recast.lean](Recast.lean) is a separate sequential experiment. It
imports the existing machine. No production module imports it.
Run from `lean/` with the repository toolchain.

```sh
lake lean ../spikes/recast/Recast.lean
```

The example functions in the RFC take a conversion and a proof of its
domain. The file starts **after application** of the map to that proof.
A pair of descriptions represents the actual source and chosen target.
The results are universal in both. A different witness for the same
pair of types needs its own evidence.

| Evidence | Result | Boundary |
|---|---|---|
| `Over.sound`, `Covers.sound`, `Covers.append` | Entrywise coverage implies decoding of the target prefix for every actual image. Concatenation needs equal widths on the left. | The physical bytes come from the machine. `Point.codec` relates one endpoint to its description for every image of its width. |
| `Projects.then`, `Lends.frame` | Ordered projections compose. Each projected contribution comes from a distinct occurrence, leaving a remainder. | This is accounting only. The borrower never receives the lender's stake. |
| `Exact.sound`, `holdings`, `transmute_by` | Equal extents eliminate truncation. Equal sequences conserve all holdings in any frame. | `Point.account` must explain the entire ghost contribution. A zero-stake duty still has a distinct occurrence. |
| `project`, `transmute_ref_by`, `by_ref` | A bounded, aligned machine read decodes at the result type. A loan fragment preserves this implication at any realizing location. | The source has a legal observation. No new typed observation, right or address equality can be obtained from the target decode. |
| `transmute_slice_by` | The supplied count makes each indexed target fit the block at its required alignment. | The input is a fitting slice layout at that count. Runtime representability belongs to layout checking. |
| `mutableLoan`, `close`, `transmute_mut_by`, `transmute_slice_mut_by` | Forward projection at entry and reverse decoding on every whole write. The typed place setter preserves the invariant. Slice restoration uses a separate count proof. | The setter is authorized independently. Its take/store simulation may re-encode padding. The in-place decoding result does not rely on that simulation. |
| `Total.write`, `cell` | Total exact maps in both directions preserve the set of permitted whole images under either side's next write. | A single environment ties fragments of an id together. Rights, protocol transitions, atomic order and concurrency need independent proofs. |
| `runImage`, `transmute_slots_by` | Repartitioning preserves the live image and the block's raw memory. Replacing a list of records preserves the global invariant. | The records are presented as the affected list followed by the frame. The caller supplies the partition, disjoint keys, accounting per run and a framed books change for its Corp. No concrete allocator proof is claimed. |

The description of a `Ref` quantifies over the realizing location. The
environment is semantic evidence and is never a field of a program's
snapshot. Similarly `Cell` tests membership of an entire current image,
including every fragment, and exposes no observer for the contents.
Cells of zero width still require the access proof at the protected
occurrence. A bare comparison of empty byte lists proves nothing about
that access.

`pack` checks the arithmetic of the two leading bytes in little-endian
order with arbitrary following storage. `noPadRead`, `noRetag`,
`noCopy`, `noLoss`, `noByteToBool` and `alignmentIsLocal` distinguish
the premises from weaker conditions. `history` distinguishes exact byte
and duty restoration from a logical round trip. A general argument that
a compiler issues correct endpoint facts, translates every legal use of
a loan, or implements partially open places is outside this experiment.

On 2027-01-02 the command above with `-- -DwarningAsError=true`
succeeded. The eleven `#print axioms` reports used only `propext`,
`Quot.sound` and `Classical.choice`. Warnings replayed from the imported
machine modules are separate. `weakOverlapFails` checks the negative
control by allowing padding to stand for data and exhibiting an
uninitialized byte that the proposed conclusion cannot accept.
