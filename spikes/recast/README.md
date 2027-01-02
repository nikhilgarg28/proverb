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
