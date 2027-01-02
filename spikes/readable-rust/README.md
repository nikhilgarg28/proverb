# Readable Rust from a Proverb package

A spike for step 2 of the Rust plan: print a Proverb package as Rust that a
person would want to read and keep. It started from
`spikes/verified-stages/rust`, which prints one file.

    readable-rust <program.prvb>             # one file, to standard output
    readable-rust <package> <out folder>     # a Cargo workspace

It reads the compiler's typed tree after the checker has accepted the program,
and walks each source file for the order of its items and its comments.

## What comes out

`spikes/leveldb-migration` has 1,414 lines of LevelDB in Proverb. From
`table/block_builder.prvb`:

```rust
pub fn block_builder_add(b: &mut BlockBuilder, key: &[u8], value: &[u8]) {
    if b.counter >= b.interval {
        // a restart point: the entry shares nothing with the one before
        b.restarts.push(b.buffer.len() as u32);
        b.counter = 0;
        b.last_key.clear();
    }
```

| Proverb | Rust |
|---|---|
| a `.prvb` file, `mod`, `pub use`, `#[cfg(test)]`, `#[test]` | the same, at the same path |
| names, comments, `//!` | the same; a comment above an item becomes `///` |
| proofs, permissions, ghost fields and parameters | nothing |
| `needs(@(..))`, `gives(@(..))` | `Needs:` and `Gives:` in the documentation |
| `Ref<k, T>`, `RefMut<k, T>`, `k: Lifetime` | `&'k T`, `&'k mut T`, `'k` |
| `using x.lend() as r { .. }` | `{ let r = &x; .. }` |
| `Vec<T, Malloc>`, `Box<T, Malloc>` | `Vec<T>`, `Box<T>` |
| `if v.push(x).is_err() { abort() }`, `.or_abort()` | `v.push(x)` |
| `v.push(x)` whose failure the program handles | `v.try_push(x)`, from `support/` |
| a union with an erased tag | an `enum` |

`sample/` has two files as printed, after `rustfmt`.

## Dependencies

- **A Proverb package** becomes a crate of its own beside the program's, with a
  path dependency (`tests/packages`). It is not copied into its user.
- **A Rust crate** is not generated. The program calls it directly and the
  bridge is gone: `Regex::new(p)`, `v.get("name")`, and a type that stood in for
  a closure becomes `|x0, x1| sum.call(x0, x1)`. The package's own
  `rust/src/lib.rs` stays an ordinary crate. The real names are read from the
  text of the bridge's shim here; the bridge should write them down.
- **`std`** maps to Rust's `std` by the table in `src/names.rs`, which is
  trusted: nothing checks a line of it. What Rust has no equal for is in
  `support/`, one file.
- **C and C++** imports aren't printed yet.

## Results

`python3 packages.py <tool> <work folder> [<rust-crates with bridges>]` prints
six packages and `tests/floats.prvb`, and runs them. All are right, with no `unsafe`:

| Package | Check |
|---|---|
| `examples/code-organization`, `examples/iterators` | their own 2 and 12 tests |
| `tests/packages/app`, which uses `shapes` | exit code 13 |
| LevelDB, 13 of 16 files | 5 tests with the values of LevelDB's own (CRC-32C, hash, varints, blocks, bloom) |
| `words`, `crates` of `spikes/rust-crates` (regex, serde_json) | exit code 0 |

The other 3 LevelDB files call C++. With `wrapping_add` swapped for
`wrapping_sub` and similar damage to the output, all six fail.

`python3 corpus.py <tool> <out folder>` prints every accepted litmus program:

| Of 1,030 | |
|---|---|
| compile as Rust | 852 |
| of these, say a result and return it | 240 |
| return another result | 0 |
| not printed, with a reason | 115 |
| refused by rustc | 63 |

The other 612 say no result, so only rustc looked at them.

## What went wrong

- **A silent mistake.** `f.to_bits()` came out as `f as u64`. The typed tree has
  one `Cast` for both. rustc accepts it, and the corpus has no program that
  notices; it was found by reading the output. `tests/floats.prvb` fails without
  the fix. The generator is therefore trusted code, and running a package's own
  tests in Rust is the check that it needs.
- Rust's borrow checker refuses some accepted programs: a move out of `&mut`
  that is filled again, two elements at indices proved different.
- A lifetime that only ghost fields mention is unused in Rust (`E0392`).

## Not done

C imports, custom allocators and arenas (stable Rust's `Vec` has no allocator),
statics, handles, `impl Trait` results of several places. `side::equal(..)` is
printed with `use shapes::side::equal`. A parameter that only proofs use gives
an "unused variable" warning.
