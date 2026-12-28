# 01 · LZ4 blocks

[decode](src/lib.prvb) takes an independent [LZ4 block](https://github.com/lz4/lz4/blob/dev/doc/lz4_Block_format.md)
and a caller-owned output slice. It returns `Some(n)` for the number of bytes
written, including `Some(0)` for the single zero token. `None` reports a
malformed block or insufficient space. Discard any partial output on failure.
There is no heap allocation, frame header, checksum or external dictionary.

A match can be longer than its distance. With two bytes of history `ab`,
a distance of two and a length of seven, the next seven bytes are `abababa`.
The decoder must read the bytes it just wrote. The contract of `expand`
requires a positive distance into the available history and enough space
for the whole match. The proof also preserves the history and relates
every newly written byte to the one at the given distance.

## A spec for short literal blocks

The [spec](src/spec.prvb) pairs a short encoder with an infallible call
to the existing decoder. Its [implementation](src/impl.prvb) proves that
decoding recovers every input byte for lengths 0 through 14, given a block
buffer exactly one byte longer and sufficient output space. A
[client](tests/blocks.prvb#L130) applies the theorem and tests both limits.
Two distinct blocks can decode to the same bytes.

## Checked guarantees

On success [decode](src/lib.prvb#L192) returns a count within the original
capacity and a [derivation](src/block.prvb) relating the whole input to
the output prefix. It covers tokens, extension bytes, literals, offsets,
overlapping matches and terminal restrictions. A [client](tests/blocks.prvb)
uses the proof to identify the last byte of a nonempty result.

For a single short literal run with enough room, the client also proves
success and equality of every output byte to its corresponding literal.
General acceptance of compressed blocks remains a test obligation.
The [diary](DIARY.md) includes failed proofs, deliberate mistakes and
the effect of a small helper on the optimized copy loop.

## Checks

Run these commands from the repository root after [building the driver](../PROGRAMS.md#run-a-benchmark).

```sh
compiler/target/release/proverb test --manifest-path examples/lz4/Proverb.toml
python3 examples/lz4/compare.py
python3 examples/bench.py lz4
```

The [package tests](tests/blocks.prvb) cover overlap, extension bytes, exact
and short buffers, malformed offsets, truncation and terminal restrictions.
The optional [comparison](compare.py) needs Python 3.9+ and the system
liblz4 shared library. It asks the library to compress 21 deterministic inputs
and generates Proverb tests in a temporary package to check each decoded
length and byte. The benchmark has no liblz4 dependency.

Try these changes separately in a scratch copy to see what each check catches.

- Remove the `distance == 0` guard. The call to `expand` fails with P0312.
- Return five for short matches in `tail_required`. The twelve-byte
  condition fails with P0312.
- Reject the input as soon as it needs a back-reference. This still
  checks. Two tests catch the refusal.

## Work per call

[bench](src/main.prvb) builds a 32-byte block from the seed. Four literals
and a 12-byte match give 16 bytes of history. A 4,075-byte match at distance
13 and five final literals complete a 4 KiB page. The call includes buffer
initialization, decoding and summing all bytes. The four answers in
[bench.json](bench.json) are the sums of pages decoded with
`LZ4_decompress_safe` for seeds 42 through 39.

## First measurements

The first ten samples used the release driver built from `6537054` on
Linux x86-64 (AMD EPYC 9V74, Rust 1.101.0). The standard library was warm.
The measurement command was `python3 examples/bench.py lz4 --samples 10 --json`.

| Operation | Median |
|---|---:|
| Check | 139.27 ms |
| Development build with Cranelift | 188.19 ms |
| Unchanged development rebuild | 185.46 ms |
| Release build with LLVM 23 | 204.31 ms |
| Release decode and sum, 32,768 calls per sample | 1.80 µs per page |

All ten clean builds in each profile recomputed five typed bodies. All ten
rebuilds reused the five. A rebuild still spent a median 34.32 ms in
`chapter13-check`. Development builds ranged from 167 to 299 ms on this
shared machine, so the small difference between build and rebuild times
does not establish a speedup.
