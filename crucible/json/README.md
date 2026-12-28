# 02 · JSON reader and writer

The [reader](src/lib.prvb) works on UTF-8 byte slices. It validates strings,
escapes and surrogate pairs, scans numbers without converting them, and
accepts at most 64 nested arrays and objects. It rejects a leading BOM,
unpaired surrogates and trailing data. It allocates no heap storage.

- `valid(input)` accepts a single complete JSON value with optional whitespace.
- `compact(input, out)` writes the value without whitespace between tokens.
  Number spellings, escapes, member order and duplicate keys survive.
- `project(input, key, out)` writes one compact value from a top-level object.
  The key is UTF-8 without quotes. Comparison decodes escapes and does no
  Unicode normalization. The last match wins. The reader still checks the
  rest of the document.

The writers return `Some(n)` for the first `n` bytes or `None` for invalid
input, a failed selection or insufficient space. Discard partial output on
failure. Both prove that the count fits both slices and the output keeps
its length. On success `compact` also gives the caller a proof of
`Compact`, the byte relation in the [diary](DIARY.md). The grammar and
choice of field are tested. This writer reserializes existing tokens and
does not construct arbitrary new values.

## Checks

After [building the driver](../README.md#run-a-benchmark), run from the root

```sh
compiler/target/release/proverb test --manifest-path crucible/json/Proverb.toml
python3 crucible/json/compare.py
python3 crucible/json/compare.py /path/to/JSONTestSuite
python3 crucible/bench.py json --samples 10
```

The [client tests](tests/documents.prvb) include exact and short buffers,
quoted whitespace, duplicate keys and malformed input after a match.
[compare.py](compare.py) generates 16 projections using Python's `json`
and checks the four benchmark answers. With a local
[JSONTestSuite](https://github.com/nst/JSONTestSuite/tree/1ef36fa01286573e846ac449e8683f8833c5b26a)
checkout it also tests every required acceptance and rejection in
`test_parsing`. The 35 implementation-dependent cases are excluded.

## Work per call

[bench](src/main.prvb) constructs a 73-byte object, varying a decimal digit
with the seed. It initializes a 64-byte buffer, parses the full object,
selects `row`, compacts that nested array, and folds every output byte into
a rolling checksum. The [first measurements](DIARY.md#timings) include
all of this work.
