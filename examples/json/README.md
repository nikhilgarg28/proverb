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
failure. The writer preserves token spellings and consumes existing values.

## A spec for field selection

The [spec](src/spec.prvb) exposes `selected` to turn a successful
`project` into evidence of the last matching field. The
[implementation](src/impl.prvb) also proves the same property for a
two-step caller that uses `locate` followed by `emit`. A buffer as long as
the document suffices for every field it can select.

For the [counter family](src/spec.prvb#L12), `project` must succeed.
The document is a single field like `{"count":123}` with the requested
name, zero or more lowercase ASCII letters, and an unsigned decimal
integer. There are no spaces, escapes or redundant leading zeroes.
Room for the digits suffices. The [client](tests/documents.prvb#L292)
can return a plain length and evidence about the selected value.

## Checked guarantees

A successful parse covers the whole input under the example's grammar.
The [projection client](tests/documents.prvb#L173-L196) uses the
[public theorem](src/impl.prvb#L34-L45) to show the selected field
matches the requested name and every later top-level field differs.
`Compact` relates the returned bytes to precisely this field's source span.

To separate validation from writing, `locate(input, key)` returns
`None` on rejection, an empty span when there is no match, or the selected
half-open span. [write_field](src/lib.prvb#L359-L405) takes a nonempty span,
the logical key and evidence that the span came from this input and query.
The [emit wrapper](src/impl.prvb#L47-L67) proves writing that
span into a buffer at least as large as the span must succeed.

Outside the counter family, success is conditional. The [diary](DIARY.md) covers
which failures are still possible, mutations that the proofs reject and
the cost of the stronger contracts.

## Checks

After [building the driver](../PROGRAMS.md#run-a-benchmark), run from the root

```sh
compiler/target/release/proverb test --manifest-path examples/json/Proverb.toml
python3 examples/json/compare.py
python3 examples/json/compare.py /path/to/JSONTestSuite
python3 examples/bench.py json --samples 10
```

The [client tests](tests/documents.prvb) include exact and short buffers,
quoted whitespace, duplicate keys and malformed input after a match.
[compare.py](compare.py) generates 24 projections using Python's `json`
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
