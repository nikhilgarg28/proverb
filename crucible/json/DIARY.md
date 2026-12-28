# 02 · JSON diary

## From cursor bounds to an output model

The first useful proof was cheap. I could pass a mutable cursor down
through the parser, promise that it never goes backwards or past the end,
then return a bounded span. That let the caller slice the selected value
without another range check. A count within bounds would still allow a
writer to output nothing but zeroes.

I wanted a caller of [`compact`](src/lib.prvb) to get an actual statement
about the result. I wrote `Emitted`, a recursive proposition with three
ways to build a proof. Start at two empty prefixes. Skip one of the four
JSON whitespace bytes outside a string. Or copy the exact input byte to
the next output position and update the quote and escape state. A copy
is required inside a string, even for a space. `Compact` requires a
derivation covering the entire input. The [client](tests/documents.prvb)
obtains it on success with `let _trace: @json::Compact(...) = _`.

This was the most pleasant proof of the three programs. The loop could
extend a proof one constructor at a time, mirroring the two branches
already there. I didn't have to prove a list concatenation theorem.
Naming the nine parts of the copy step was worth it. With nine holes,
P0312 pointed at the entire constructor. With names, it pointed at the
specific missing fact. I also needed an explicit `subst` to turn the
final cursor into the input length.

## Where it stops

In scratch copies, writing zero, stripping spaces inside strings, and
toggling quote state on byte 35 each got P0312. Swapping the operands
of `quoted || !blank` checked. Ignoring the field name and always picking
the last top-level value also checked. The missing-key assertion in
`last_equal_key_wins` failed.

This distinction matters for clients. The proof specifies how existing
bytes are compacted. It does not define JSON grammar, establish that
`valid` recognizes it, or relate the selected span to the requested key.
`project` calls the verified writer, but its public contract only exposes
the length facts. I would want a decoded object model before promising
last-key-wins behavior to another package.

## Writing and testing

Rust habits made the fixtures harder than the parser. A byte character
works. A byte string in the same position failed during checking. I used
arrays of byte characters and generated the larger cases with Python.
`?` on cursor helpers worked well. Ignoring a returned value required
`let _ =` (P0289). I split short-circuit calls that both mutated the
cursor and carried an explicit bounds fact across each branch. The short
version lost the proof at the next call.

All six client tests passed in both profiles. The optional comparison
passed 95 required acceptances, 188 rejections and 16 Python projections.
The named cases made a failed input easy to locate. The corpus also let
me exercise two enormous malformed inputs without writing giant literals.

### Reduced cases

Each of these independent library files got P0300 under `proverb check`.
The first reports a string literal the compiler cannot read.

```proverb
fn first(b: &[u8]) -> bool { b.len() > 0 && b[0] == b'a' }
pub fn example() -> bool { first(b"abc") }
```

The second reports an unsupported model expression. Binding the slice
first, then taking its snapshot, worked in the client.

```proverb
pub fn example() {
    let a = [1u8];
    let _s = std::logical::snapshots<u8>(snap!(a[..]));
}
```

## Timings

The [shared run](../README.md#measurements) gave medians of 324.16 ms
to check, 442.31 ms to build in development, 367.10 ms to rebuild, and
554.17 ms to build in release. All 20 typed bodies were reused on every
rebuild, yet `chapter13-check` alone took 136.81 ms. Rebuilds ranged
from 311 to 719 ms. I would not rely on a fixed speedup. Parsing,
projecting, compacting and checksumming the 73-byte fixture took 276 ns
per call in batches of 65,536. That's a small, cache-friendly document.
