# Should a logical range index require both endpoints to fit?

- **Kind:** decision
- **Status:** open
- **Blocks:** half-open range notation for logical lists
- **Rules:** `logic.index.sublist`, `logic.index.list`, `ops.index`, `ops.split`

## Question

[RFC 0189](../design/rfcs/0189-logical-ranges.md) proposes
`s[i..j]` with evidence that `i <= j` and `j <= s.len()`. Keep the
total `sublist` method for intentional clipping. Making the brackets
total too would let a too-short copy satisfy an equality of two
truncated lists. Requiring evidence for both spellings would make
intentional clipping more cumbersome.

Should logical receiver selection use the existing list type and
one projected list, or a new logical indexing trait? I recommend the
former until a client needs different indexing behavior. The result
is another list and already supports nesting. No change to the
runtime accessor or const-array receiver decision is needed.

## Log

### 2026-12-29

A bounded generic `xs[lo..hi]` on `6537054ed` parses but fails with
P0300. With the slice draft, standard library lemmas convert bounded
pointwise agreement to equality of selected lists. The reverse
conversion needs both physical bounds.
