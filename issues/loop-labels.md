# Loop labels

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0097; leaving or continuing an outer loop; the loop labels of assembly code
- **Rules:** `syntax.lex.label`, `syntax.loop.label`, `ops.loop.label`, `ops.loop.label.distinct`, `ops.loop.label.unused`, `ops.loop.label.break`, `ops.loop.label.continue`, `elab.loop.writes`

## Question

The owner asked for loop labels, outer loops included, on 2026-12-22.
[RFC 0097](../design/rfcs/0097-loop-labels.md) proposes how they work.
Four choices are open.

| # | Question | Options | Recommended |
|---|---|---|---|
| B1 | How is a label written? | (a) as in Rust, `'rows: while ..` and `break 'rows`; (b) a plain name, which collides with `break value` and `while h: c` | (a) |
| B2 | May a loop reuse the label of a loop around it? | (a) no, it is an error; (b) yes, the inner one shadows it, with a warning, as in Rust | (a) |
| B3 | What takes a label? | (a) loops only; (b) blocks too, `'found: { .. break 'found v; }` | (a), blocks can come later |
| B4 | Which facts does a loop forget at its top? | (a) those about places that a path back to its top writes; (b) those about every place its body writes, as today, so that a `continue` of an outer loop after `i = i + 1` loses `i < n` in the whole inner loop | (a) |

B4 has an effect without labels too: it accepts a program whose inner
loop writes a place and then returns.

## Log

### 2026-12-22

Raised with the draft of RFC 0097.
