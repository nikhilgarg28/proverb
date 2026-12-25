# Labels on loops and blocks

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0097; leaving or continuing an outer loop
- **Rules:** `syntax.lex.label`, `syntax.loop.label`, `ops.loop.label`, `ops.loop.label.distinct`, `ops.loop.label.unused`, `ops.loop.label.break`, `ops.loop.label.continue`, `ops.block.label`, `ops.block.gives`, `ops.label.needs`, `elab.loop.writes`

## Question

The owner asked for loop labels, outer loops included, on 2026-12-22, and
settled on 2026-12-24 that a plain block may take one too
([labels-on-plain-blocks](../design/decisions/labels-on-plain-blocks.md)).
[RFC 0097](../design/rfcs/0097-loop-labels.md) proposes how they work.
Three choices are open.

| # | Question | Options | Recommended |
|---|---|---|---|
| B1 | How is a label written? | (a) as in Rust, `'rows: while ..` and `break 'rows`; (b) a plain name, which collides with `break value` and `while h: c` | (a) |
| B2 | May a loop or block reuse the label of one around it? | (a) no, it is an error; (b) yes, the inner one shadows it, with a warning, as in Rust | (a) |
| B4 | Which facts does a loop forget at its top? | (a) those about places that a path back to its top writes; (b) those about every place its body writes, as today, so that a `continue` of an outer loop after `i = i + 1` loses `i < n` in the whole inner loop | (a) |

B3 asked what takes a label, and is decided: loops and plain blocks. A
block gives a value, decided on 2026-12-25.

B4 has an effect without labels too: it accepts a program whose inner
loop writes a place and then returns. It says which paths count, not which
places: that a loop forgets only the fields it writes is separate work.

## Log

### 2026-12-22

Raised with the draft of RFC 0097.

### 2026-12-24

B3 decided, in the discussion of asm code. The draft had recommended loops
only. Asm code needs labeled blocks, and the owner agreed to have them in
ordinary code too, with no arguments and no value.

A fresh review of the draft found no unsound rule and these points, each
answered in the text or by a case:

- `elab.loop.writes` contradicted a sentence of `ops.loop.gives` about the
  `else` block. The sentence is now revised, for `for` too, and the rule
  defines a path back and says what holds at an exit.
- The end of a labeled block did not merge moved values as an `if` does. It
  is now a join point of the core.
- A kept binding is a proof after a labeled block only if every path that
  arrives proves it. The text left that open.
- The revisions of `syntax.expr`, `syntax.stmt`, `syntax.rust` and part of
  `ops.reachable` were missing, and so were the parentheses around a
  labeled value of a `break`, keyword labels, labels in logic code and
  jumps out of a `try` block.
- Three rejected cases had a second error.
- A `break` in the `else` block of an inner loop is of the inner loop in
  today's compiler, against RFC 0040. It needs no label to show and is
  fixed on its own.
- A loop refuses a value moved before only some of its exits:
  [loop-exit-moved-on-one-path](loop-exit-moved-on-one-path.md).

### 2026-12-25

RFC 0121 was accepted with labels of its own, which name places and not
loops or blocks. Asm code no longer uses the labels of RFC 0097, so this
issue does not block it. The text of RFC 0097 says so now; no rule changed.

Later that day the owner asked for the two kinds of label to be alike but
for the jumps they allow, and agreed that a label is a point with an
optional `needs`, of any `Fungible` types, and a loop or block a construct
with an optional `gives`
([labels-are-points-with-needs](../design/decisions/labels-are-points-with-needs.md)).

A second fresh review read `ops.label.needs`, `ops.block.gives` and the
revision of `asm.label`. What it changed: a permission is found by exactly
its type; at a way back only what the pass has brought is eligible; the
order of proofs and scope ends; what a condition, the head of a `for`, an
exit and the end of a block do to an entry; the scope of the names; and, in
asm code, that an entry moves only on a way into the label.

A third review read these answers. It found that the revision of `elab.join`
had been lost, that the condition-false exit no longer knew the entries, and
places open to two readings. All are answered in the text.

The owner then said that "blocks should obviously give values back if needed
in addition to proofs"
([blocks-give-values](../design/decisions/blocks-give-values.md)). `-> (r:
T)`, which lets a `gives` speak of the value, is a proposal made with it.

A fourth review read the value of a block and `-> (r: T)`, and found nothing
unsound. The text now also says whose a `#` after a last call is, what is
known of the value where one or several ways arrive, what `T` may read, that
`r` hides a local, and that a block's `gives` keeps its label from being
reported as unused. That an entry may not take the name `r` is stricter than
a function's signature is.

On 2026-12-25 the owner put the build off, since these labels are not on the
critical path, and took `-> (r: T)` out
([ordinary-labels-later](../design/decisions/ordinary-labels-later.md)).
RFC 0097 is merged as proposed. Its revision of `asm.label` moved to the
work on RFC 0121, whose labels are built now.
