# An error inside a closure points at generated code

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #558
- **Blocks:** nothing
- **Rules:** none

## Task

An error found inside a closure's body shows source the program does not
contain. For

```proverb-loose
let g = [k]|x: u32| -> u32 { let p = make(x); let o = p.o; use_own(o) };
```

where moving `p.o` out is an error, the message prints

```text
error[P0304]: a value whose type implements `Drop` ends here with a field moved out
  --> main.prvb:10:295
   |
10 | #[derive(Copy)] struct ProverbCallback280 { k : u32 , } impl ProverbLocal176Target for ProverbCallback280 { .. let p = make(x); let o = p.o; use_own(o) } } }
```

The line number is right. The column, the text and any suggested edit are
those of the generated declaration.

**Cause.** `callbacks::lower` (in the driver's pipeline) replaces each
closure by a struct and an implementation, as source tokens. Then
`proverb_syntax::expansion::expand_expressions` builds a new text and tree for
the file. The package is resolved and checked again from those, so every
later stage knows only the new text. Nothing records which of its tokens the
program wrote. This repeats until no closure is left, so a token can be
copied more than once.

**Proposed design.** Keep where each token came from:

1. A token in `expansion::Tokens` carries its place in the file it was copied
   from, if it was copied from the file being expanded. Tokens of the
   template, and tokens copied from another file's declaration, carry none.
2. `expand_expressions` builds a map from ranges of the new text to ranges of
   the text the program was read from, by way of the map of the pass before.
   A range with no origin maps to the whole closure.
3. The map and the first text stay with the parsed file. Every place that
   prints a diagnostic asks for a span in the program's own text. A suggested
   edit is kept only if all of it lies in copied tokens.

The checks themselves do not change. The work is in `proverb-syntax`, the
closure passes and the driver's error printing.

**Done when** errors and warnings inside closures of every kind (stored, passed
to a closure parameter, nested, with captures) show the program's own line and
column, and a test fails if a message contains a `Proverb..` generated name.

## Log

### 2026-12-23

Found while testing moves out of values with a `drop`. The owner has not yet
been asked who should build it.

The owner chose to keep rewriting closures and to add a map from the
rewritten text to the source, over checking closures without a rewrite.
Built in PR #558, close to the design above. The map is part of the file's
text, and only the printing of a diagnostic reads it. A token of a template
stands for the syntax it was made for, not always the whole closure. A
generated name is shown as the source it stands for. Closed.
