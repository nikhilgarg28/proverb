# RFC 0097: Labels on loops and blocks

- **Status:** draft
- **Issue:** issues/loop-labels.md
- **Supersedes:** none

## Summary

A loop may be named, and `break` and `continue` may say which loop they
are of: `'rows: while .. { .. break 'rows; .. }`. A labeled `break` proves
the `gives` of the loop it names, and a labeled `continue` proves that
loop's kept bindings again. RFC 0040 left labels out and said a labeled
`break` would do the first. A plain block may be named too, and `break`
with its label leaves it early. The RFC also makes a loop forget only the
facts that a path back to its top invalidates, which a labeled `continue`
needs in practice.

No rule of the core changes, and nothing is added to the trust model.
Nothing here is implemented on `main`. A local prototype of the parser,
the typer and the elaborator gives every example below the outcome that
this RFC states; the last section says what it lacks.

## Motivation

A search through a grid stops at the first match. Without labels it needs
a flag, a test of the flag after the inner loop, and a proof that ties the
flag to what was found:

```
fn row_of(g: &[[u32; 4]; 3], k: u32) -> usize {
    let mut i = 0usize;
    'rows: while i < 3 {
        let mut j = 0usize;
        while j < 4 {
            if g[i][j] == k { break 'rows; }
            j = j + 1;
        }
        i = i + 1;
    }
    i
}
```

The core has had labeled jumps from the start: every `break` and
`continue` in it names its loop (chapter 13). Only the surface has no way
to write one.

A block that is left early serves the code that several tests may skip,
and that is followed by more:

```
'done: {
    if cached(k) { break 'done; }
    for x in xs {
        if x == k { break 'done; }
    }
    miss(k);
}
finish(k);
```

Without it the rest nests one level deeper at each test, or moves into a
function of its own that returns early. Asm code (RFC 0121, proposed)
needs such jumps, about 6% of the shipped functions scanned for it have
them, and one rule for all code is simpler than one for asm code alone.

## Design

### Spelling

The label is written as in Rust: `'rows: while c { .. }`, `break 'rows`,
`continue 'rows`. With a value and proofs, the label comes first:
`break 'rows v # (p)`. The quote is what keeps two readings apart.
`break rows` already means "break with the value of `rows`", and in
`while h: c` a plain name and a colon already name a proof.

`'a` stays an error for a lifetime (P0005), and `'a'` stays a character.

### What a label names

A label is in scope in its loop's body and nowhere else. The head, the
`gives` and the `else` block of a loop are outside the loop, as an
unlabeled `break` there already is. A closure's body is a function of its
own, so no jump leaves it. A block's label is in scope inside the block.

A loop or block may not reuse the label of one around it. The reader of
`break 'a` then needs to find only one `'a`.

A `break` or `continue` without a label is always of a loop. So putting a
label on a block, or taking it off, never changes where the other jumps
in it go.

### Facts and values

A labeled `break` is an exit of the loop it names and of no loop between.
It therefore gives that loop's value and proves that loop's `gives`:

```
let r # (e) = 'outer: loop gives(@(i > 3)) {
    i = i + 1;
    loop {
        if h: i > 3 { break 'outer i # (h); }
        break;
    }
};
```

A labeled `continue` is a path back to the top of the loop it names, so
the bindings that loop keeps must hold there. Both end the scopes they
leave, as `return` does.

### Labeled blocks

`break 'done` leaves the block `'done`, and what follows the block runs
next. The block has no value and no `gives`, so this `break` passes
nothing, and `continue 'done` is an error. A block that gives a value
early is what `loop { .. break v; }` and a function already are.

The end of the block is a merge, as the end of an `if` is, so nothing new
has to be learned about facts. A fact from before the block stays known
unless a path that arrives writes its place. What a path proves inside the
block leaves it only in a kept binding:

```
let mut r = 0u32;
let mut le: @(r <= 10) = _;
'done: {
    if n > 10 { r = 10; le = _; break 'done; }
    r = n;
    le = _;
}
r                       // le: r <= 10
```

### What a loop forgets

Today a loop forgets every fact about a place its body writes anywhere,
even on a path that never comes back to its top. A labeled `continue` out
of a `while` meets this at once, since it has to advance the outer
counter first:

```
'rows: while i < 10 {
    let mut j = 0;
    while j < 5 {
        if v[i] == j { i = i + 1; continue 'rows; }
        j = j + 1;
    }
    i = i + 1;
}
```

`v[i]` is rejected today, because the inner loop "writes `i`", although
`i < 10` holds on every pass. The same happens with `return` in place of
`continue 'rows`. Under `elab.loop.writes` only paths back to the top
count. A merge after an `if` or a `match` already works this way: an arm
that returns forgets nothing after it. A `try` block does too: its body is
a loop in the core that nothing comes back to. The core needs no change,
since it compares a loop's places only at the jumps that reach its head.

## Rules

| Rule | Examples |
|---|---|
| `syntax.lex.label` | `litmus-packages/loop-labels/character-value.accept.json`, `litmus-packages/loop-labels/lifetime.reject.json` |
| `syntax.loop.label` | `litmus-packages/loop-labels/break-outer.accept.json`, `litmus-packages/loop-labels/block-break.accept.json`, `litmus-packages/loop-labels/label-on-if.reject.json` |
| `ops.loop.label` | `litmus-packages/loop-labels/break-outer.accept.json`, `litmus-packages/loop-labels/block-inside-loop.accept.json`, `litmus-packages/loop-labels/closure-own-label.accept.json`, `litmus-packages/loop-labels/own-else.reject.json`, `litmus-packages/loop-labels/own-head.reject.json`, `litmus-packages/loop-labels/unknown-label.reject.json`, `litmus-packages/loop-labels/closure-boundary.reject.json`, `litmus-packages/loop-labels/block-without-loop.reject.json` |
| `ops.loop.label.distinct` | `litmus-packages/loop-labels/repeated-beside.accept.json`, `litmus-packages/loop-labels/closure-own-label.accept.json`, `litmus-packages/loop-labels/repeated-inside.reject.json`, `litmus-packages/loop-labels/block-repeats-label.reject.json` |
| `ops.loop.label.unused` | `litmus-packages/loop-labels/unused-label.accept.json` |
| `ops.loop.label.break` | `litmus-packages/loop-labels/break-outer.accept.json`, `litmus-packages/loop-labels/break-value-and-proof.accept.json`, `litmus-packages/loop-labels/break-gives-hole.accept.json`, `litmus-packages/loop-labels/break-skips-else.accept.json`, `litmus-packages/loop-labels/break-gives-unproved.reject.json`, `litmus-packages/loop-labels/break-value-type.reject.json`, `litmus-packages/loop-labels/inner-never-finishes.reject.json` |
| `ops.loop.label.continue` | `litmus-packages/loop-labels/continue-kept.accept.json`, `litmus-packages/loop-labels/continue-for.accept.json`, `litmus-packages/loop-labels/using-crossed.accept.json`, `litmus-packages/loop-labels/inner-never-finishes.accept.json`, `litmus-packages/loop-labels/continue-kept-stale.reject.json`, `litmus-packages/loop-labels/continue-leaks.reject.json` |
| `ops.block.label` | `litmus-packages/loop-labels/block-break.accept.json`, `litmus-packages/loop-labels/block-inside-loop.accept.json`, `litmus-packages/loop-labels/block-kept.accept.json`, `litmus-packages/loop-labels/block-write-then-return.accept.json`, `litmus-packages/loop-labels/block-never-ends.accept.json`, `litmus-packages/loop-labels/block-continue.reject.json`, `litmus-packages/loop-labels/block-break-value.reject.json`, `litmus-packages/loop-labels/block-value.reject.json`, `litmus-packages/loop-labels/block-fact-lost.reject.json`, `litmus-packages/loop-labels/block-leaks.reject.json`, `litmus-packages/loop-labels/block-never-ends.reject.json` |
| `elab.loop.writes` | `litmus-packages/loop-labels/write-then-leave.accept.json`, `litmus-packages/loop-labels/write-then-return.accept.json`, `litmus-packages/loop-labels/write-then-repeat.reject.json`, `litmus-packages/loop-labels/write-in-earlier-pass.reject.json` |

`ops.loop.label.unused` is a warning, so it has no rejected example.
Chapter 97 also states how `ops.reachable`, `ops.loop.gives`,
`logic.kept.loop` and `elab.join` read once a `break` or `continue` can be
of an outer loop and a `break` of a block. Their text is changed when the
RFC is accepted.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A `loop` that no `break` is of has type `!`, even when it holds a `break` of an outer loop. A labeled block has type `()`, or `!` where nothing arrives at its end. |
| Contracts, logic and proofs | A labeled `break` proves the `gives` of its loop, a labeled `continue` its kept bindings. The end of a labeled block is a merge as after an `if`. A loop forgets fewer facts (`elab.loop.writes`). |
| Ownership and permissions | Scopes between the jump and its loop or block end as at a `return`; `using` scopes are exited. |
| `try` blocks (RFC 0002) | A labeled jump may leave a `try` block, as an unlabeled one may. A `?` never takes a loop label. |
| Erasure and runtime behavior | One jump. Nothing is stored or tested. |
| Modules, compilation and caching | None; labels are local to a function's body. |
| C interoperability | None. |
| Diagnostics | An unknown label lists the labels in scope. A label known outside a closure, or in its loop's own `else`, says why it is not in scope. A label before an `if`, `match`, `using` or `try` says to put that in a block and label the block. |
| Asm code (RFC 0121, proposed) | Loops and blocks in asm code take the same labels, by these rules. An `asm` block does not see the labels around it. The labels of its parts, which take arguments and have contracts, are RFC 0121's own and stay in asm code. |
| Trust model and Lean model | No trust change. The core model already has labeled jumps, checked for outer loops since [core-continue-to-an-outer-loop](../../issues/core-continue-to-an-outer-loop.md). The reference models of the parser and the typer gain labels. |

## Alternatives

- **A plain name**, `rows: while c` and `break rows`. It collides with
  `break value` and with `while h: c`, so whether `rows` is a value would
  depend on what is in scope.
- **A count**, `break 2`. It is also a `break` with a value, and it
  changes meaning when a loop is added between.
- **Blocks that give a value**, `'found: { .. break 'found v; }`, as Rust
  has. The value then needs a `gives` to be known at all, as a loop's
  does, and `loop gives(..) { .. break v; }` already is that form. It can
  be added later with this spelling and no change to these rules.
- **Labels on loops only**, as the first draft had. Asm code would then
  have a form that ordinary code lacks.
- **Jumps with arguments**, as the parts of asm code have. In ordinary
  code a label with values and a contract is a function that is never
  returned from. A call that reuses the caller's stack frame would serve
  that better, in an RFC of its own.
- **Shadowing a label**, as Rust allows with a warning. Nothing needs it,
  and the inner loop can always take another name.
- **Leaving the facts rule as it is.** Every labeled `continue` that
  advances an outer counter then needs a kept binding beside it
  (`continue-kept.accept.json` shows the binding).
- **No labels.** A flag and a second test per loop, with a proof that ties
  the flag to the fact.

## Prior art

Rust's [loop labels](https://doc.rust-lang.org/reference/expressions/loop-expr.html#loop-labels)
give the spelling, the scope and the break with a value. Rust's labeled
blocks may give a value, and Rust allows a label to be shadowed, with a
warning.

## Unresolved questions

The open choices are on [loop-labels](../../issues/loop-labels.md), each
with a recommendation, and this RFC is written for the recommended ones.
They block the build. That blocks take labels too is decided.

Implementation, in one build PR after acceptance: the reference models of
the parser and typer, then the parser, the typer, and the written sets in
elaboration. The typed tree, the elaborator's jumps, the core, erasure and
the backends already carry labels. A labeled block elaborates as a `try`
block does, to a loop whose every path leaves it. Verification: the package cases above
with the pending-syntax marks removed, `lean-compare parse` and
`lean-compare types`, run tests that count the passes of nested loops, and
`xtask bench` for the elaborator.

The prototype is `main` of 2026-12-24 with these changes. It did what this
RFC says on all 41 cases above, and small programs that count the passes
of nested loops ran as expected. It has no unused-label warning, its lexer
tells a label from a lifetime by a shortcut, and the reference models and
the benchmarks have not been run with it. It is not part of this PR.
