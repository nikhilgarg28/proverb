# RFC 0097: Labels on loops and blocks

- **Status:** proposed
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

A label is a point in the code, and a loop or block is a construct with an
end. So a label may have a `needs`, which every way to the point brings,
and a loop or labeled block may have a `gives`, which every way out proves.
Asm code has points and no constructs, and its labels follow the same rules.

No rule of the core changes, and nothing is added to the trust model.
Nothing here is implemented on `main`. A local prototype was run on every
example below; the last section says how it did and what it lacks.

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
function of its own that returns early.

## Design

### Spelling

The label is written as in Rust: `'rows: while c { .. }`, `break 'rows`,
`continue 'rows`. With a value and proofs, the label comes first:
`break 'rows v # (p)`. The quote is what keeps two readings apart.
`break rows` already means "break with the value of `rows`", and in
`while h: c` a plain name and a colon already name a proof.

`'a` stays an error for a lifetime (P0005), and `'a'` stays a character.
As in Rust, a labeled loop that is the value of a `break` stands in
parentheses, so that `break 'a: loop { .. }` is not read as a `break` of
`'a`.

### What a label names

A label is in scope in its loop's body and nowhere else. The head, the
`gives` and the `else` block of a loop are outside the loop, as an
unlabeled `break` there already is. A closure's body is a function of its
own, so no jump leaves it. A block's label is in scope inside the block.

A loop or block may not reuse the label of one around it. The reader of
`break 'a` then needs to find only one `'a`.

A `break` or `continue` without a label is always of a loop. So putting a
label on a block, or taking it off, never changes where the other jumps
in it go. Rust instead rejects an unlabeled `break` inside a labeled block
(E0695), to keep a reader from taking it for the block's.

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
next. `continue 'done` is an error: it would make the block a loop that
does not look like one. The block gives the value of its last expression,
or `v` at a `break 'done v`.

The end of the block is a merge, as the end of an `if` is, so nothing new
has to be learned about facts or moved values. A fact from before the
block stays known unless a path that arrives writes its place. A value
that only some of the paths move is dropped on the others and is gone
after the block. What the paths prove inside the block leaves it through
its `gives`, as it leaves a loop:

```
let mut r = 0u32;
let () # (le) = 'done: gives(@(r <= 10)) {
    if n > 10 { r = 10; break 'done; }
    r = n;
};
```

A `gives` often has to speak of the value. `-> (i: usize)` names it, as in
a function's signature:

```
let i = 'find: -> (i: usize) gives(@(i < xs.len())) {
    for j in 0..xs.len() {
        if xs[j] == k { break 'find j; }
    }
    0 # (some)
};
```

RFC 0040 left this out for loops: a `gives` could not mention the value of a
`break`. Loops now take the same form, so that the two stay alike. A block
with a `needs`, a value and a `gives` is then a function written in place,
which can assign the locals around it.

A block's contract needs a label. A plain block's facts end with it, unless they are
about values that are still there, so a `gives` is of use there too, and a
label is short.

After an `if` the compiler knows the value as `if c { t1 } else { t2 }`.
After a block that several paths leave there is no such term to write, so
what each path knew of its value is lost unless the `gives` says it. That
is how a loop with several `break`s is today.

### What a label asks for

`continue 'next` goes to the point that `'next:` names, so that is where to
say what each way there has to bring:

```
'next: needs(@(i <= n))
while i < n {
    if v[i] == k { return i; }
    i = i + 1;
}
```

The way in from above, the end of the body and each `continue` prove `i <=
n`. With a kept binding the same loop reads

```
let mut le: @(i <= n) = _;
while i < n {
    if v[i] == k { return i; }
    i = i + 1;
    le = _;
}
```

and proves the same at the same places. The `needs` is what a function's is: a list of entries
of any `Fungible` type, permissions included, each of which may have a name
and may depend on the ones before it.

A proof that is built by hand is passed at a `continue`, `continue 'next #
(_, more)`. A `let` that binds it is enough too, since the end of the body
finds it.

This is a loop invariant, which the language has so far refused to have.
It is not a construct of its own here: it is what a contract on a label
means where the label stands before a loop. Kept bindings stay, and serve
better in three cases:

- The fact is used after the loop. An entry of the `needs` ends with the
  loop, as every fact inside a loop does, and has to be stated again in the
  loop's `gives`. A kept binding is still there.
- The place is written inside a branch, and the proof has to be given
  there, because what a branch proves about a new value is not known after
  the branches meet. A `continue` in the branch does it too.
- Only some of the passes change the proof, and it is built by hand.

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
count, and at an exit also the way from the top to that exit. The `else`
block of a loop and the code after it gain the same facts, which revises a
sentence of `ops.loop.gives`. A merge after an `if` or a `match` already
works this way: an arm that returns forgets nothing after it. The core
needs no change, since it compares a loop's places only at the jumps that
reach its head.

This rule says which paths count. Which places a write to a part of a
local counts for is `core.check.loop`'s to say, and is being changed
separately, so that a loop forgets only the fields it writes.

## Rules

| Rule | Examples |
|---|---|
| `syntax.lex.label` | `litmus-packages/loop-labels/character-value.accept.json`, `litmus-packages/loop-labels/lifetime.reject.json`, `litmus-packages/loop-labels/keyword-label.reject.json`, `litmus-packages/loop-labels/underscore-label.reject.json` |
| `syntax.loop.label` | `litmus-packages/loop-labels/break-outer.accept.json`, `litmus-packages/loop-labels/block-break.accept.json`, `litmus-packages/loop-labels/label-on-if.reject.json`, `litmus-packages/loop-labels/break-labeled-value.accept.json`, `litmus-packages/loop-labels/break-labeled-value.reject.json`, `litmus-packages/loop-labels/value-name-without-gives.reject.json` |
| `ops.loop.label` | `litmus-packages/loop-labels/break-outer.accept.json`, `litmus-packages/loop-labels/block-inside-loop.accept.json`, `litmus-packages/loop-labels/closure-own-label.accept.json`, `litmus-packages/loop-labels/own-else.reject.json`, `litmus-packages/loop-labels/own-head.reject.json`, `litmus-packages/loop-labels/unknown-label.reject.json`, `litmus-packages/loop-labels/closure-boundary.reject.json`, `litmus-packages/loop-labels/block-without-loop.reject.json`, `litmus-packages/loop-labels/else-jump-of-outer.accept.json`, `litmus-packages/loop-labels/logic-code.reject.json` |
| `ops.loop.label.distinct` | `litmus-packages/loop-labels/repeated-beside.accept.json`, `litmus-packages/loop-labels/closure-own-label.accept.json`, `litmus-packages/loop-labels/repeated-inside.reject.json`, `litmus-packages/loop-labels/block-repeats-label.reject.json` |
| `ops.loop.label.unused` | `litmus-packages/loop-labels/unused-label.accept.json` |
| `ops.loop.label.break` | `litmus-packages/loop-labels/break-outer.accept.json`, `litmus-packages/loop-labels/break-value-and-proof.accept.json`, `litmus-packages/loop-labels/break-gives-hole.accept.json`, `litmus-packages/loop-labels/break-skips-else.accept.json`, `litmus-packages/loop-labels/break-gives-unproved.reject.json`, `litmus-packages/loop-labels/break-value-type.reject.json`, `litmus-packages/loop-labels/inner-never-finishes.reject.json`, `litmus-packages/loop-labels/try-crossed.accept.json` |
| `ops.loop.label.continue` | `litmus-packages/loop-labels/continue-kept.accept.json`, `litmus-packages/loop-labels/continue-for.accept.json`, `litmus-packages/loop-labels/using-crossed.accept.json`, `litmus-packages/loop-labels/inner-never-finishes.accept.json`, `litmus-packages/loop-labels/continue-kept-stale.reject.json`, `litmus-packages/loop-labels/continue-leaks.reject.json` |
| `ops.block.label` | `litmus-packages/loop-labels/block-break.accept.json`, `litmus-packages/loop-labels/block-inside-loop.accept.json`, `litmus-packages/loop-labels/block-kept.accept.json`, `litmus-packages/loop-labels/block-write-then-return.accept.json`, `litmus-packages/loop-labels/block-never-ends.accept.json`, `litmus-packages/loop-labels/block-continue.reject.json`, `litmus-packages/loop-labels/block-break-value.accept.json`, `litmus-packages/loop-labels/block-value.accept.json`, `litmus-packages/loop-labels/block-value-types.reject.json`, `litmus-packages/loop-labels/block-break-without-value.reject.json`, `litmus-packages/loop-labels/block-value-fact.accept.json`, `litmus-packages/loop-labels/block-value-fact-lost.reject.json`, `litmus-packages/loop-labels/block-value-operand.accept.json`, `litmus-packages/loop-labels/block-fact-lost.reject.json`, `litmus-packages/loop-labels/block-leaks.reject.json`, `litmus-packages/loop-labels/block-never-ends.reject.json`, `litmus-packages/loop-labels/block-moved-on-one-path.accept.json`, `litmus-packages/loop-labels/block-field-moved.accept.json`, `litmus-packages/loop-labels/inside-try.accept.json`, `litmus-packages/loop-labels/block-moved-then-used.reject.json`, `litmus-packages/loop-labels/block-kept-stale.reject.json` |
| `ops.block.gives` | `litmus-packages/loop-labels/block-gives.accept.json`, `litmus-packages/loop-labels/block-gives-tail.accept.json`, `litmus-packages/loop-labels/block-gives-unproved.reject.json`, `litmus-packages/loop-labels/block-gives-without-label.reject.json` |
| `ops.loop.gives.value` | `litmus-packages/loop-labels/block-gives-value.accept.json`, `litmus-packages/loop-labels/loop-gives-value.accept.json`, `litmus-packages/loop-labels/gives-value-unproved.reject.json`, `litmus-packages/loop-labels/gives-value-name-inside.reject.json`, `litmus-packages/loop-labels/gives-value-while.accept.json`, `litmus-packages/loop-labels/gives-value-while.reject.json`, `litmus-packages/loop-labels/gives-value-and-place.accept.json`, `litmus-packages/loop-labels/gives-value-tail-call.accept.json`, `litmus-packages/loop-labels/gives-value-tail-call.reject.json` |
| `ops.label.needs` | `litmus-packages/loop-labels/needs-loop.accept.json`, `litmus-packages/loop-labels/needs-continue-proof.accept.json`, `litmus-packages/loop-labels/needs-end-finds-proof.accept.json`, `litmus-packages/loop-labels/needs-outer-fact.accept.json`, `litmus-packages/loop-labels/needs-in-branches.accept.json`, `litmus-packages/loop-labels/needs-and-gives.accept.json`, `litmus-packages/loop-labels/needs-for.accept.json`, `litmus-packages/loop-labels/needs-permission.accept.json`, `litmus-packages/loop-labels/needs-permission-same.accept.json`, `litmus-packages/loop-labels/needs-permission-index.reject.json`, `litmus-packages/loop-labels/needs-condition-writes.reject.json`, `litmus-packages/loop-labels/needs-name-in-gives.reject.json`, `litmus-packages/loop-labels/needs-entry-unproved.reject.json`, `litmus-packages/loop-labels/needs-end-unproved.reject.json`, `litmus-packages/loop-labels/needs-plain-continue.reject.json`, `litmus-packages/loop-labels/needs-after-loop.reject.json`, `litmus-packages/loop-labels/needs-name-after-loop.reject.json`, `litmus-packages/loop-labels/needs-for-item.reject.json`, `litmus-packages/loop-labels/needs-run-time-type.reject.json`, `litmus-packages/loop-labels/continue-entries-without-needs.reject.json` |
| `asm.label` | `litmus-packages/asm-code/label-names-a-need.accept.json`, `litmus-packages/asm-code/label-need-named-before-it.reject.json` |
| `elab.loop.writes` | `litmus-packages/loop-labels/write-then-leave.accept.json`, `litmus-packages/loop-labels/write-then-return.accept.json`, `litmus-packages/loop-labels/write-then-repeat.reject.json`, `litmus-packages/loop-labels/write-in-earlier-pass.reject.json`, `litmus-packages/loop-labels/write-then-leave-else.accept.json`, `litmus-packages/loop-labels/write-then-break.reject.json`, `litmus-packages/loop-labels/write-in-false-branch.reject.json` |
| `ops.reachable` | `litmus-packages/loop-labels/inner-never-finishes.accept.json`, `litmus-packages/loop-labels/while-else-never-ends.reject.json` |

The rows of `ops.reachable` and `asm.label` are for their revised text.
`ops.loop.label.unused` is a warning, so it has no rejected example, and
the build PR tests its rendered text. Chapter 97 also states how
`syntax.expr`, `syntax.stmt`, `syntax.rust`, `ops.reachable`,
`ops.loop.gives`, `logic.kept`, `logic.kept.loop`, `elab.join` and
`asm.label` read once a `break` or
`continue` can be of an outer loop and a `break` of a block. Their text is
changed when the RFC is accepted.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A `loop` that no `break` is of has type `!`, even when it holds a `break` of an outer loop. A labeled block has the type of its value, or `!` where nothing arrives at its end. |
| Contracts, logic and proofs | A labeled `break` proves the `gives` of its loop, a labeled `continue` its kept bindings. The end of a labeled block is a merge as after an `if`. A loop forgets fewer facts (`elab.loop.writes`). |
| Ownership and permissions | Scopes between the jump and its loop or block end as at a `return`; `using` scopes are exited. The end of a labeled block merges moved values as an `if` does (`values.open.join`). |
| `try` blocks (RFC 0002) | A labeled jump may leave a `try` block, as an unlabeled one may, and wraps nothing. A `?` inside a labeled block goes to the `try` block around it. |
| Erasure and runtime behavior | One jump. Nothing is stored or tested, unless an entry of a `needs` has a type that is not erased, which is held as a parameter is. |
| Modules, compilation and caching | None; labels are local to a function's body. |
| C interoperability | None. |
| Diagnostics | An unknown label lists the labels in scope. A label known outside a closure, or in its loop's own `else`, says why it is not in scope. A label before an `if`, `match`, `using` or `try` says to put that in a block and label the block. |
| Asm code (RFC 0121, accepted) | A label is a point with an optional `needs` in both. In asm code jump instructions go to it from anywhere in the block. Asm code has no `break`, `continue` or loops, and neither kind of label is seen across the edge of an `asm` block. `asm.label` is revised so that the rest is the same: named entries in a `needs`, and a warning for an unused label. |
| Trust model and Lean model | No trust change. The core model already has labeled jumps, checked for outer loops since [core-continue-to-an-outer-loop](../../issues/core-continue-to-an-outer-loop.md). The reference models of the parser and the typer gain labels. |
| Logic functions and proofs | A label there is an error, since nothing jumps. |

## Alternatives

- **A plain name**, `rows: while c` and `break rows`. It collides with
  `break value` and with `while h: c`, so whether `rows` is a value would
  depend on what is in scope.
- **A count**, `break 2`. It is also a `break` with a value, and it
  changes meaning when a loop is added between.
- **Blocks without a value**, as the drafts before had. The value of a block
  would then have to be assigned to a local outside it.
- **A dependent pair in place of `-> (i: usize)`**, `break 'find (j, _)`. It
  says the type again where the value is bound, and the proof is then part
  of a value and not known by itself.
- **Labels on loops only**, as the first draft had. The code after
  several early exits then needs a function of its own or a loop that runs
  once.
- **Kept bindings alone**, as the draft of 2026-12-24 had. Of the 104 kept
  bindings in the standard library and the examples, 73 are only ever
  assigned `_`. They say the same thing twice, once where they are declared
  and once at each way back. In the standard library there are 72 of these.
  With the assignment moved to the end of the loop's body, where a `needs`
  proves it, the 54 that are not assigned inside a branch still check. The
  other 18 need a `continue` in the branch, or stay kept bindings.
- **`needs` on loop labels known after the loop.** A fact would then leave
  a loop without a `gives`, which RFC 0040 decided against.
- **`continue` on a block.** It is `loop` written differently.
- **Shadowing a label**, as Rust allows with a warning. Nothing needs it,
  and the inner loop can always take another name.
- **Leaving the facts rule as it is.** Every labeled `continue` that
  advances an outer counter then needs a kept binding beside it
  (`continue-kept.accept.json` shows the binding).
- **No labels.** A flag and a second test per loop, with a proof that ties
  the flag to the fact.

## Prior art

Rust's [loop labels](https://doc.rust-lang.org/reference/expressions/loop-expr.html#loop-labels)
give the spelling, the scope, the break with a value and the parentheses.
Java and JavaScript have the same labeled blocks. In WebAssembly a branch
to a `block` goes to its end and a branch to a `loop` to its start. Zig's
labeled `switch` can be run again with `continue`. Dafny, Why3 and Verus
write an invariant on the loop, where here it stands on the label.
Rust differs in two ways: a label
may be shadowed, with a warning, and an unlabeled `break` or `continue`
directly inside a labeled block is an error (E0695).

## Unresolved questions

The cases with a permission also need `logic.transport` (RFC 0080) and a
loop that gives a permission, which the compiler does not have yet. Their
marks stay until it does.

The open choices are on [loop-labels](../../issues/loop-labels.md), each
with a recommendation, and this RFC is written for the recommended ones.
They block the build. That blocks take labels too is decided.

Implementation, in one build PR after acceptance: the reference models of
the parser and typer, then the grammar notes, the parser, the typer, and
the written sets in elaboration. The typed tree, the elaborator's jumps,
the core, erasure and the backends already carry labels. A labeled block
elaborates to a join point of the core, which its last statement and each
`break` of it jump to. Verification: the package cases above with the
pending-syntax marks removed, `lean-compare parse` and `lean-compare
types`, the rendered text of the unused-label warning, run tests that
count the passes of nested loops, and `xtask bench` for the elaborator.

The prototype is `main` of 2026-12-24 with labels, labeled blocks and the
facts rule. It did what this RFC says on the 55 cases that do not use
`needs`, `gives` or the value of a block. It has no unused-label warning, its lexer
tells a label from a lifetime by a shortcut, and the reference models and
the benchmarks have not been run with it. It is not part of this PR.

`needs` and a block's `gives` are not in the prototype. The kept bindings
and `loop gives` that stand in for them were written out and run on `main` of
2026-12-25 for the cases that turn on a proof, and gave the outcomes
stated. The cases about `-> (r: T)`, a block's last `() # (p)`, what is known after the loop, names, scopes, permissions and asm code are paper.

A fresh review on 2026-12-24 read the draft without `needs` and block
`gives`, and found no unsound rule. Its findings are answered in this text
and listed on the issue. A second
fresh review, on 2026-12-25, read the parts added since. It found no
unsound rule in ordinary code and one gap in the revision of asm labels,
where a permission at a conditional jump could have been kept on both ways.
Its 14 findings are answered in this text. A third
read those answers and found 12 more points: a revision of `elab.join` lost
in editing, and wording that was open to two readings. They are answered
here too. A
fourth read the value of a block and `-> (r: T)`, added after it. It found
nothing unsound and 8 places that said too little, answered here.
