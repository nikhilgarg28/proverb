# 97. Proposed: labels on loops and blocks (RFC 0097)

**Every rule in this chapter is proposed by
[RFC 0097](../design/rfcs/0097-loop-labels.md). None is accepted or
implemented.** If it is accepted, `syntax.lex.label` and
`syntax.loop.label` move to chapter 30, the `ops.loop.label` rules and
`ops.block.label` to chapter 6 and `elab.loop.writes` to chapter 14.

## Syntax

r[syntax.lex.label]
A label is `'` and a name directly after it, with no `'` directly after
the name: `'rows` is a label, `'r'` is a character. The name is not a
keyword and not `_` alone. A label stands only before the `:` that names a
loop or a block and directly after `break` or `continue`. Anywhere else,
`&'a T` included, it is an error; a lifetime is a parameter with a plain
name.

r[syntax.loop.label]
A label and `:` may stand before `loop`, `while`, `for` and a block that
is an expression of its own, and a label may follow `break` and
`continue`:

```
labeled     = label `:` needs? (while | loop | for | ends? block)
ends        = (`->` `(` name `:` type `)`)? gives
break       = `break` label? expr? entries?
continue    = `continue` label? entries?
entries     = `#` ( `(` list(expr) `)` | `{` list(name `:` expr) `}` )
```

A labeled loop or block is an expression, also as a match arm or as the
body of a closure, and needs no `;` as a statement. A label before any
other expression, `if`, `match`, `using` and `try` included, is an error,
and so is one where the grammar asks for a `block` and not an expression,
as for a branch of an `if` or a function's body. A labeled loop or block as
the value of a `break`, labeled or not, stands in parentheses:
`break ('a: loop { .. })`. Without them a reader takes the label for the
one that `break` leaves. A `#` after `continue` belongs to it, as after
`break`. `ends` also stands where a loop's `gives` does.

## What a label names

r[ops.loop.label]
`'a: loop { .. }` names that loop `'a` in its body, nested loops included.
The label is not in scope in the loop's head, its `gives` or its `else`
block, which are outside the loop (`ops.loop.gives`), nor in the body of a
closure or a declaration written inside the loop, which is a function of
its own. `'a: { .. }` names that block `'a` inside it, in the same way.
Labels are apart from every other name: a label and a local may be spelled
alike. In a logic fn and in a proof nothing jumps, and a label is an error.

`break 'a` and `continue 'a` are those of the loop `'a`, and `break 'a`
that of the block `'a`, across any loops and blocks between. Without a
label each is of the innermost loop, labeled or not, and never of a block.
A label that names no loop or block around it is an error.

r[ops.loop.label.distinct]
A loop or block may not take the label of a loop or block it is inside.
Two of which neither is inside the other may share one.

r[ops.loop.label.unused]
A label that no `break` or `continue` uses is reported as an unused name
is, with a warning. A label whose name begins with `_`, and one that has a
`needs`, or that is of a block with a `gives`, is not reported.

## What a labeled jump does

r[ops.loop.label.break]
`break 'a` is an exit of the loop `'a` and of no loop between. Its value
is a value of the loop `'a` and has that loop's type; it proves the
entries of the `gives` of `'a`, as holes or after `#`, from the facts at
the `break`. It proves nothing for the `gives` of a loop between, runs
none of their `else` blocks nor that of `'a`, and gives them no value. A
`try` block between is left as by a `return`, with nothing wrapped
(`ops.try.control`).
After its value and entries are evaluated and proved, every scope it leaves
ends, innermost first, as at a `return`:
locals are dropped, `using` scopes are exited, and a linear value still
owned is an error.

```
let r # (e) = 'outer: loop gives(@(i > 3)) {
    i = i + 1;
    while j < n {
        if h: i > 3 { break 'outer i # (h); }   // the value and the proof of 'outer
        j = j + 1;
    }
};
```

r[ops.loop.label.continue]
`continue 'a` goes back to the top of the loop `'a`: to its test for a
`while`, to its next step for a `for`. It is a path back to the top of
`'a` for `logic.kept.loop`, so each kept binding that `'a` carries is
proved there, and each entry of the `needs` of `'a`
(`ops.label.needs`), and it is an exit of no loop. Scopes it leaves end as at
`break 'a`.

r[ops.block.label]
`'a: { .. }` is a block that `break 'a` leaves early, and what follows the
block runs next. Its value is that of its last expression or of the `break
'a v` that leaves it, all of one type, and `break 'a` alone gives `()`. As
a statement with no `;` after it a labeled block has type `()`, as any
block has. It has type `!` where nothing arrives at its end, neither its
own last statement nor a `break 'a`. `continue 'a` is an error, since a block has no
next pass. The scopes that `break 'a` leaves end as at
`ops.loop.label.break`.

The end of the block is a merge (`elab.join`) of its own last statement, if
that can finish, and of every `break 'a`. Where only one of these ways
arrives, all that it knows of the value and the places is known after the
block. Where several do, what each knows of its own value is lost, unlike
after an `if` (`elab.join.value`), and a `gives` states what to keep
(`ops.loop.gives.value`). Places are there as
`values.open.join` says. A kept binding that some path assigns is a proof
after the block if every path that arrives proves its template there. A
fact from before the block stays known unless some path that arrives writes
a place that it reads.

```
let mut miss = false;
'done: {
    while i < n {
        if v[i] == k { break 'done; }   // out of the loop and the block
        i = i + 1;
    }
    miss = true;
}
```

r[ops.block.gives]
A labeled block may state what holds when it ends, `'a: gives(@Q) { .. }`.
The `gives` holds what a loop's does and names what a loop's may
(`ops.loop.gives`). Its entries are proved at each `break 'a`, as at a
`break` of a loop, `break 'a v # (p)` included, and at the end of the
block, as at the end of a loop's `else` block, where a last `v # (p)` or `()
# (p)` passes them. The end of the block proves them if its last statement
can finish. As at the end of a function's body, a `#` directly after a call
there is that call's, and `(f(x) # (q)) # (p)` passes `p` to the `gives`; at
a `break` the last `#` is always the `break`'s. When the scopes end is said
in `ops.label.needs`. The entries are bound where the block is used, as a loop's
are, or else known unnamed. A block without a label has no `gives`.

```
let () # (le) = 'done: gives(@(r <= 10)) {
    if n > 10 { r = 10; break 'done; }
    r = n;
};
```

r[ops.loop.gives.value]
`-> (r: T)` before the `gives` of a loop or labeled block names its value
for the entries of that `gives` and nowhere else. Every way out gives a
value of type `T`; where there is none, the loop or block still has type
`!`. `T` is a template, as an entry is: it names only what is in scope
before the loop or block, and reads places as they are at the way out. In
the entries `r` hides a local of the same name, as the name of a function's
result does. It is a name, not `_`, and an entry may not take it.
Each way out proves the entries for the value that it gives: `v` at a
`break v`, the value of the last expression at the end of a block or of an
`else` block, and `()` where there is none. Where the loop or block is
used, the entries are about its value, as those of a call are about its
result.

```
let i = 'find: -> (i: usize) gives(@(i < xs.len())) {
    for j in 0..xs.len() {
        if xs[j] == k { break 'find j; }    // j < xs.len()
    }
    0 # (some)                              // some: 0 < xs.len()
};
xs[i]
```

## What a label asks for

r[ops.label.needs]
A label is a point in the code, and may state what every way to that point
brings: `'a: needs(..)`, before the loop or block. The list is what a
function's `needs` is (`fn.contract.entries`): an entry is a proof or a
value of any `Fungible` type, a permission or a tuple included, and is
erased exactly when its type is. It may have a name, and a later entry may
depend on an earlier one (`fn.contract.scope`). It is owned, with no `&` or
`&mut`. An entry is a template over the places it reads, as a kept
binding's type is (`logic.kept`), and may name only what is in scope before
the loop: not the body's locals, nor the item of a `for`.

The point of a loop is the top of each pass: before the test of a `while`,
and before a `for` takes its next item, so after the head of the `for` has
run. The ways to it are the way in from above, the end of the body, and
each `continue` of the loop, labeled or not. The point of a block is its
start, and the way in from above is the only one.

Each way passes every entry, for the places as they are then. An entry not
given is found as for a call: a proof is searched for, and another entry is
found by exactly its type (`fn.contract.find`). At the end of the body and
at a `continue`, only what came into scope at the point or after it is
eligible for an entry that is not a proof, so that a pass does not take what
the next one needs. An outer local is passed explicitly. Nor is eligible
what a scope that ends there holds or needs. A proof may use every fact
known there. A
`continue` may pass the entries explicitly, `continue 'a # (h, p)` or
`continue 'a # {name: h}`, or without the label for the innermost loop. It
is an error if the label has no `needs` or the loop no label. A permission
whose type differs in an index has to be moved to the right one first,
`let q: P(i) = p by h;` (`logic.transport`).

The entries of every way back and every way out, the end of the body or
block included, are evaluated and proved before any scope that is left
there ends, so they may use the locals of these scopes. They may not read a
place that such a scope holds exclusively, nor take what its end needs.

From the point on, in the condition of a `while`, in the body, in the
`else` block and at the condition-false exit (for a `for`, where the
iteration ends), the entries are in scope under their names, or else unnamed,
as a function's are in its body. A name cannot be assigned. A condition
that writes a place or takes an entry has done so in all that follows it. The names are not in scope in the head of a `for` or in the
`gives` of the loop or block.

After the loop or block neither the names nor the facts are known: they
leave through its `gives` (`ops.loop.gives`). An entry whose scope ends
while it is still held, at a way out or at a way back that passes another,
is dropped there, which is an error if its type is `!Discard`.

```
'next: needs(@(i <= n), so_far: @(all_below(i)))
while i < n {
    let more: @(all_below(i + 1)) = extend(i, so_far);
    i = i + 1;
    continue 'next # (_, more);     // or nothing: the end of the body finds `more`
} else {
    done(i) # (so_far);             // i === n
}
```

## Which facts a loop forgets

r[elab.loop.writes]
A *path back* of a loop starts at the top of the loop's body, stays in the
loop, and ends at the end of the body or at a `continue` of this loop.
Paths follow the written control flow, as in `ops.reachable`: no condition
is evaluated, so a write under `if false` is on one.

At the top of a loop's body, a fact from before the loop is known if no
path back writes a place that it reads. A write on a path that leaves the
loop, by `return`, `?`, or a `break` or `continue` of a loop or block
around it, changes nothing at the top, also where the loop is later entered
again. At an exit of the loop, and in its `else` block, a fact from before
the loop is known if neither a path back nor the way from the top to that
exit writes a place that it reads. The code after the loop knows it if
every exit does.

What counts as a written place, where only a part of it is written, is
said by `core.check.loop`. The rule is about places alone: a kept binding
that the loop assigns, on whichever path, is still proved on entry
(`logic.kept.loop`).

```
'rows: while i < 10 {
    let mut j = 0;
    while j < 5 {
        if v[i] == j { i = i + 1; continue 'rows; }   // i < 10 is still known in v[i]
        j = j + 1;
    }
    i = i + 1;
}
```

## Revised rules

`syntax.expr`, revised: the rows of `break` and `continue` and the loops
gain the labels of `syntax.loop.label`, and `labeled` joins `atom`.
In the rows of `while`, `loop` and `for`, `gives?` reads `ends?`.
`syntax.stmt`, revised: `labeled` joins `block-like`.

`syntax.rust`, revised: "a lifetime `'a`" reads "a lifetime `'a`, which is
a label only where `syntax.lex.label` allows one".

`ops.reachable`, revised: in its list of statements that cannot finish,
"a `loop` with no `break`" reads "a `loop` that no `break` is of
(`ops.loop.label`)". So a `loop` left only by `break 'a` or `continue 'a`
of a loop around it does not finish, and has type `!`. The list gains "a
labeled block whose last statement cannot finish and that no `break` is
of", and "a `while` or `for` whose `else` block cannot finish and that no
`break` is of", which the compiler already treats so.

`ops.loop.gives`, revised: "each `break` that leaves this loop" reads
"each `break` of this loop (`ops.loop.label`)", and "a `break` that leaves
only an inner loop" reads "a `break` of another loop or of a block". What
the condition-false exit knows of facts from before the loop, for `while`
and for `for`, is what `elab.loop.writes` says, in place of "the facts
about places the loop does not write (`core.check.loop`); facts from
before the loop about a place the loop writes are not known there". Beside
the kept bindings it knows the entries of the `needs` of its label, for
`while` and for `for`. "A `gives` cannot mention the value a `break v` gives
the loop; the value is named by a `let` after the loop" reads "A `gives` may
mention the value that a `break v` gives the loop if `-> (r: T)` names it
(`ops.loop.gives.value`)".

`logic.kept.loop`, revised: "on every path back to the top" gains "a
`continue` of this loop inside a nested loop included".

`logic.kept`, revised: "There is no loop-invariant construct. A fact that
must hold across iterations is a `let mut` binding" reads "A fact that must
hold across iterations is an entry of the `needs` of the loop's label
(`ops.label.needs`), or a `let mut` binding". The first sentence of the
examples of `ops.loop.gives`, "A loop invariant is a kept proof binding;
there is no other construct", is dropped.

`elab.join`, revised: "At a merge after an `if` or `match`, each place
written in some branch" reads "At a merge after an `if` or `match`, or at
the end of a labeled block (`ops.block.label`), each place written on some
path that arrives there", and "assigned in some branch" and "known in only
one branch" read "assigned on some such path" and "known on only one
path". RFC 0125, proposed, adds "A loop lists in the same way each place
that its body writes"; with both accepted, "that its body writes" reads
"that a path back or a way to one of its exits writes
(`elab.loop.writes`)". `elab.join.value` stays about `if` alone. The table
of chapter 14 gains the row "`'a: { body }` followed by more code | A join
point that the end of `body` and each `break 'a` jump to".

`syntax.lex.contextual`, revised: `needs` has its meaning also after the
`:` of a label, and `gives` after the `:` or the `needs` of the label of a
block, and after the `-> (r: T)` of a loop or block.

`asm.label`, revised, so that labels in asm code and in ordinary code are
alike but for the jumps they allow. "A list of propositions" reads "a list
of entries as a function's `needs` has, each of a type that is erased". An
entry may have a name, `'next: needs(left: @(i < xs.len()))`. A label that
nothing names is no longer an error. It is reported as an unused name is,
with a warning, unless its name begins with `_`, it has a `needs`, or a
jump to it stands in what `cfg` leaves out. The sentence that such a label
has the same `#[cfg]` is dropped. One that no path reaches stays an error.

`asm.label.facts`, revised: the names in scope after a label are also those
of the entries of its `needs`, which are not in scope before it or at the
jumps. An entry that is not a proof is moved on the way into the label, and
only there. It is found by exactly its type (`fn.contract.find`), or given
after the `#` of a jump that names the label. At a conditional jump the next statement still has it. Going on
into a label from the line above is such a way too, and moves it. The move
counts as a change on that path, so after the label it is known only as the
entry.

With this, `label-unused.reject.json` and `label-without-its-jump.reject.json`
of `litmus-packages/asm-code` become accepted cases when the RFC is
accepted.
