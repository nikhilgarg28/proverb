# 97. Proposed: loop labels (RFC 0097)

**Every rule in this chapter is proposed by
[RFC 0097](../design/rfcs/0097-loop-labels.md), a draft. None is accepted
or implemented.** If it is accepted, `syntax.lex.label` and
`syntax.loop.label` move to chapter 30, the `ops.loop.label` rules to
chapter 6 and `elab.loop.writes` to chapter 14.

## Syntax

r[syntax.lex.label]
A loop label is `'` and a name directly after it, with no `'` directly
after the name: `'rows` is a label, `'r'` is a character. The name is not
a keyword and not `_` alone. A label stands only before the `:` that names
a loop and directly after `break` or `continue`. Anywhere else, `&'a T`
included, it is an error; a lifetime is a parameter with a plain name.

r[syntax.loop.label]
A label and `:` may stand before `loop`, `while` and `for`, and a label
may follow `break` and `continue`:

```
loop-expr   = (label `:`)? (while | loop | for)
break       = `break` label? (expr | entries)?
continue    = `continue` label?
```

A labeled loop is an expression wherever the loop alone is one, and needs
no `;` as a statement where the loop alone needs none. A label before any
other expression, a block included, is an error. A labeled loop as the
value of a `break` is parenthesized: `break ('a: loop { .. })`.

## Which loop a label names

r[ops.loop.label]
`'a: loop { .. }` names that loop `'a` in its body, nested loops included.
The label is not in scope in the loop's head, its `gives` or its `else`
block, which are outside the loop (`ops.loop.gives`), nor in the body of a
closure or a declaration written inside the loop, which is a function of
its own. Labels are apart from every other name: a label and a local may
be spelled alike.

`break 'a` and `continue 'a` are those of the loop `'a`, across any loops
between. Without a label each is of the innermost loop, labeled or not.
A label that names no loop around it is an error.

r[ops.loop.label.distinct]
A loop may not take the label of a loop it is inside. Two loops of which
neither is inside the other may share one.

r[ops.loop.label.unused]
A label that no `break` or `continue` uses is reported as an unused name
is, with a warning; a label whose name begins with `_` is not reported.

## What a labeled jump does

r[ops.loop.label.break]
`break 'a` is an exit of the loop `'a` and of no loop between. Its value
is a value of the loop `'a` and has that loop's type; it proves the
entries of the `gives` of `'a`, as holes or after `#`, from the facts at
the `break`. It proves nothing for the `gives` of a loop between, runs
none of their `else` blocks nor that of `'a`, and gives them no value.
Every scope it leaves ends first, innermost first, as at a `return`:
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
proved there, and it is an exit of no loop. Scopes it leaves end as at
`break 'a`.

## Which facts a loop forgets

r[elab.loop.writes]
A loop's body is checked knowing, at its top, every fact from before the
loop about a place that no path back to the top writes. A write on a path
that leaves the loop, by `return`, `?`, or a `break` or `continue` of this
loop or one around it, forgets nothing at the top. The code after the loop
likewise forgets only what some path that arrives there writes, in any
iteration.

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

`ops.reachable`, revised: in its list of statements that cannot finish,
"a `loop` with no `break`" reads "a `loop` that no `break` is of
(`ops.loop.label`)". So a `loop` left only by `break 'a` or `continue 'a`
of a loop around it does not finish, and has type `!`.

`ops.loop.gives`, revised: "each `break` that leaves this loop" reads
"each `break` of this loop (`ops.loop.label`)", and "a `break` that leaves
only an inner loop" reads "a `break` of another loop".

`logic.kept.loop`, revised: "on every path back to the top" gains "a
`continue` of this loop inside a nested loop included".
