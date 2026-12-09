# 40. Proposed: what a loop's exits prove (RFC 0040)

**Every rule in this chapter is from
[RFC 0040](../design/rfcs/0040-loop-exits.md), which is a draft. None is
accepted or implemented.** When it is built, `ops.loop.named` and
`ops.loop.gives` move to chapter 6 after `ops.loop`, and
`logic.facts.loop-exit` and `syntax.expr` are revised as given at the end
of this chapter.

r[ops.loop.named]
`while h: c { body }`, with `c` a Boolean expression, binds `h` in
`body` to a proof of `c` (`@C`, as for `if h: c`, `ops.match.named`).
After the loop, `h` is a proof of `!C` when no `break` leaves the loop;
when one does, `h` is not in scope after the loop, and using it there is
an error that suggests a `gives` on the loop (`ops.loop.gives`).
`while h: let p = e` names the body's fact as `ops.match.named.let`
says; after a loop with no `break` that leaves it, with `e` a place, `h`
proves `!matches!(e, p)`.

r[ops.loop.gives]
A loop may state what holds when it ends: `while c gives(h: @Q) { .. }`,
`loop gives(h: @Q) { .. }`, `while let p = e gives(h: @Q) { .. }` and
`for x in e gives(h: @Q) { .. }`. The block holds proofs only, each with
an optional name, as a function's `gives` does (`fn.contract`); the
names are in scope after the loop, and nowhere in it. Every exit of the
loop must prove each entry, and each is a hole there (`logic.hole`)
unless given explicitly:

- the exit taken when the condition is false knows what that exit knows
  (`logic.facts.loop-exit`: `!C`, the kept bindings of `logic.kept`, and
  the facts of the code before the test);
- each `break` that leaves the loop knows the facts at the `break`, and
  `break # (p, ..)` or `break # {h: p}` passes the entries explicitly, as
  `return e # (p)` does (`fn.contract.return`); `break e # (p)` passes a
  value and the proofs.

An exit that cannot prove an entry is an error at that exit. After the
loop, the entries are known facts, named or not. A `loop` with no `break`
does not end, so its `gives` holds trivially and the code after it is
unreachable.

```
let mut i = 0;
while i < n gives(e: @(!(i < n) || i === stop)) {
    if i == stop { break; }               // proves the right side
    i = i.wrapping_add(1);
}                                         // the false condition proves the left side
after(i, n, stop)#(e);
```

## Revised rules

`logic.facts.loop-exit`, revised: its last sentence reads "After a loop
that has one, what is known is what the loop's kept bindings carry and
what its `gives` states (`ops.loop.gives`)."

`syntax.expr`, revised: the grammar's loop rows read

```
while       = `while` (name `:`)? head gives? block
loop        = `loop` gives? block
for         = `for` pattern `in` head gives? block
gives       = `gives` `(` list( (name `:`)? type ) `)`
```

and `break` takes `break expr? (`#` proofs)?`, with `proofs` as after a
call (`fn.contract.explicit`). `gives` is a name except before `(` after a
signature or after a loop's head (`syntax.lex.contextual`).
