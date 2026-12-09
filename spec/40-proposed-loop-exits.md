# 40. Proposed: what a loop's exits prove (RFC 0040)

**Every rule in this chapter is from
[RFC 0040](../design/rfcs/0040-loop-exits.md), which is proposed. None is
accepted or implemented.** When it is built, `ops.loop.named` and
`ops.loop.gives` move to chapter 6 after `ops.loop`, and
`logic.facts.loop-exit`, `ops.match.while-let`, `syntax.expr` and
`syntax.lex.contextual` are revised as given at the end
of this chapter.

r[ops.loop.named]
`while h: c { body }`, with `c` a Boolean expression and no `let` link,
binds `h` as `if h: c` does (`ops.match.named`): in `body` to a proof of
`c` (`@C`), and after the loop to a proof of `!C`, which is what the
`else` of a named `if` knows. When a `break` leaves the loop, the
condition's negation is not known after it, so `h` is not bound there;
the name then means what it meant before the loop, and if nothing, using
it is an error that suggests a `gives` on the loop (`ops.loop.gives`).
`while h: let p = e` (`ops.match.named.let`, RFC 0039) names the body's
fact only: after the loop, as after the `else` of `if h: let`, the fact
`!matches!(e, p)` of `ops.match.while-let` is unnamed. As for `if h: c`,
a condition that states no proposition makes the name an error.

r[ops.loop.gives]
A loop may state what holds when it ends: `while c gives(h: @Q) { .. }`,
`loop gives(h: @Q) { .. }`, `while let p = e gives(h: @Q) { .. }` and
`for x in e gives(h: @Q) { .. }`. The block holds proofs only, each with
an optional name. Each entry is a template over the places it reads, as a
kept binding's type is (`logic.kept`), taken at their versions at the
exit, and may name only what is in scope before the loop: not the body's
locals, nor a `for` loop's variable. A loop's `gives` is the loop's own
contract with the code after it: the code after the loop binds the
entries, as `let y # h = f(x);` binds a call's (`fn.contract.explicit`).
A named entry is in scope after the loop, and hides an outer name and the
condition's name there; an unnamed one is a known fact there. No entry is
in scope in the loop.

The loop's exits are the exit taken when its condition is false (for a
`for` loop, when the iteration ends; a `loop` has none) and each `break`
that leaves this loop. `continue`, `return`, `?`, an abort, and a `break`
that leaves only an inner loop are not exits of it. At each exit, each
entry is a hole (`logic.hole`) unless given explicitly:

- the condition-false exit knows `!C` (unnamed, or `h` with
  `while h: c`), the kept bindings, and the facts about places the loop
  does not write (`core.check.loop`); facts from before the loop about a
  place the loop writes are not known there. For a `for` loop it knows the
  kept bindings and the facts about places the loop does not write.
- each `break` knows the facts at the `break`. `break # (p, ..)` or
  `break # {h: p}` passes the entries explicitly; `break v # (p)` passes a
  value and the proofs, the `#` belonging to the `break` as it does to a
  `return` (`fn.contract.return`), so a call's own entries are written
  in parentheses: `break (f(x) # (q)) # (p)`. `break # (..)` on a loop
  with no `gives` is an error.

To prove an entry explicitly at the condition-false exit, write the loop
so that exit is a `break`: `loop { if h: !c { break # (p); } .. }`, which
means the same as `while c { .. }`. An exit that cannot prove an entry is
an error at that exit. A loop with no exit (`loop` with no `break`, or
`while true` with none) does not end: its `gives` holds trivially, and
the code after it is unreachable. A `gives` cannot mention the value a
`break v` gives the loop; the value is named by a `let` after the loop.

```
let mut i = 0;
while i < n gives(e: @(!(i < n) || i === stop)) {
    if i == stop { break; }               // proves the right side
    i = i + 1;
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
call (`fn.contract.explicit`).

`syntax.lex.contextual`, revised: `gives` is also a keyword before `(` in
operator position after a loop's complete head (`while a < n gives(..)`;
in `while a < gives(x)` it is a call).

`ops.match.while-let`, revised: its sentence "This rule gives no other
fact after the loop" reads "This rule gives no other fact after the loop;
a loop's `gives` does (`ops.loop.gives`)".
