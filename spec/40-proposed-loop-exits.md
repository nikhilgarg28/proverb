# 40. Proposed: what a loop's exits prove (RFC 0040)

**Every rule in this chapter is from
[RFC 0040](../design/rfcs/0040-loop-exits.md), which the owner accepted on
2026-12-09. None is implemented yet.** When it is built, `ops.loop.named`
and `ops.loop.gives` move to chapter 6 after `ops.loop`, `ops.for.place`
after `ops.for.iter`, and `logic.facts.loop-exit`, `ops.match.while-let`,
`ops.for.kept`, `ops.for.facts`, `syntax.expr` and
`syntax.lex.contextual` are revised as given at the end of this chapter.
The std side of `ops.for.place` (`Iterator::step`, `Range<T>`, the slice
iterator) is a separate std design.

r[ops.loop.named]
`while h: c { body } else { b }`, with `c` a Boolean expression and no
`let` link, binds `h` as `if h: c` does (`ops.match.named`): in `body` to
a proof of `c` (`@C`), and in the `else` block `b` (`ops.loop.gives`) to
a proof of `!C`, which is what the `else` of a named `if` knows. `h` is
the loop's own name: it is never in scope after the loop, with or without
a `break`. A fact leaves the loop through its `gives`, proved at each exit
(the `else` block's tail at the condition-false exit, using `h` there).
After the loop the name means what it meant before it, and if nothing,
using it is an error that suggests a `gives` on the loop. Nothing about
the condition is known after the loop, named or not, even when no `break`
leaves it: `!C` is known in the `else` block and leaves only through the
`gives` (`logic.facts.loop-exit`, revised). `while h: let p = e` (`ops.match.named.let`, RFC 0039) names
the body's fact only; as after the `else` of `if h: let`, the fact
`!matches!(e, p)` of `ops.match.while-let` is unnamed in `b`. As for
`if h: c`, a condition that states no proposition makes the name an error.

r[ops.loop.gives]
A loop may state what holds when it ends: `while c gives(h: @Q) { .. }`,
`loop gives(h: @Q) { .. }`, `while let p = e gives(h: @Q) { .. }` and
`for x in e gives(h: @Q) { .. }`. The block holds what a function's
`gives` holds (`fn.contract.only`): proofs and permissions, each with an
optional name and, for a permission, a mode. Each entry is a template over
the places it reads, as a kept binding's type is (`logic.kept`), taken at
their versions at the exit, and may name only what is in scope before the
loop: not the body's locals, nor a `for` loop's variable.

A loop with a `gives` is an expression with a contract, as a call is: its
value is what its `break`s give (`()` for `while` and `for`), and its
entries are bound where it is used, as a call's are
(`fn.contract.explicit`): `let r # (e) = loop gives(@Q) { .. };` binds
the value and the proof, `let _ # (e) = while c gives(@Q) { .. };` the
proof alone, and `let r # {h: e} = ..` by name. Entries not bound this
way enter the scope after the loop unnamed: proofs become known facts,
and permissions become available for later calls to find. The names in
the `gives` block itself are the loop's own, as a function's are
(`fn.contract.scope`): they label the entries for `break # {h: p}` and are
in scope in later entries of the block, nowhere else.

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
- each `break` knows the facts at the `break`. A proof entry is a hole
  there, and a permission entry is found by exact type, as at a `return`
  (`fn.contract.return`). `break # (p, ..)` or `break # {h: p}` passes
  the entries explicitly; `break v # (p)` passes a
  value and the proofs, the `#` belonging to the `break` as it does to a
  `return` (`fn.contract.return`), so a call's own entries are written
  in parentheses: `break (f(x) # (q)) # (p)`. `break # (..)` on a loop
  with no `gives` is an error.

A `while` or `for` may have an `else` block after its body:
`while h: c gives(..) { .. } else { b }`. `b` runs at the
condition-false exit (for a `for`, when the iteration ends), and only
there: a `break` skips it. It is that exit's code, as the code before a
`break` is that `break`'s:

- The loop's value is what its `break`s give and what `b` gives, all of
  one type. With no `else` the condition-false exit gives `()`, so a loop
  whose `break`s give a value of another type needs an `else` (a
  mismatch otherwise); `loop` has no such exit and takes no `else`.
- `b`'s tail passes the loop's `gives` entries as a function body's tail
  does (`fn.contract.return`): `v # (p, ..)` or `v # {h: p}`, `() # (p)`
  for a `while` with no value. Entries not given are holes at the end of
  `b`, as at a `break`.
- `b` knows what the condition-false exit knows (below), and `h` with
  `while h: c` is a proof of `!C` there, as in the `else` of `if h: c`;
  with `while h: let p = e` it knows no name and `!matches!(e, p)`
  unnamed. `b` is outside the loop: a `break` or `continue` in it is one
  of an enclosing loop, and `return` returns from the function.

Without an `else`, each entry at the condition-false exit is a hole. An exit that cannot prove an entry is
an error at that exit. A loop with no exit (`loop` with no `break`, or
`while true` with none) does not end: its `gives` holds trivially, and
the code after it is unreachable. A `gives` cannot mention the value a
`break v` gives the loop; the value is named by a `let` after the loop.

```
let mut i = 0;
let _ # (e) = while i < n gives(@(!(i < n) || i === stop)) {
    if i == stop { break; }               // proves the right side
    i = i + 1;
};                                        // the false condition proves the left side
after(i, n, stop)#(e);
```

### Examples

A loop invariant is a kept proof binding (`logic.kept`); there is no
other construct. The classic sum keeps `s === tri(i)`; the condition's name is the
loop's own, so the `else` block, where `h` proves `!(i < n)`, gives the
result:

```
fn sum_to(n: u32) -> (s: Nat) gives(@(s === tri(n))) {
    let mut i: u32 = 0;
    let mut s: Nat = 0;
    let mut inv: @(s === tri(i) && i <= n) = _;
    while h: i < n {
        i = i + 1;                        // h: i < n, so i + 1 fits
        s = s + i;
        inv = _;                          // re-proved at the new i and s
    } else {
        s                                 // h: !(i < n) and inv give i === n, so the gives holds
    }
}
```

A search that stops early needs a `gives`, since its `break` and its
false condition know different things; the kept `miss` says what was
passed over:

```
fn find(v: &[u32], k: u32) -> (i: usize) gives(@(i < v.len() ==> v[i] === k),
                                         @(forall |j: Nat| j < i ==> v[j] !== k)) {
    let mut i = 0;
    let mut miss: @(forall |j: Nat| j < i ==> v[j] !== k) = _;
    let _ # (found) = while h: i < v.len() gives(@(i < v.len() ==> v[i] === k)) {
        if v[i] == k { break; }           // v[i] === k
        i = i + 1;
        miss = _;                         // v[i - 1] !== k was tested
    };                                    // !(i < v.len()) makes it hold
    i # (found, miss)
}
```

A `for` loop over a range binds its counter in the body only
(`ops.for`), and a kept binding cannot mention it (`ops.for.kept`). Its
`gives` therefore states facts about other state, kept or untouched:

```
let mut any = false;
let mut seen: @(any === true ==> exists |j: Nat| j < n && v[j] === 0) = _;
let _ # (e) = for i in 0..n gives(@(any === true ==> exists |j: Nat| j < n && v[j] === 0)) {
    if v[i] == 0 { any = true; seen = _; break; }
};
```

A fact about the counter's progress is written with `while` over a
`let mut` counter, as `ops.for.kept` says. A `for x in it` loop's end is
the `break` of its `None` arm (`ops.for.iter`), and the iterator is
hidden; a fact about the iterator is written with `while let` over a
named one, whose false exit knows `!matches!(it.next() result, Some(_))`
through the iterator's own contract:

```
let mut it = v.iter();
let mut total: Nat = 0;
let mut inv: @(total === sum(consumed(it))) = _;
while let Some(x) = it.next() {
    total = total + *x;
    inv = _;
}
// inv holds at the end; with `it` exhausted, consumed(it) is all of v
```

An inner loop's `break` leaves only the inner loop; `continue` is not an
exit; `loop` returns its value and its proofs together:

```
let r # (pos) = loop gives(@(i > 0)) {
    i = i + 1;
    if i < 3 { continue; }                // not an exit
    while j < n { if j == i { break; } j = j + 1; }   // leaves the inner loop only
    break i # (prove!(i > 0));            // the value and the proof
};
```

A permission entry works as a function's: each exit passes one of that
type, found or explicit, and the code after binds it.

```
let _ # (d) = loop gives(d: Share<C>(a, s)) {
    ..
    if done { break # {d: whole}; }       // the permission this exit has
};
```

r[ops.for.place]
`for x in &mut it { body } else { b }`, where `it` is a place whose type
implements `Iterator`, loops over `it` itself:

```
loop {
    match it.next() { Some(x) => { body }, None => break { b } }
}
```

`it` stays in scope; the loop holds it exclusively while it runs, and
kept bindings and the loop's `gives` may mention it, so a fact about the
loop's position is stated over `it`'s model. `ops.for.lend` applies to
`for x in &mut p` only when the type of `p` does not implement
`Iterator`. What each step knows is what `next`'s contract gives:
`Iterator::step(it₀, Some(x), it)` in the body and
`Iterator::step(it₀, None, it)` at the exit when the iteration ends
(`gen.std.iter`), `it₀` being `it` at the call.

`for x # (st) in ..` names that proof, as `let r # (st) = it.next();`
names a call's (`fn.contract.explicit`); `# {e: st}` binds by name. Like
`h` in `while h: c`, `st` proves the `Some` step in the body and the
`None` step in the `else` block `b`, and is never in scope after the
loop: what the end step proves leaves through the loop's `gives`. A `let` link takes the same
form, binding its call's `gives` (`while let Some(x) # (st) = it.next()`),
and the built-in range loop names its fact the same way
(`for i # (st) in a..b`, `st: @(a <= i && i < b)`). Without `#` these
facts are known unnamed.

```
let mut r = 0..v.len();
let mut s: Nat = 0;
let mut inv: @(s === sum(v, r.start) && r.start <= r.end && r.end === v.len()) = _;
let total = for i # (st) in &mut r {   // st: Range::step(r₀, Some(i), r)
    s = s + v[i];
    let u = unfold!(sum(v, i + 1));
    inv = _;
} else {
    s                         // st: Range::step(r₀, None, r), so r.start === v.len()
};
```

## Revised rules

`logic.facts.loop-exit`, revised, reads in full: "The negation of a
`while` condition is known on the exit taken when the condition is false:
in the loop's `else` block (`ops.loop.gives`), unnamed or as `h` of
`while h: c`. It is not known on an exit by `break`, nor after the loop,
whether or not a `break` leaves it. After a loop, what is known is what
its kept bindings carry and what its `gives` states (`ops.loop.gives`)."

`syntax.expr`, revised: the grammar's loop rows read

```
while       = `while` (name `:`)? head gives? block (`else` block)?
loop        = `loop` gives? block
for         = `for` pattern `in` head gives? block (`else` block)?
gives       = `gives` `(` list( (name `:`)? type ) `)`
```

and `break` takes `break expr? (`#` proofs)?`, with `proofs` as after a
call (`fn.contract.explicit`).

`syntax.lex.contextual`, revised: `gives` is also a keyword before `(` in
operator position after a loop's complete head (`while a < n gives(..)`;
in `while a < gives(x)` it is a call).

`ops.match.while-let`, revised: its sentences from "When `e` is a place"
read "When `e` is a place, the exit taken when it does not match knows
that the place does not match `p`: in the loop's `else` block, and after
the loop only through its `gives` (`ops.loop.gives`). This rule gives no
other fact after the loop; the facts kept by `ops.loop` are unchanged."

`ops.for.kept`, revised: its last sentence reads "A loop that keeps a
fact about its position is written over a named iterator
(`ops.for.place`) or as a `while` over an ordinary `let mut` counter."

`ops.for.facts`, revised: its last sentence reads "A loop that must keep
a fact about its position iterates a named iterator in place
(`ops.for.place`)."
