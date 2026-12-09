# 31. Proposed: patterns and matching (RFC 0029)

**Every rule in this chapter is proposed by
[RFC 0029](../design/rfcs/0029-patterns-and-matching.md). None is
accepted and none is implemented.** If the RFC is accepted, these rules
move to chapter 6 after `ops.for.facts`, and `values.match.*` and
`logic.match.refine` stay where they are.

## Patterns

r[pat.forms]
A pattern is one of: `_`; a literal (an integer, which may be negative, a
character, a string, `true` or `false`); a binding `x` or `mut x`; `&p` or
`&mut p`; a tuple `(p, ..)`; a struct `S { f: p, g, .. }`; a variant or
tuple struct `V(p, ..)` or a unit variant `V`; a slice `[p, .., q]`; a
range ([pat.range](#patterns)); or alternatives `p | q`
([pat.or](#patterns)). `..` in a tuple, a tuple struct or a slice stands
for any number of parts, and appears at most once in each; in a struct it
stands for the fields not named and comes last. A path that names a
constant is a literal pattern of its value.

```
match msg {
    Msg::Move { x: 0, y } => on_axis(y),
    Msg::Write(s) => print(s),
    Msg::Quit => (),
    _ => (),
}                                                       // accept
```

r[pat.refutable]
A pattern is irrefutable when every value of its type matches it. `let`
without `else`, a function's parameters, `for` and the closure parameters
take irrefutable patterns; `match`, `if let`, `while let` and
`let .. else` take any. A refutable pattern where an irrefutable one is
required is an error that names a value it does not match.

```
let (a, b) = pair;                                      // accept
let Some(x) = maybe;                                    // reject: pat.refutable (None is not matched)
```

r[pat.or]
`p | q` matches what `p` or `q` matches, tried left to right. Every
alternative binds the same names, each with the same type and the same
mode. An arm with alternatives knows the disjunction of what each
alternative tells it.

```
match n { 0 | 1 => small(n), _ => big(n) }              // accept: the arm knows n == 0 || n == 1
match p { (0, y) | (y, 0) => y, _ => 1 }                // accept
match p { (0, y) | (x, 0) => 1, _ => 2 }                // reject: pat.or (y is not bound by (x, 0))
```

r[pat.range]
`a..=b` matches the integers or characters from `a` to `b`, both
included; `a..b` excludes `b`; `a..` has no upper end; `..=b` and `..b`
no lower end. An end is a literal or a named constant of the scrutinee's
type. A range that matches nothing, as `5..=3` or `3..3`, is an error. An
arm with a range knows the comparisons its ends state.

```
match age { 0..=12 => child(), 13..20 => teen(age), _ => adult() }   // accept: teen knows 13 <= age && age < 20
match age { 20..=13 => 0, _ => 1 }                                    // reject: pat.range (20..=13 matches nothing)
```

r[pat.slice]
`[p1, .., pn]` matches an array or a slice part by part. Without `..` it
matches exactly `n` parts; with `..` it matches at least the parts written,
the ones before `..` from the start and the ones after it from the end.
The arm knows the length the pattern requires (`v.len() == n` or
`v.len() >= n`) and that each part is the element at its index. `..`
binds nothing.

```
match v { [] => 0, [x] => x, [first, .., last] => first + last }     // accept
match v { [first, .., last] => first + last }                        // reject: match.exhaustive ([] and [_] are not matched)
```

## Matching

r[match.order]
A `match` tries its arms in the order written and takes the first whose
pattern matches and whose guard, if it has one, is true. A guard is
evaluated only after its pattern has matched, with the pattern's bindings
in scope as shared borrows.

r[match.exhaustive]
The arms of a `match` cover every value of the scrutinee's type, guards
counted as possibly false. A `match` that leaves a value uncovered is an
error that names one such value. An integer is covered by ranges and
literals only if they cover every value of its type.

```
match b { 0..=127 => low(), 128..=255 => high() }       // accept: b is u8
match b { 0..=127 => low(), 129..=255 => high() }       // reject: match.exhaustive (128 is not matched)
```

r[match.unreachable]
An arm that no value reaches, because the arms before it cover what its
pattern matches, is an error. An arm with a guard reaches nothing past
itself.

```
match n { _ => 0, 3 => 1 }                              // reject: match.unreachable
```

r[match.facts]
An arm knows that the scrutinee matches its pattern, with the facts that
pattern gives (`logic.match.refine`, [pat.or](#patterns),
[pat.range](#patterns), [pat.slice](#patterns)), that its guard is true,
and, of each arm before it, that its pattern did not match or its guard
was false.

```
fn f(n: u32) -> u32 {
    match n {
        0 => 1,
        _ => 10 / n,                                    // accept: this arm knows n != 0
    }
}
```

## Conditional and looping matches

r[match.if-let]
`if let p = e { a } else { b }` evaluates `e` once and runs `a` with `p`'s
bindings if it matches, else `b`. `a` knows what the arm `p => a` of a
`match` would; `b` knows that `e` does not match `p`. `else if` and
`else if let` chain as for `if`. Without `else` the form has type `()`.

```
if let Some(x) = find(v) { use(x) } else { none() }     // accept
if let Some(x) = find(v) { use(x) } else { use(x) }     // reject: x is not bound in the else branch
```

r[match.let-else]
`let p = e else { b };` evaluates `e` once. If it matches `p`, the bindings
of `p` are in scope for the rest of the block, with the facts of
[match.facts](#matching). Otherwise `b` runs; `b` diverges (its type is
`!`), and knows that `e` does not match `p`.

```
let Some(x) = find(v) else { return 0; };               // accept
let Some(x) = find(v) else { log() };                   // reject: match.let-else (the else block does not diverge)
```

r[match.while-let]
`while let p = e { body }` evaluates `e` before each iteration and runs
`body` with `p`'s bindings while it matches; each iteration knows what the
arm `p => body` of a `match` would. When `e` is a place, the code after the
loop knows that the place does not match `p`, unless the loop can be left
by `break`. Nothing else about `e` is known after the loop.

```
while let Some(x) = it.next() { total += x; }           // accept
```
