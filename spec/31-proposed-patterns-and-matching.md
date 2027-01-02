# 31. Proposed: patterns and matching (RFC 0029)

**Every rule in this chapter is from
[RFC 0029](../design/rfcs/0029-patterns-and-matching.md), which the owner
accepted on 2026-12-09. None is implemented yet.** When it is built, these rules
move to chapter 6 after `ops.for.facts`, `values.match.*` stays where it
is, and `logic.match.refine` is revised as given at the end of this
chapter.

## Patterns

r[ops.pat.forms]
A pattern is one of: `_`; a literal (an integer, which may be negative
only for a signed type, a character, a string, `true` or `false`); a
constant ([ops.pat.const](#patterns)); a binding `x` or `mut x`; a
binding of a tested value `x @ p` ([ops.pat.bind](#patterns)); `&p` or
`&mut p`; a tuple `(p, ..)`; a struct `S { f: p, g, .. }`; a variant or
tuple struct `V(p, ..)` or a unit variant `V`; a slice `[p, .., q]`; a
range ([ops.pat.range](#patterns)); alternatives `p | q`
([ops.pat.or](#patterns)); and a proof pattern `V(..) @ h`
(`logic.prop.match`). `..` in a tuple, a tuple struct or a slice stands
for any number of parts, and appears at most once in each; in a struct it
stands for the fields not named and comes last.

```
match msg {
    Msg::Move(Point { x: 0, y }) => on_axis(y),
    Msg::Write(s) => print(s),
    Msg::Quit => (),
    _ => (),
}                                                       // accept
let (a, .., b, ..) = t;                                 // reject: ops.pat.forms (two `..`)
```

r[ops.pat.bind]
`x @ p`, or `mut x @ p`, matches what `p` matches and binds the new name
`x` to the whole value matched, besides the bindings of `p`. The binding
knows what `p` tells the arm. `x` is bound in the pattern's mode
(`ops.pat.modes`): matched by value, `x` takes the value, so `p` may bind
by value only parts that are `Copy`; matched by `&` or `&mut`, `x` and
`p`'s bindings are borrows, and through `&mut` they may not both be used
while both are live. In a slice, `rest @ ..` binds the parts under `..`:
a subslice of the scrutinee's mode, or an array of the remaining length
when an array is matched by value. `x @ p | q` is `(x @ p) | q`; a binding
of alternatives is written `x @ (p | q)`.

What stands before `@` decides the form. A new name makes this binding. A
constructor of a proposition, including a unit arm that a single name
resolves to (as for [ops.pat.const](#patterns)), makes the proof pattern
of `logic.prop.match`, after which comes a name, `_`, or names in
parentheses (`logic.prop.match.parts`): `Arm @ (a, b)` is never the binding
`x @ (p | q)`. `x @ y` where both
are new names is an error: it binds one value twice.

```
match age { n @ 13..=19 => teen(n), _ => other() }        // accept: n is age, and 13 <= n && n <= 19 is known
match v { [first, rest @ .., last] => use3(first, rest, last), _ => () }   // accept: rest.len() == v.len() - 2
match n { x @ y => x }                                    // reject: ops.pat.bind (binds one value twice)
```

r[ops.pat.const]
A single name that resolves to a `const` item, an associated constant or
a unit variant is a constant pattern; any other single name binds. A
constant pattern's type is an integer type, `char`, `bool` or `&str`. A
const generic parameter is not a constant pattern.

```
const LIMIT: u32 = 10;
match n { LIMIT => 1, _ => 0 }                          // accept: the first arm knows n == 10
fn f<const N: u32>(n: u32) -> u32 { match n { N => 1, _ => 0 } }   // reject: ops.pat.const
```

r[ops.pat.modes]
A pattern binds in the mode of the scrutinee (`values.match.modes`). A
scrutinee whose type is `&T` or `&mut T`, other than one matched by a `&p`
or `&mut p` pattern, is matched in that mode, as if it were written
`&*e` or `&mut *e`: a slice pattern on a `&[T]` binds each part as a
borrowed place of type `T`. A borrowed binding is read and written with
ordinary place syntax, like the place it names; `*` is only for an actual
dereference. Moving out of a shared borrow is rejected.

```
fn first(v: &[u32]) -> u32 { match v { [x, ..] => x, [] => 0 } }    // accept
```

r[ops.pat.linear]
In a by-value pattern, `_` and `..` may not leave a linear part to be
dropped or lost. This forbids ignoring such a part of a temporary, a
`for` item, or a payload of an enum consumed by the match
(`values.match.move`). If one arm moves out of a variant of a nonplain
enum, this applies to every arm, including a catch-all `_` arm.

A linear part that stays in its original place may be ignored. This
includes fields left in place by [ops.pat.let-place](#patterns) and
[values.match.move](03-values-and-places.md), and a pattern that moves
nothing and leaves the scrutinee in place. This applies to `if let`,
`let ... else` and `matches!` too. The place or its remaining
linear parts must still be consumed as required by `types.class.discard`.
The same rule applies to a type parameter marked `?Discard`
(`types.param.discard`). Matching by `&` or `&mut` may ignore linear parts.

When a pattern fails, an owned enum local or field may end implicitly
if the enum itself is not marked `!Discard` and no remaining variant holds a
value that must be used. Drop the active variant as usual.
This applies to a fallback arm, `if let`, `let … else` and `while let`.
Exclude an outer variant only when the failed test rules it out. A
refutable subpattern, a guard or a later link that could have failed
leaves it possible. At a merge include the possibilities from each path.
An assignment on a failing path ends the old value under this same rule.
The replacement has its own obligations.

```
let (a, _) = p; eat(a); eat(p.1);     // both linear parts are consumed
let (_, n) = make();                  // reject if the first part is linear
```

r[ops.pat.let-place]
In a by-value `let` whose initializer is an owned place, `_` and `..`
bind nothing and move nothing. The parts they cover stay in that place.
If the pattern moves other fields, the place is left open as in
[values.open.move](03-values-and-places.md#open-and-whole). It may be used
as a whole only when the usual rules permit it. A temporary initializer
has no original place to retain, and its ignored parts are dropped.

r[ops.pat.refutable]
A pattern is irrefutable when every value of its type matches it. `let`
without `else`, a function's parameters, `for` and the closure parameters
take irrefutable patterns; `match`, `if let`, `while let` and
`let .. else` take any. A refutable pattern where an irrefutable one is
required is an error that names a value it does not match. An
irrefutable pattern in `if let`, `while let` or `let .. else` is an
error, since its `else` or loop exit is unreachable.

```
let (a, b) = pair;                                      // accept
let Some(x) = maybe;                                    // reject: ops.pat.refutable (None is not matched)
```

r[ops.pat.or]
`p | q` matches what `p` or `q` matches. Every alternative binds the same
names, each with the same type; the bindings come from the leftmost
alternative that matches. An arm with alternatives knows the disjunction
of what each alternative tells it. An alternative that matches nothing
the ones before it in the arm do not is unreachable
([ops.match.unreachable](#matching)).

```
match n { 0 | 1 => small(n), _ => big(n) }              // accept: the arm knows n == 0 || n == 1
match p { (0, y) | (x, 0) => 1, _ => 2 }                // reject: ops.pat.or (y is not bound by (x, 0))
```

r[ops.pat.range]
`a..=b` matches the integers or characters from `a` to `b`, both
included; `a..b` excludes `b`; `a..` has no upper end; `..=b` and `..b`
no lower end. An end is a literal or a constant pattern of the
scrutinee's type. A range that matches no value of that type, as
`5..=3`, `3..3`, `..0u32` or `'\u{D800}'..='\u{DFFF}'`, is an error. An
arm with a range knows the comparisons its ends state.

```
match age { 0..=12 => child(), 13..20 => teen(age), _ => adult() }   // accept: teen knows 13 <= age && age < 20
match age { 20..=13 => 0, _ => 1 }                                    // reject: ops.pat.range (20..=13 matches nothing)
```

r[ops.pat.slice]
`[p1, .., pn]` matches an array or a slice part by part. Without `..` it
matches exactly `n` parts; with `..` it matches at least the parts written,
the ones before `..` from the start and the ones after it from the end.
The arm knows the length the pattern requires (`v.len() == n` or
`v.len() >= n`) and that each part is the element at its index, and
nothing about the parts under `..`. `..` binds nothing, unless it is
written `rest @ ..` ([ops.pat.bind](#patterns)); then `rest` has the
length that remains.

```
match v { [] => 0, [x] => x, [first, .., last] => first + last }    // accept
match v { [first, ..] => v[1], [] => 0 }                             // reject: ops.pat.slice (only v.len() >= 1 is known)
```

## Matching

r[ops.match.order]
A `match` evaluates its scrutinee once, then tries its arms in the order
written and takes the first whose pattern matches and whose guard, if it
has one, is true. A guard is evaluated only after its pattern has
matched. It sees the pattern's bindings as shared borrows and may not
change or move the scrutinee, a binding, or a place the scrutinee
borrows from.

```
match n { 0..=9 => 0, 5..=20 => 1, _ => 2 }             // accept: 7 takes the first arm
match n { 0 => 0, _ if reset(&mut n) => 1, _ => 10 / n } // reject: ops.match.order (the guard changes n)
```

r[ops.match.exhaustive]
The arms of a `match` cover every value of the scrutinee's type, as their
patterns alone say: an arm with a guard covers nothing, and facts are not
used. A `match` that leaves a value uncovered is an error that names one
such value. Ranges and literals cover an integer type only if they cover
all of it, and cover `usize` and `isize` only with `_`, a binding or a
range open at the end that needs it, since their size depends on the
target. `char` is covered by ranges that cover every character, the
surrogates excepted. A `match` with no arms covers a type with no values,
such as a proof of `False`.

```
match b { 0..=127 => low(), 128..=255 => high() }       // accept: b is u8
match b { 0..=127 => low(), 129..=255 => high() }       // reject: ops.match.exhaustive (128 is not matched)
```

r[ops.match.unreachable]
An arm or an alternative that no value reaches, because what it matches
is covered by the arms and alternatives before it, is an error. As for
exhaustiveness, an arm with a guard covers nothing.

```
match n { _ => 0, 3 => 1 }                              // reject: ops.match.unreachable
```

r[ops.match.facts]
An arm knows, about the scrutinee's value when it was evaluated: that it
matches the arm's pattern, with the facts that pattern gives
(`logic.match.refine`, [ops.pat.or](#patterns),
[ops.pat.range](#patterns), [ops.pat.slice](#patterns)); what an `if` on
its guard knows in its first branch; and, of each arm before it, either
that the arm's pattern does not match or, when the pattern matches, what
the `else` of an `if` on that arm's guard knows, with that arm's bindings
standing for the parts of the scrutinee they name. A scrutinee that is not
a place is a value with no name; facts about it are not facts about a
second evaluation of its expression.

```
fn f(n: u32) -> u32 {
    match n {
        0 => 1,
        _ => 10 / n,                                    // accept: this arm knows n != 0
    }
}
fn g(n: u32, d: u32) -> u32 {
    match n { 0 if d != 0 => n / d, _ => n / d }        // reject: ops.match.facts (the second arm may have n == 0 or d == 0)
}
```

r[ops.match.named]
A branch may be named, so that a proof of its test is a local of that
name. `if h: c { a } else { b }`, with `c` a Boolean expression and no
`let` link, binds `h` to a proof of `c` (`@c`) in `a`, and to a proof of
`!c` in `b` and in every later branch of its `else if` chain. In
`else if g: d`, `g` is `@d` in its branch and `@(!d)` in the branches
after it. A plain `else` takes no name. In a `match` whose scrutinee is a
place `s`, the arm `h: p => e` binds `h` in `e`, and in its guard, to a
proof of `s == p`, with `p`'s bindings standing for the parts of `s` they
name; the guard is not part of it, and the arm gives no name to later
arms. A name is an ordinary local: it may be reused, by a later branch
too, and the later binding hides the earlier from there on; a name is
never in scope in a branch before its own. A name on an arm whose pattern
cannot fail (`_`, a binding), on an arm with alternatives or a range, or
on an arm of a `match` whose scrutinee is not a place, is an error.
Unnamed branches know what they know today, as facts with no name.

```
fn f(n: u32) -> u32 {
    if h: n > 0 { pos(n)#(h) } else { zero(n)#(h) }    // accept: h is @(n > 0), then @(!(n > 0))
}
match m { Some(x) => x, h: _ => 0 }                     // reject: ops.match.named (this arm's pattern cannot fail)
```

## Conditional and looping matches

r[ops.match.if-let]
`if let p = e { a } else { b }` is `match e { p => a, _ => b }`: `a`
knows what the arm `p` would; `b` knows that `e`'s value does not match
`p`. `else if` and `else if let` chain as for `if`. Without `else` the
form has type `()`.

The condition of `if` or `while` may be a chain of links joined by `&&`,
each link a Boolean expression or `let p = e`. The links are evaluated
left to right, and the first that fails ends the chain. A `let` link's
bindings are in scope in the links after it and in the first branch or
loop body, which knows every link's fact. The `else` branch, or the code
after a `while` left when its chain fails, knows that some link failed:
the first link's fact is false, or it holds and the second's is false, and
so on, with a `let` link's bindings standing for the parts of its
scrutinee they name, as in [ops.match.facts](#matching). The expression
after `=` in a `let` link holds no `&&` or `||` outside brackets, and a
`let` link is not an operand of `||`, of `!` or of brackets.

```
if let Some(x) = find(v) { use(x) } else { none() }     // accept
if let Some(x) = find(v) { use(x) } else { use(x) }     // reject: ops.match.if-let (x is bound only in the first branch)
if let Some(x) = find(v) && x > 0 { 10 / x } else { 0 } // accept: the first branch knows x != 0
if let Some(x) = find(v) || done { 1 } else { 0 }        // reject: ops.match.if-let (a `let` link is not an operand of `||`)
```

r[ops.match.let-else]
`let p = e else { b };` evaluates `e` once. If it matches `p`, the bindings
of `p` are in scope for the rest of the block, with the facts of
[ops.match.facts](#matching). Otherwise `b` runs; `b` diverges (its type
is `!`), and knows that `e`'s value does not match `p`. An `e` that ends
with `}` is written in parentheses, so that its `else` cannot be read as
the `else` of an `if`.

```
let Some(x) = find(v) else { return 0; };               // accept
let Some(x) = find(v) else { log() };                   // reject: ops.match.let-else (the else block does not diverge)
```

r[ops.match.while-let]
`while let p = e { body }` evaluates `e` before each iteration and runs
`body` with `p`'s bindings while it matches; each iteration knows what the
arm `p => body` of a `match` would. When `e` is a place and no `break`
leaves this loop, the code after the loop also knows that the place does
not match `p`. This rule gives no other fact after the loop; the facts
kept by `ops.loop` are unchanged.

```
while let Some(x) = it.next() { total += x; }           // accept
```

## Revision of `logic.match.refine`

If the RFC is accepted, `logic.match.refine` reads:

> In a `match`, `if let`, `while let` or `let .. else` on a logical
> variable that is not a proof, an arm whose pattern is a variant or
> struct pattern, without alternatives, ranges or a guard, is checked with
> the variable replaced by that pattern, both in what is to be proved and
> in the types of the facts in scope. Every other arm, and every arm on a
> scrutinee that is not a variable, is given the facts of
> `ops.match.facts` instead.
