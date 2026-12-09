# RFC 0040: What a loop's exits prove

- **Status:** proposed
- **Issue:** issues/loop-exits.md
- **Supersedes:** none

## Summary

Two additions let a program state and use what holds after a loop, in
the forms the language already has for branches and functions:

- `while h: c { .. }` names the condition, as `if h: c` does: `h` proves
  `c` in the body, and `!c` after a loop that no `break` leaves.
- A loop may carry a `gives(..)` block, as a function does, with proofs
  and permissions. Every exit (the false condition, and each `break`)
  must provide each entry, as a hole or by type, or explicitly with
  `break # (p)`. The loop is then an expression with a contract, bound as
  a call is: `let r # (e) = loop gives(@Q) { .. };`.

Today `logic.facts.loop-exit` gives the negated condition only after a
loop with no `break`; with one, a fact must be threaded through a kept
`let mut` binding (`logic.kept`) assigned before every `break`. The owner
asked on 2026-12-09 for a way to know after a loop, breaks included, that
its condition ended, keeping the language self-consistent and every proof
explicitly capturable. Core needs nothing new: a loop's exit is a join
point with parameters (`core.check.loop`), and each proof is one.

Accepting this RFC authorizes the proposed chapter 40 and its 20 package
examples. Nothing has run; every example is `unparsed`, since the parser
reads neither `while h:` nor a loop's `gives` yet.

## Motivation

```
fn find(v: &[u32], k: u32) -> (i: usize) gives(@(i < v.len() ==> v[i] === k)) {
    let mut i = 0;
    while i < v.len() {
        if v[i] == k { break; }
        i = i + 1;
    }
    i            // what is known here? Nothing about either exit.
}
```

With this RFC:

```
    let _ # (e) = while h: i < v.len() gives(@(i < v.len() ==> v[i] === k)) {
        if v[i] == k { break; }       // proves it: v[i] === k is known here
        i = i + 1;                    // h: i < v.len() makes v[i] in bounds
    };                                // the false condition proves it: i < v.len() is false
    i # (e)
```

## Design

- **Named condition** (`ops.loop.named`). `while h: c` follows
  `if h: c`: `@C` in the body. After the loop, `@!C` when no `break`
  leaves it; otherwise `h` is out of scope there, with an error that
  points to `gives`. `while h: let p = e` follows RFC 0039's named `let`.
- **Loop `gives`** (`ops.loop.gives`). Same syntax and meaning as a
  function's `gives`, with the loop's exits in place of its returns. Each
  exit discharges each entry as a hole, or explicitly: `break # (p)`, as
  `return e # (p)`. The condition-false exit knows `!C`, the kept
  bindings, and whatever the code before the test knows. On `while`,
  `while let`, `for` and `loop` alike.
- **Explicit capture.** Every proof an exit produces can be written: the
  condition by its name, each `break`'s by `# (..)`, and the result by
  the `gives` entry's name. The condition-false exit has its own slot, `else # (p)` after the body
(`while h: c gives(@Q) { .. } else # (p)`), the counterpart of
`break # (p)` and `return e # (p)` (L6). Nothing is known after a loop that cannot be named.
- **A loop binds like a call** (L7). A loop with a `gives` is an
  expression with a contract: `let r # (e) = loop ..;` binds the value
  and the proofs, `let _ # (e) = while ..;` the proofs, and unbound
  entries enter the scope unnamed, as a call's do
  (`fn.contract.explicit`). The block's own names label entries, for
  `break # {h: p}`, as a function's do (`fn.contract.scope`).
- **What `gives` holds** (L5). What a function's holds
  (`fn.contract.only`): proofs and permissions. Logical values are not
  contract entries for functions either; a function returns them as
  results, and a loop as its `break` value.
- **No invariant construct.** The owner's direction: kept proof bindings
  (`logic.kept`) are the invariants, re-proved where they are assigned,
  and in scope at every exit. Chapter 40 shows the sum, the search, a
  `for` over a range, `while let` over an iterator, nested loops and
  `continue`.
- **Scope and versions.** `gives` entries are templates over the exit's
  versions, as kept bindings are, and name only what is in scope before
  the loop. The condition-false exit knows only `!C`, kept
  bindings and facts about places the loop does not write
  (`core.check.loop`).

### Worked loops: what a `for` can state without its counter

The owner asked whether the facts wanted after real `for` loops can be
stated without the loop variable, which a kept binding may not mention
(`ops.for.kept`). Eight common loops follow. For each: the fact wanted
after the loop, whether a `for` can prove it under this RFC, and the
proof with `while` (which works today). `sum`, `count` and `max` are
ordinary recursive logic functions over a prefix (`sum(v, k)` is
`v[0] + .. + v[k - 1]`).

**The finding: no, not in general.** A fact about *every element
processed* is a fact about a prefix, and a prefix is named by a
position. A `for` hides its position: the range's counter exists only in
the body, and `for x in it` hides the iterator. What a `for` can state
is (1) facts about state it does not write, (2) existential facts
("some element is k", "m is one of the elements"), proved at the
iteration that finds the witness, where the counter is in scope, and (3)
anything the body passes out by `return` or `break` while the counter is
in scope. Universal facts over the processed part, which are most loop
postconditions, need the position.

| # | Loop | Fact wanted after it | `for` today | `while` |
|---|---|---|---|---|
| 1 | sum of a slice | `s === sum(v, n)` | no | yes |
| 2 | all satisfy P (return on failure) | `forall j < n: v[j] > 0` | no | yes |
| 3 | find first index | found: `v[i] === k && forall j < i: v[j] !== k`; else `forall j < n: v[j] !== k` | found and `v[i] === k` only (by `return`); first-ness and the miss: no | yes |
| 4 | map into an output buffer | `forall j < n: out[j] === f(v[j])` | no | yes |
| 5 | max scan | `exists j < n: v[j] === m` and `forall j < n: v[j] <= m` | the `exists` half yes; the `forall` half no | yes |
| 6 | count matches | `c === count(v, n)`, even `c <= n` | no | yes |
| 7 | zip two slices | `forall j < n: out[j] === a[j] + b[j]` | no | yes |
| 8 | nested 2D | `forall r < R, c < C: t[c][r] === g[r][c]` | no (neither level) | yes |

Loop 1, sum. The invariant is a fact about the prefix up to the counter:

```
let mut i = 0;
let mut s: Nat = 0;
let mut inv: @(s === sum(v, i) && i <= v.len()) = _;
while h: i < v.len() {
    s = s + v[i];
    i = i + 1;
    inv = _;                      // sum(v, i + 1) === sum(v, i) + v[i]
}
// h: !(i < v.len()) and inv: s === sum(v, v.len())
```

As `for i in 0..v.len()`, `inv` would have to say `s === sum(v, i)`,
and `i` is not in scope where `inv` is declared. No other kept state
can stand in for it: a logical counter `k` kept beside the loop needs a
kept fact `k === i` to be useful, which mentions `i` again.

Loop 5, max scan, shows the split. The `exists` half needs no position:

```
let mut m = v[0];
let mut attained: @(exists |j: Nat| j < v.len() && v[j] === m) = _;   // j = 0
for i in 0..v.len() {
    if v[i] > m { m = v[i]; attained = _; }   // j = i, i < v.len() from ops.for
}
// attained holds; "m is at least every element" cannot be stated
```

Loop 3, find. The hit is passed out by `return` while `i` is in scope;
the miss and first-ness are universal over the prefix:

```
for i in 0..v.len() {
    if h: v[i] == k { return Some(i) # (h); }   // v[i] === k: fine
}
None                                            // forall j < n: v[j] !== k: no
```

Loops 2, 4, 6 and 7 have loop 1's shape: an accumulator (a flag, an
output buffer, a count) and a fact relating it to the prefix `0..i`.
Loop 8 needs that at both levels; note that the inner loop's kept
binding *may* mention the outer counter, which is in scope where it is
declared, so only each loop's own position is the gap.

Iterator loops have the same gap, for the same reason: `for x in v.iter()`
hides `it`, and a fact about what has been consumed is a fact about
`it`'s position (`ops.for.facts` already sends such loops elsewhere).

**The smallest fix (L8 (a)): iterate a named iterator in place.** If a
`for` advances an iterator that is an ordinary place before the loop,
the loop's position is that place's model, and kept bindings and
`gives` can mention it. No loop construct is added; the pieces are one
`for` form and library contracts.

*The `for` form.* `for x in &mut it { body }`, where `it` is a place
whose type implements `Iterator`, means `ops.for.iter`'s loop without
its `let`, over `it` itself:

```
loop {
    match it.next() { Some(x) => { body }, None => break }
}
```

`it` stays in scope and owned by its binding; the loop holds it
exclusively while it runs (the body cannot use `it`), and after the loop
it holds what the last `next` left. `ops.for.lend` applies to
`for x in &mut p` only when the type of `p` does not implement
`Iterator`. This is a rule of `for`, not an impl of `Iterator` for
`&mut I` as in Rust: an impl would make the loop's facts be about the
model of a reference and its `final!`, while the rule keeps them about
the place `it`, which kept bindings already read.

*What `next` promises.* A trait member's contract is the trait's
(impls restate it), so the trait states one generic contract and each
iterator supplies its meaning through a logical member, as `Assurance`
does with `bound`:

```
pub trait Iterator {
    type Item;
    type Needs;
    /// What one step does: the iterator before, what `next` returned,
    /// the iterator after (models).
    logic fn step(before: Self, item: Option<Self::Item>, after: Self) -> Prop;
    fn next(&mut self) -> (item: Option<Self::Item>) needs(&Self::Needs)
        gives(@(Self::step(self, item, final!(self))));
}
```

(`self` in the `gives` is its model at the call, `final!(self)` its
model when the call ends.) In the loop above, the `Some(x)` arm knows
`I::step(it₀, Some(x), it)` and the `None` exit knows
`I::step(it₀, None, it)`, where `it₀` is `it` before that call. A
`step` with no body would be an error, so existing iterators each write
one; `true` is allowed and promises nothing.

*Ranges.* `a..b` as an expression is a value of the std type
`struct Range<T> { start: T, end: T }` (today it exists only as a `for`
head and in slicing). For each unsigned integer type `T`:

```
impl Iterator for Range<T> {
    type Item = T;
    type Needs = ();
    logic fn step(b: Range<T>, item: Option<T>, a: Range<T>) -> Prop {
        if b.start < b.end {
            item === Some(b.start) && a.start === b.start + 1 && a.end === b.end
        } else {
            item === None && a === b
        }
    }
    fn next(&mut self) -> (item: Option<T>) needs(&()) gives(@(Self::step(self, item, final!(self)))) {
        if h: self.start < self.end {
            let i = self.start;
            self.start = (self.start + 1) by h;   // fits: start < end <= T::MAX
            Some(i)
        } else { None }
    }
}
```

`for i in a..b` keeps its built-in meaning (`ops.for`) for loops that
need no position fact.

*Sum, end to end.* `sum(v, k)` is `v[0] + .. + v[k - 1]`, a recursive
logic function. Every step is shown; `r₀` and `s₀` are `r` and `s` at
the top of the iteration.

```
fn total(v: &[u32]) -> (s: Nat) gives(@(s === sum(v, v.len()))) {
    let mut r = 0..v.len();
    let mut s: Nat = 0;
    let mut inv: @(s === sum(v, r.start) && r.start <= r.end && r.end === v.len()) = _;
    // entry: sum(v, 0) === 0 by unfolding, 0 <= v.len(), r.end === v.len()
    for i in &mut r {
        // known: inv about r₀, s₀; step(r₀, Some(i), r), so
        //   r₀.start < r₀.end, i === r₀.start, r.start === i + 1, r.end === r₀.end
        s = s + v[i];                        // index: i < r₀.end === v.len()
        let u = unfold!(sum(v, i + 1));      // sum(v, i + 1) === sum(v, i) + v[i]
        inv = _;                             // s === s₀ + v[i] === sum(v, i) + v[i] === sum(v, r.start);
                                             // r.start === i + 1 <= r.end; r.end === v.len()
    }
    // the None exit: step(r₀, None, r) gives !(r₀.start < r₀.end) and r === r₀,
    // so inv is about r: s === sum(v, r.start), r.start <= r.end, not <, so r.start === v.len()
    s                                        // the function's gives: a hole, filled from the above
}
```

*Map into a buffer, end to end.* `f` is a run-time function with
`gives(@(y === g(x)))` for a logic function `g`.

```
fn map_into(v: &[u32], out: &mut [u32]) needs(@(out.len() === v.len()))
    gives(@(forall |j: Nat| j < v.len() ==> final!(out)[j] === g(v[j])))
{
    let mut r = 0..v.len();
    let mut done: @(forall |j: Nat| j < r.start ==> out[j] === g(v[j])) = _;   // vacuous at 0
    let mut ends: @(r.end === v.len() && r.start <= r.end) = _;
    for i in &mut r {
        // known: done, ends about r₀ and out₀; i === r₀.start < r₀.end, r.start === i + 1, r.end === r₀.end
        out[i] = f(v[i]);                    // indexes: i < v.len() === out.len(); gives: out[i] === g(v[i])
        done = _;                            // for j < i + 1: j < i reads out₀[j] (out changed only at i);
                                             // j === i is the write. The search needs the array-update
                                             // facts (out[j] === out₀[j] for j !== i) and a case split on
                                             // j < i: today that is a proof written by hand, the same one
                                             // the `while` version needs (exported Lean lemmas, as decided)
        ends = _;
    }
    // None exit: r.start === r.end === v.len(), so done gives the function's gives at out's final value
}
```

*A user-defined iterator.* The iterator's author writes `step`; the
loop uses it as it uses `Range`'s.

```
struct Countdown { n: u32 }

impl Iterator for Countdown {
    type Item = u32;
    type Needs = ();
    logic fn step(b: Countdown, item: Option<u32>, a: Countdown) -> Prop {
        if b.n === 0 { item === None && a === b }
        else { item === Some(b.n) && a.n === b.n - 1 }
    }
    fn next(&mut self) -> (item: Option<u32>) needs(&()) gives(@(Self::step(self, item, final!(self)))) {
        if h: self.n == 0 { None } else { let k = self.n; self.n = (self.n - 1) by h; Some(k) }
    }
}

fn factorial(n: u32) -> (p: Nat) gives(@(p === fact(n))) {
    let mut c = Countdown { n };
    let mut p: Nat = 1;
    let mut inv: @(p * fact(c.n) === fact(n)) = _;
    for k in &mut c {
        p = p * k;                           // step: k === c₀.n, c.n === k - 1, k !== 0
        let u = unfold!(fact(k));            // fact(k) === k * fact(k - 1)
        inv = _;
    }
    p                                        // None exit: c.n === 0 and fact(0) === 1
}
```

*Over a slice.* `for x in v` and `for x in &v` hide their iterator
(`ops.for.lend`), as now. To keep a position, name the slice's iterator:
`let mut it = v.iter(); for x in &mut it { .. }`. Its model is
`{ s, pos }` (the slice's model and how many elements were taken), and
its `step` is `Range`'s with `item === Some(s[pos])`; the sum's
invariant becomes `s === sum(v, it.pos)`. A `Vec` is the same through
its `iter`.

*What changes.* `ops.for.iter` gains the place form; `ops.for.kept` and
`ops.for.facts` say one thing: a fact about a loop's position is stated
over a named iterator, or a `while` counter. In std, `Iterator` gains
`step` and `next`'s `gives`; `Range<T>` and the slice iterator's models
and `step`s are written. These are std and RFC 0037-style changes and go
in their own design PR if L8 (a) is chosen; RFC 0040 records only the
`for` form.

The alternative, L8 (b), keeps the language as is and documents that a
loop with a position fact is a `while`; every loop above works that way
today.

### Core and elaboration

The loop's exit join point gets one proof parameter per `gives` entry.
Each `break` passes its proofs as arguments (`break L(t..)`); the
condition-false exit passes holes, filled by the search. The code after
the loop binds the entries. `while h: c` is the named `if` on the
condition at the loop's head, with `h` an exit parameter when no `break`
exists. This is `core.check.loop` as it stands.

## Rules

| Rule | Examples |
|---|---|
| `ops.loop.gives` | `litmus-packages/loop-exits/body-local.reject.json`, `litmus-packages/loop-exits/break-explicit.accept.json`, `litmus-packages/loop-exits/break-proofs-without-gives.reject.json`, `litmus-packages/loop-exits/break-value.accept.json`, `litmus-packages/loop-exits/continue-not-exit.accept.json`, `litmus-packages/loop-exits/else-explicit.accept.json`, `litmus-packages/loop-exits/else-on-loop.reject.json`, `litmus-packages/loop-exits/else-without-gives.reject.json`, `litmus-packages/loop-exits/for-gives.accept.json`, `litmus-packages/loop-exits/gives-disjunction.accept.json`, `litmus-packages/loop-exits/gives-name-in-body.reject.json`, `litmus-packages/loop-exits/gives-unproved-break.reject.json`, `litmus-packages/loop-exits/inner-break.reject.json`, `litmus-packages/loop-exits/kept-at-exit.accept.json`, `litmus-packages/loop-exits/loop-gives.accept.json`, `litmus-packages/loop-exits/no-exit.accept.json`, `litmus-packages/loop-exits/stale-before-loop.reject.json`, `litmus-packages/loop-exits/unnamed-entry.accept.json`, `litmus-packages/loop-exits/while-let-gives.accept.json`, `litmus-packages/loop-exits/wrong-explicit.reject.json` |
| `ops.loop.named` | `litmus-packages/loop-exits/named-condition-break.reject.json`, `litmus-packages/loop-exits/named-condition.accept.json`, `litmus-packages/loop-exits/while-let-exit.accept.json` |

## Revised rules

| Rule | Revision |
|---|---|
| `logic.facts.loop-exit` | After a loop with a `break`, its `gives` is known too. |
| `syntax.expr` | `while` takes `name :`; loops take `gives(..)`; `break` takes `# (proofs)`. |
| `syntax.lex.contextual` | `gives` before `(` after a loop's complete head. |
| `ops.match.while-let` | A loop's `gives` gives facts after the loop too. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `gives` entries are proof types, checked as a function's are. |
| Contracts, logic and proofs | New facts after loops; each is a proof passed at an exit, discharged as a hole or explicitly. No new axiom. |
| Ownership and permissions | A permission entry is passed at each exit, found by exact type or explicitly, as at a `return`; the code after the loop binds it as a call's (L5, L7). |
| Erasure and runtime behavior | Proofs are erased; no run-time effect. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | New: an exit that cannot prove an entry, at that exit: for the condition-false exit, "cannot prove `Q` where the loop's condition is false" at the condition, noting what is known there (`!C`, kept bindings, unwritten places) and suggesting `} else # (proof)`; for a `break`, "cannot prove `Q` at this `break`" suggesting `break # (proof)`; `h` used after a loop a `break` leaves. |
| Trust model and Lean model | No trust change. Grammar, check and elaboration models gain the forms; Core is unchanged. |

## Alternatives

- **Keep kept bindings only** (L1 (c)): no new syntax, but each exit
  fact must be a `let mut` proof initialized before the loop and assigned
  before each `break`; the condition-false exit cannot be named at all.
- **An automatic disjunction** (L1 (b)): `while h: c` with breaks gives
  `h: @(!C || P1 || ..)`, each `Pi` from `break # (pi)`. No declared
  proposition, but users must eliminate a disjunction they never wrote,
  and a `break` without a proof would make the whole fact useless.
- **A Dafny-style loop `invariant`/`ensures`**: `gives` is the `ensures`
  half, in the function spelling; invariants stay kept bindings.

## Prior art

Dafny and Why3 state loop invariants and know their negated guard after a
loop; a `break` must establish what the loop's caller expects. Lean's
`for`/`while` in `do` notation thread state, not proofs. Rust's
`break value` is the model for `break e # (p)`.

## Unresolved questions

Decisions L1 to L8 are on [loop-exits](../../issues/loop-exits.md), each
with a recommendation, awaiting the owner; they block the build. A
`gives` cannot name the value a `break v` gives the loop (there is no
result name for a loop); a later RFC may add one. Loop labels do not
exist in the language; a labeled `break` would prove the
`gives` of the loop it leaves, when labels come.

Implementation sequence, in one build PR after acceptance: (1) parser
and Lean grammar model (`lean-compare parse`); (2) type checking of
`gives` and the named condition, Lean check reference; (3) elaboration:
exit parameters, holes at the condition-false exit, `break # (..)`
arguments; (4) the examples as source-run tests.
