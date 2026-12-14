# RFC 0040: What a loop's exits prove

- **Status:** accepted
- **Issue:** issues/loop-exits.md
- **Supersedes:** none

## Summary

Two additions let a program state and use what holds after a loop, in
the forms the language already has for branches and functions:

- `while h: c { .. } else { .. }` names the condition, as `if h: c`
  does: `h` proves `c` in the body and `!c` in the `else` block. It is
  the loop's own name, never in scope after the loop; facts leave through
  the loop's `gives`.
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

Accepting this RFC authorizes the proposed chapter 40 and its 29 package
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
  `if h: c`: `@C` in the body and `@!C` in the `else` block. `h` is
  never in scope after the loop, with an error that points to `gives`,
  and no fact about the condition is known there, named or not, even when
  no `break` leaves the loop: every fact leaves through the `gives`
  (the owner's revision, 2026-12-09). `while h: let p = e` follows RFC 0039's named `let`.
- **Loop `gives`** (`ops.loop.gives`). Same syntax and meaning as a
  function's `gives`, with the loop's exits in place of its returns. Each
  exit discharges each entry as a hole, or explicitly: `break # (p)`, as
  `return e # (p)`. The condition-false exit knows `!C`, the kept
  bindings, and whatever the code before the test knows. On `while`,
  `while let`, `for` and `loop` alike.
- **Explicit capture.** Every proof an exit produces can be written: the
  condition by its name, each `break`'s by `# (..)`, and the result by
  the `gives` entry's name. The condition-false exit has its own code, an `else` block after the
body (`while h: c gives(@Q) { .. } else { b }`), which runs only at that
exit and gives what a `break` gives: the loop's value, and the `gives`
entries on its tail (`v # (p)`), as a function body's tail does (L6). So
`while` and `for` yield values too. Nothing is known after a loop that cannot be named.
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

### A named iterator in place: the complete example

This is L8 (a) written out in full: the trait, three iterators, and four
loops, with every proof obligation shown and how it is met. Where the
search closes an obligation, the comment says which facts it uses; where
a hand-written proof is needed today, it says so. `x₀` is `x` at the top
of the current iteration (or at a call, for `next`).

**The `for` form.** `for x in &mut it { body } else { b }`, where `it`
is a place whose type implements `Iterator`, means

```
loop {
    match it.next() {
        Some(x) => { body },
        None => break { b },        // the `else` block, if any (L6)
    }
}
```

`it` is the user's own place: it stays in scope, the loop holds it
exclusively while it runs, and kept bindings and `gives` may mention it.
This is a rule of `for`, not an impl of `Iterator` for `&mut I` (Rust's
way): with an impl the loop's facts would be about the model of a
reference and its `final`, not about the place `it`. `ops.for.lend`
applies to `for x in &mut p` only when the type of `p` does not
implement `Iterator`.

**The trait.**

```
pub trait Iterator {
    type Item;
    type Needs;

    /// What one call of `next` does, over models: the iterator before,
    /// what `next` returned, and the iterator after.
    logic fn step(before: Self, item: Option<Self::Item>, after: Self) -> Prop;

    fn next(&mut self) -> (item: Option<Self::Item>)
        needs(&Self::Needs)
        gives(@(Self::step(self, item, final(self))));
}
```

Impls restate the trait's contract, so the trait carries one generic
promise and each iterator gives it meaning through `step`, as
`Assurance` does through `bound`. A loop over `&mut it` therefore knows
`I::step(it₀, Some(x), it)` in the `Some` arm and `I::step(it₀, None,
it)` at the `None` exit.

**Ranges.** `a..b` as an expression is a `Range<T>`; `for i in a..b`
keeps its built-in meaning (`ops.for`).

```
pub struct Range<T> { pub start: T, pub end: T }

impl Iterator for Range<u32> {          // and each other unsigned type
    type Item = u32;
    type Needs = ();

    logic fn step(b: Range<u32>, item: Option<u32>, a: Range<u32>) -> Prop {
        if b.start < b.end {
            item === Some(b.start) && a.start === b.start + 1 && a.end === b.end
        } else {
            item === None && a === b
        }
    }

    fn next(&mut self) -> (item: Option<u32>) needs(&()) gives(@(Self::step(self, item, final(self)))) {
        if h: self.start < self.end {
            let i = self.start;
            self.start = self.start + 1;
            // proved `+`: start + 1 <= u32::MAX, from h: start < end and end <= u32::MAX
            Some(i)
            // gives: step(self₀, Some(i), self); with h, `step`'s `if` takes its first arm:
            //   Some(i) === Some(self₀.start)   (i === self₀.start)
            //   self.start === self₀.start + 1  (the write)
            //   self.end === self₀.end          (not written)
            // the search unfolds `step` (unfold!) and decides its `if` by h
        } else {
            None
            // gives: by !h the second arm: None === None, and self === self₀ (nothing written)
        }
    }
}
```

**A slice iterator.** Its model is the slice's model and how many
elements have been taken.

```
pub struct Iter<k: Lifetime, T> { s: Ref<k, [T]>, pos: usize }

impl<k: Lifetime, T> Iterator for Iter<k, T> {
    type Item = Ref<k, T>;
    type Needs = Alive(k);

    logic fn step(b: Iter<k, T>, item: Option<Ref<k, T>>, a: Iter<k, T>) -> Prop {
        if b.pos < b.s.len() {
            item === Some(b.s[b.pos]) && a.pos === b.pos + 1 && a.s === b.s
        } else {
            item === None && a === b
        }
    }

    fn next(&mut self) -> (item: Option<Ref<k, T>>) needs(&Alive(k)) gives(@(Self::step(self, item, final(self)))) {
        if h: self.pos < self.s.len() {
            let x = &self.s[self.pos];      // index: h
            self.pos = self.pos + 1;        // proved `+`: pos < len <= usize::MAX
            Some(x)                         // gives: as Range's, x's model is s[pos₀]
        } else {
            None
        }
    }
}

impl<T> [T] {
    pub fn iter<k: Lifetime>(self: Ref<k, [T]>) -> (it: Iter<k, T>) needs(&Alive(k))
        gives(@(it.s === self && it.pos === 0))
    { Iter { s: self, pos: 0 } }
}
```

**A user-defined iterator.**

```
struct Countdown { n: u32 }

impl Iterator for Countdown {
    type Item = u32;
    type Needs = ();

    logic fn step(b: Countdown, item: Option<u32>, a: Countdown) -> Prop {
        if b.n === 0 { item === None && a === b }
        else { item === Some(b.n) && a.n === b.n - 1 }
    }

    fn next(&mut self) -> (item: Option<u32>) needs(&()) gives(@(Self::step(self, item, final(self)))) {
        if h: self.n == 0 {
            None                            // step's first arm by h
        } else {
            let k = self.n;
            self.n = self.n - 1;            // proved `-`: n !== 0 by !h
            Some(k)                         // step's second arm: k === n₀, n === n₀ - 1
        }
    }
}
```

**Loop 1: sum of a slice, over a range.** `sum(v, k)` is
`v[0] + .. + v[k - 1]`:

```
logic fn sum(v: &[u32], k: Nat) -> Nat {
    if k === 0 { 0 } else { sum(v, k - 1) + v[k - 1] }
}

fn total(v: &[u32]) -> (s: Nat) gives(@(s === sum(v, v.len()))) {
    let mut r = 0..v.len();
    let mut s: Nat = 0;
    let mut inv: @(s === sum(v, r.start) && r.start <= r.end && r.end === v.len()) = _;
    // on entry: sum(v, 0) === 0 (unfold), 0 <= v.len(), r.end === v.len() (r was just built)
    for i in &mut r {
        // known: inv about r₀ and s₀; step(r₀, Some(i), r), which unfolds to
        //   r₀.start < r₀.end, i === r₀.start, r.start === i + 1, r.end === r₀.end
        s = s + v[i];                   // index: i < r₀.end === v.len()
        let u = unfold!(sum(v, i + 1)); // sum(v, i + 1) === sum(v, i) + v[i]
        inv = _;
        // s === s₀ + v[i] === sum(v, r₀.start) + v[i] === sum(v, i + 1) === sum(v, r.start)
        // r.start === i + 1 <= r₀.end === r.end;  r.end === v.len()
        // closed by the search: rewriting with the equations above, then `order`
    }
    // the None exit: step(r₀, None, r) gives !(r₀.start < r₀.end) and r === r₀.
    // inv, about r₀, is about r; with r.start <= r.end and not <, r.start === r.end === v.len()
    s                                   // the function's gives: s === sum(v, v.len()), filled from that
}
```

**Loop 2: map into an output buffer.** `f` is a run-time function with
`gives(@(y === g(x)))`:

```
fn map_into(v: &[u32], out: &mut [u32])
    needs(@(out.len() === v.len()))
    gives(@(forall |j: Nat| j < v.len() ==> final(out)[j] === g(v[j])))
{
    let mut r = 0..v.len();
    let mut done: @(forall |j: Nat| j < r.start ==> out[j] === g(v[j])) = _;   // vacuous: r.start === 0
    let mut ends: @(r.end === v.len() && r.start <= r.end && out.len() === v.len()) = _;
    for i in &mut r {
        // known: done, ends about r₀, out₀; i === r₀.start < r₀.end, r.start === i + 1, r.end === r₀.end
        out[i] = f(v[i]);
        // indexes: i < v.len() === out.len(); f gives out[i] === g(v[i])
        done = _;
        // for j < i + 1: if j < i, out[j] === out₀[j] (only out[i] was written) === g(v[j]) by done₀;
        // if j === i, the write. This needs the element-write facts
        // (out[j] === out₀[j] for j !== i) and a case split on j < i under the forall:
        // today a hand-written proof (an exported Lean lemma), the same one the `while` version needs.
        ends = _;
    }
    // None exit: r.start === r.end === v.len(); done is the function's gives at out's final value
}
```

**Loop 3: sum over the slice's iterator.** The same as loop 1, with the
iterator's position in place of the range's:

```
fn total_iter(v: &[u32]) -> (s: Nat) gives(@(s === sum(v, v.len()))) {
    let mut it = v.iter();               // gives it.s === v && it.pos === 0
    let mut s: Nat = 0;
    let mut inv: @(s === sum(v, it.pos) && it.pos <= v.len() && it.s === v) = _;
    for x in &mut it {
        // step(it₀, Some(x), it): it₀.pos < len, x's model === v[it₀.pos], it.pos === it₀.pos + 1, it.s === v
        s = s + *x;
        let u = unfold!(sum(v, it.pos)); // sum(v, it₀.pos + 1) === sum(v, it₀.pos) + v[it₀.pos]
        inv = _;
    }
    s                                    // None exit: !(it.pos < len) with inv: it.pos === v.len()
}
```

**Loop 4: a user iterator, with a value from the `else` block (L6).**

```
fn factorial(n: u32) -> (p: Nat) gives(@(p === fact(n))) {
    let mut c = Countdown { n };
    let mut p: Nat = 1;
    let mut inv: @(p * fact(c.n) === fact(n)) = _;       // 1 * fact(n) === fact(n)
    for k in &mut c {
        // step(c₀, Some(k), c): c₀.n !== 0, k === c₀.n, c.n === k - 1
        p = p * k;
        let u = unfold!(fact(k));                         // fact(k) === k * fact(k - 1), k !== 0
        inv = _;                                          // p₀ * k * fact(k - 1) === p₀ * fact(k) === fact(n)
    } else {
        // the None exit: c.n === 0, so fact(c.n) === 1 and inv gives p === fact(n)
        p
    }
}
```

**Naming each step's proof (L9).** In the loops above the step fact of
`next` is used as a known fact: the search finds it, as it finds a
call's unbound `gives` (`fn.contract.explicit`). That is enough for
every example, but by the rule that every implicit proof can be
captured, it also has a name form. `for` binds `next`'s `gives` the way
`let` binds a call's, with `#` after the pattern:

```
for x # (s) in &mut it { body } else { b }
```

`s` is the proof `next` gave for this step, as in
`let r # (s) = it.next();`. Like `h` in `if h: c` and `while h: c`, the
one name proves what each place knows:

- in `body`: `I::step(it₀, Some(x), it)`;
- in the `else` block `b`: `I::step(it₀, None, it)`;
- after the loop, nothing: `st` is out of scope, as `h` is; what it proves
  leaves through the loop's `gives`.

`for x # {e: s} in ..` binds by name. Without `#` the same facts are
known unnamed. `while let` over a call is the same form, being a `let`
link: `while let Some(x) # (s) = it.next() { .. }` binds the call's
`gives` (in the body the result is `Some(x)`; after the loop it is a
value that does not match, `!matches!(r, Some(_))` known unnamed); `if
let` and `let .. else` take it too. The built-in range loop names its
fact the same way: `for i # (s) in a..b` with `s: @(a <= i && i < b)`.

Loop 1 with every step named:

```
for i # (st) in &mut r {
    // st: Range::step(r₀, Some(i), r); the search unfolds `step` and decides its `if`
    s = s + v[i];
    let u = unfold!(sum(v, i + 1));
    inv = _;
} else {
    // st: Range::step(r₀, None, r), so r === r₀ and !(r.start < r.end)
    ..
}
```

(`r₀` here is notation in comments, as above; the proof's proposition
is about `r` at the call and after it, as a kept binding's is about the
versions it was proved at.)

**`for x in v` over a slice** keeps its meaning (`ops.for.lend`: a lend
scope and a hidden iterator), for loops that need no position fact. To
state one, name the iterator as in loop 3.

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
| `ops.loop.gives` | `litmus-packages/loop-exits/body-local.reject.json`, `litmus-packages/loop-exits/break-explicit.accept.json`, `litmus-packages/loop-exits/break-proofs-without-gives.reject.json`, `litmus-packages/loop-exits/break-value.accept.json`, `litmus-packages/loop-exits/continue-not-exit.accept.json`, `litmus-packages/loop-exits/else-explicit.accept.json`, `litmus-packages/loop-exits/else-on-loop.reject.json`, `litmus-packages/loop-exits/else-value.accept.json`, `litmus-packages/loop-exits/break-value-needs-else.reject.json`, `litmus-packages/loop-exits/for-gives.accept.json`, `litmus-packages/loop-exits/gives-disjunction.accept.json`, `litmus-packages/loop-exits/gives-name-in-body.reject.json`, `litmus-packages/loop-exits/gives-unproved-break.reject.json`, `litmus-packages/loop-exits/inner-break.reject.json`, `litmus-packages/loop-exits/kept-at-exit.accept.json`, `litmus-packages/loop-exits/loop-gives.accept.json`, `litmus-packages/loop-exits/no-exit.accept.json`, `litmus-packages/loop-exits/stale-before-loop.reject.json`, `litmus-packages/loop-exits/unnamed-entry.accept.json`, `litmus-packages/loop-exits/while-let-gives.accept.json`, `litmus-packages/loop-exits/wrong-explicit.reject.json` |
| `ops.for.place` | `litmus-packages/loop-exits/for-place-kept.accept.json`, `litmus-packages/loop-exits/for-place-step-named.accept.json`, `litmus-packages/loop-exits/for-place-step-after-loop.reject.json` |
| `ops.loop.named` | `litmus-packages/loop-exits/named-condition-after.reject.json`, `litmus-packages/loop-exits/named-condition-break.reject.json`, `litmus-packages/loop-exits/named-condition.accept.json`, `litmus-packages/loop-exits/while-let-exit.accept.json`, `litmus-packages/loop-exits/exit-fact-dropped.reject.json` |

## Revised rules

| Rule | Revision |
|---|---|
| `logic.facts.loop-exit` | `!C` is known only in the `else` block, never after the loop; after it, kept bindings and the `gives`. |
| `syntax.expr` | `while` takes `name :`; loops take `gives(..)`; `break` takes `# (proofs)`. |
| `syntax.lex.contextual` | `gives` before `(` after a loop's complete head. |
| `ops.match.while-let` | The non-match fact is known in the `else` block, and after the loop only through the `gives`. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `gives` entries are proof types, checked as a function's are. |
| Contracts, logic and proofs | New facts after loops; each is a proof passed at an exit, discharged as a hole or explicitly. No new axiom. |
| Ownership and permissions | A permission entry is passed at each exit, found by exact type or explicitly, as at a `return`; the code after the loop binds it as a call's (L5, L7). |
| Erasure and runtime behavior | Proofs are erased; no run-time effect. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | New: an exit that cannot prove an entry, at that exit: for the condition-false exit, "cannot prove `Q` where the loop's condition is false" at the condition, noting what is known there (`!C`, kept bindings, unwritten places) and suggesting `} else { () # (proof) }`; for a `break`, "cannot prove `Q` at this `break`" suggesting `break # (proof)`; `h` used after a loop a `break` leaves. |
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

Decisions L1 to L9 are on [loop-exits](../../issues/loop-exits.md), each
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
