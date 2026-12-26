# RFC 0147: The kernel checks arithmetic certificates

- **Status:** proposed
- **Issue:** issues/arithmetic-certificates.md
- **Supersedes:** none

## Summary

`linear` finds a proof by adding up comparisons, and then writes each addition
as a proof step that the kernel checks by general reasoning. This RFC lets it
write only which comparisons to add and how often. The kernel adds them up
itself, in about 230 lines of Rust that become trusted. Lean proves that the
rule is sound, and a comparison of both kernels tests that the Rust code follows
it. This changes `logic.hole.linear.certificate` of
[RFC 0047](0047-linear-procedure.md) and adds a row to
[the trust model](../TRUST.md). The owner chose it on 2026-12-25
([record](../decisions/kernel-checks-arithmetic-certificates.md)). No program is
accepted or refused because of it, but for sums of more than 1,024 terms, below.

## Motivation

```proverb-loose
fn middle(xs: &[u32], lo: usize, hi: usize) -> u32
    needs(@(lo < hi), @(hi <= xs.len()))
{
    let mid = lo + (hi - lo) / 2;
    xs[mid]                          // needs mid < xs.len()
}
```

Finding that `mid < xs.len()` holds is a few additions of small integers. The
proof that says so was a term of hundreds of nodes: it names a table of the
unknowns, restates each fact with coefficients out of that table, and combines
the restated facts with lemmas. Building that term and checking it took most of
the time of `check` on code that indexes slices.

`check` of a 758-line port of LevelDB files, on one core:

| | Whole check |
|---|---|
| Before | 756 ms |
| Arithmetic goals go to `linear` first (no change to the rules) | 494 ms |
| And with certificates | 178 ms |

## Design

### What the kernel gets

Three names in the prelude of both kernels. In Rust terms:

```proverb-loose
prop Holds(s: Nat);                       // the statement that the numeral `s` writes
logic fn ok(s: Nat, c: Nat) -> bool;      // do the steps `c` show it?
logic fn holds(s: Nat, c: Nat, h: @(ok(s, c) === true)) -> @(Holds(s));
```

`Holds(s)` computes to an ordinary proposition, so that a proof of it can be
applied like any function. For `x + 1 <= y` and `2 * y <= z`, which give
`2 * x + 2 <= z`:

```proverb-loose
forall |x: Nat, y: Nat, z: Nat| x + 1 <= y ==> 2 * y <= z ==> 2 * x + 2 <= z
```

`linear` writes `holds(s, c, _)(x, y, z, fact1, fact2)`. The facts and the goal
keep the form that the program gave them. The kernel's ordinary rules check that
each fact proves what the statement asks of it.

### What a certificate says

`s` and `c` are numerals, because the kernels, the core's file format and Lean
already have those, of any size. The decimal digits of one are read as text: a
`9` stands before each word, an `8` between two numbers of a word, and the
numbers are in base 8, so they have no such digits. No arithmetic is needed to
read one.

A statement is the number of unknowns, and then each fact and the goal in
postfix form. A word is a numeral, an unknown, `+ 1`, `+`, a product with a
numeral on its left or on its right, or the end of a fact.

The steps work on inequalities `c + k0 * x0 + k1 * x1 + .. <= 0`. The facts are
the first ones, and then comes the goal's denial. There are four kinds of steps:

| Step | Meaning |
|---|---|
| add `k` times inequality `i` | to the running sum, which begins at 0 |
| add `k` times `0 <= xi` | the unknowns are naturals |
| divide by `g` | `g` must divide every coefficient; the constant is rounded up |
| keep | the running sum becomes one more inequality, and a new sum begins |

The steps show the statement if in the last sum the constant is positive and no
coefficient is negative: no naturals make such a sum `<= 0`.

For the example, the denied goal is `z + 1 <= 2 * x + 2`. Twice the first fact,
the second one and the denied goal add up to `1 <= 0`.

### Why it is sound

`lean/Proverb/LinearCertificate.lean` defines the reading, the statement and the
check, and proves `holds` for every `s` and `c`. It uses Lean's three standard
axioms and no others. A numeral that writes no statement says `True`, and steps
that mean nothing are refused, so every numeral has an answer and there is no
case to leave out.

What is left to trust is that the Rust kernel computes the same `Holds` and `ok`
as Lean's definitions. `cargo xtask diff-proof` gives both the same
certificates: correct ones, and ones with a changed digit, a missing step or a
wrong number. Lean also checks again every proof term that the Rust kernel
accepts. The Rust code uses 128-bit integers and starts again with integers of
any size when a number does not fit.

### One new limit

The statement writes a sum in full. A term can be shared: `let b = a + a; let c =
b + b;` and so on has 40 nodes after 20 steps, and a million written out. So a
sum of more than 1,024 numerals, unknowns and operations is read as one unknown,
and an error that this may have caused names the limit. A program that needs such
a sum added up is accepted today and will be refused. None in std or in the
repository does.

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.linear.certificate` | `litmus/logic-hole/linear-combination.accept.prvb`, `litmus/logic-hole/linear-certificate-rounds.accept.prvb` |
| `logic.hole.linear.facts` | `litmus/logic-hole/linear-long-sum.accept.prvb`, `litmus/logic-hole/linear-long-sum.reject.prvb` |
| `logic.hole.linear.fail` | `litmus/logic-hole/linear-long-sum.reject.prvb` |

No example can show a certificate being refused: a program can't write one.
`diff-proof` and the kernel's tests do that.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | The same goals are proved, but for the limit on sums. A program can't name the three constants |
| Ownership and permissions | None |
| Erasure and runtime behavior | None |
| Modules, compilation and caching | Stored proofs get shorter. The cache of `linear`'s earlier searches is removed: a search now costs less than the lookup |
| C interoperability | None |
| Diagnostics | One more limit that a failure can name |
| Trust model and Lean model | One more row, `trusted.kernel.linear`. The lemmas that the longer proofs used leave the prelude |

## Alternatives

- **Keep the longer proofs.** Nothing new is trusted. The table above is the cost.
- **Let the kernel run a checker that is an ordinary definition,** proved sound
  in Lean and exported into the prelude. Nothing new is trusted either. A trial
  on 2026-12-25 found that writing the proofs got faster, from 71 to 47 ms for
  131 proofs, and checking them slower, from 71 to 86 ms. The kernel computes
  one step of a definition at a time, where Rust adds two numbers.
- **A new kind of proof term for certificates** in place of numerals. The core's
  file format, the term store, both kernels and every pass that walks terms
  would get a case for it. With names and numerals, only the two kernels change.
- **A certificate for each comparison,** without the facts in the statement. Each
  fact then needs proof steps that restate it, which is where most of the time
  went.

## Prior art

Lean's `omega` and `linarith` write terms that the kernel checks by general
reasoning, and `bv_decide` runs a compiled checker, trusting the compiler. Coq's
`lia` checks certificates with a proved checker that the kernel runs, close to
the second alternative. Lean's kernel has built-in arithmetic on numerals, as
ours does, trusted for the same reason: speed.

## Unresolved questions

None. The build is in one pull request with the Lean proof, and it does not land
without the comparison.
