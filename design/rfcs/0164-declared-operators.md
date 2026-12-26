# RFC 0164: operators are declared functions

- **Status:** proposed
- **Issue:** issues/declared-operators.md
- **Supersedes:** none

## Summary

Each built-in operator on integers, `bool` and `char` becomes a function that
`foundation::prim` declares, as std declares `wrapping_add` today. Most have no body, and four
have a short one that only proves their facts. Its `needs` and
`gives` say what the operator owes and what it tells the code after it. Nothing is
trusted: the compiler proves each `gives` where it is declared, once.

Programs mean what they mean now, with one gain: an unsigned `x >> n` by a variable is
known to be at most `x`, which chapter 6 promises and the compiler doesn't do today.
Checking `&` gets about 5 times faster, `/` and `%` by a variable about 1.5 times, and `+` stays the same.

Nothing is built. A trial compiler that does this for all operators on integers was
measured, and the numbers below are from it. Codex does the build, by
[the plan](../../issues/declared-operators-build.md).

## Motivation

`a & b` tells the code after it that `r <= a && r <= b` (RFC 0156). That fact is in no
source file. It is a few lines in the elaborator, which writes a proof of it at every
`&` in every program. `/` and `%` work the same way, and `>>` was forgotten. So nobody can
look up what an operator gives, a new fact needs a compiler change, and checking 12,000
`&` takes 181 ms where `^`, which gives nothing, takes 25 ms.

`wrapping_add` shows the better way. It is declared in Proverb, and its contract is read
like any other. But it is compiled to a real call in dev builds, and its result
is only known through a fact.

## Design

### What a declaration looks like

```
#[attr(Lang { item: "intrinsic.add.proved.u32" })]
pub fn add_u32(a: u32, b: u32) -> (r: u32)
    needs(@(a + b < pow2(32)))
    gives(@(r === a + b));

#[attr(Lang { item: "intrinsic.and.wrapping.u32" })]
pub fn and_u32(a: u32, b: u32) -> (r: u32)
    gives(@(r === a & b), @(r <= a && r <= b))
{
    let r = a & b;
    let left = land_le_left(a, b);
    let right = land_le_right(a, b);
    r # (_, _)
}
```

`cargo xtask std` writes them from one template, for every integer type, so the template
is the one place where the facts are.

`x & y` in a program is then a call of `and_u32(x, y)`. `by` gives the proof that `needs`
asks for, as today. A program can also call `foundation::prim::and_u32` by name, for
instance to name the fact: `let r # (value, bounds) = and_u32(x, y);`.

### The first entry is what the result is, and not a fact in scope

This is the one way in which an operator differs from an ordinary call, and the trial
shows that it has to. An ordinary call's result is a new, unknown value, and
`r === a + b` is a fact about it. For operators that breaks programs that check today:

```
if t { x = a ^ b; } else { x = a ^ b; }
prove!(x === a ^ b);          // refused with an ordinary call: the fact stays in its branch

let x1 = a + 1;               // 64 sums of `a`, then a proof about `a`:
..                            // refused with ordinary calls, since `linear` considers 64 facts
```

So the core goes on defining the result as `a + b`. The first entry holds wherever
the result is known, and uses up nothing.

### The other entries are facts, as after any call

`r <= a && r <= b` is in scope after each `&`. The one exception is `/`, `%` and `>>` by
a numeral. There `linear` already reads `a === (a / 16) * 16 + a % 16` off the quotient, which
says more. With the fact as well, 20 different quotients of one variable are enough
to refuse a later proof about that variable. The compiler makes this exception today.

### Which facts they are

Those that the elaborator adds today, and `r <= a` for `>>`. All are for unsigned types: `r <= a` for `/`
and `>>`, `r < b` for `%`, `r <= a && r <= b` for `&`. Chapter 6 also says things that no compiler has
given: that `x / y <= x` for signed numbers too, which is false for `-5 / 3`, and that
`r * 2^n <= x < (r + 1) * 2^n` after `x >> n` by a variable. The revised rule says what is given. More
facts are then a line in the template each, and a question for the owner.

### Who proves the facts

The compiler, once for each declaration, when std is built. `_` proves most of them. For
`a / b <= a` it can't, since `b` is not a numeral, so the declaration has a body that names the
lemma. The body may only run the operator, bind proofs, and return. Elaboration checks that form
and reports the error, and the core checks it again. It has to: a body that loops would prove anything, while the machine runs the
instruction. So a false or unproved fact in the template stops std's build.

### Running code

An operator is the machine instruction in every build, as today. `wrapping_add`,
`overflowing_mul` and std's other methods that are one instruction become so too in dev
builds, where they are calls today. A loop of 400 million rounds with two of them took
0.85 s instead of 1.68 s in the trial.

### What it costs and saves

Measured with a trial compiler on main at 39f0b68dd, 4 cores, medians of 7 to 15 runs in turns. Each program
of the first group has 1,200 functions with 10 operations each, and its time is what it takes over the same
functions without operations.

| What | Main | Trial |
|---|---|---|
| Check 12,000 `&` | 181 ms | 35 ms |
| Check 12,000 `&`, each on the last one's result | 337 ms | 14 ms |
| `%` by a variable | 159 ms | 97 ms |
| `/` by a variable | 141 ms | 97 ms |
| `/` or `%` by a numeral | 102 ms | 103 ms |
| `+`, with proofs from `needs` | 136 ms | 135 ms |
| `+`, each on the last one's result | 421 ms | 422 ms |
| `-` / `*` | 81 / 159 ms | 85 / 161 ms |
| `^` / `<` | 25 / 30 ms | 24 / 28 ms |
| `wrapping_add` | 43 ms | 45 ms |
| Check the LevelDB port (758 lines), 1 core / 4 cores | 140 / 109 ms | 141 / 110 ms |
| Check an empty program | 70.1 ms | 70.9 ms |
| Check and store std, all four targets | 12.9 s | 12.8 s |
| Std's stored file, 64-bit | 38,684 KiB | 39,371 KiB |
| Run the loop with two wrapping operations, dev build, Cranelift / C | 1.68 / 2.52 s | 0.85 / 1.53 s |
| The same, release build, C | 0.60 s | 0.60 s |

A difference below 5 ms is noise here. Of 2,810 test programs, one has another verdict in the trial:
`large-array-slices.prvb` overflows the compiler's stack, because of [a bug that main has too](../../issues/operators-on-elements-of-large-arrays.md)
when the program says `^` in place of `wrapping_add`. LLVM was not measured.
The trial left out the theorem for each first entry, and the 150 or so declarations for `as`, `bool` and `char`, so
std's file will grow by more than 1.8%. It kept the first entry of `wrapping_add` as a fact.

## Rules

| Rule | Examples |
|---|---|
| `ops.declared` | `litmus-packages/ops-declared/call-by-name.accept.json`, `litmus-packages/ops-declared/call-by-name-owes-the-same.reject.json` |
| `ops.declared.value` | `litmus-packages/ops-declared/same-operation-in-both-branches.accept.json`, `litmus-packages/ops-declared/seventy-sums-of-one-variable.accept.json`, `litmus-packages/ops-declared/call-by-name.accept.json`, `litmus-packages/ops-declared/first-entry-is-the-value.reject.json` |
| `ops.declared.proof` | `litmus-packages/ops-declared/body-that-proves.accept.json`, `litmus-packages/ops-declared/false-fact.reject.json`, `litmus-packages/ops-declared/body-that-never-returns.reject.json`, `litmus-packages/ops-declared/operands-in-another-order.reject.json` |
| `ops.declared.scope` | `litmus-packages/ops-declared/quotient-by-a-variable.accept.json`, `litmus-packages/ops-declared/quotients-by-numerals.accept.json`, `litmus-packages/ops-declared/shift-by-a-variable.accept.json`, `litmus-packages/ops-declared/xor-gives-no-bound.reject.json` |
| `ops.result-facts` | `litmus-packages/ops-declared/quotient-by-a-variable.accept.json`, `litmus-packages/ops-declared/shift-by-a-variable.accept.json`, `litmus/ops-int/and-gives-no-more.reject.prvb` |
| `core.check.prim.gives` | `litmus-packages/ops-declared/body-that-proves.accept.json`, `litmus-packages/ops-declared/body-that-never-returns.reject.json`, `litmus-packages/ops-declared/operands-in-another-order.reject.json` |

`ops.declared`, `ops.declared.value`, `ops.declared.proof`, `ops.declared.scope` and
`core.check.prim.gives` are new. `ops.result-facts` and `core.check.prim` are revised as
[chapter 164](../../spec/164-proposed-declared-operators.md) says. `ops.by.prop`, which
lists what each operator owes, keeps its text.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. The typer keeps its operator nodes, and operators on other types go to the `std::ops` traits as before |
| Contracts, logic and proofs | One more fact after an unsigned `>>` by a variable. Chapter 6 no longer promises two facts that were never given. Operators inside contracts are logic, run nothing and give nothing, as today |
| Ownership and permissions | None |
| Erasure and runtime behavior | Dev builds run std's one-instruction methods without a call |
| Modules, compilation and caching | About 480 declarations more in foundation. With 330 of them an empty program takes under 1 ms longer and std's stored file grows by 1.8% |
| C interoperability | None |
| Floats (RFC 0060) | Its operations stay as they are, without `gives`. Its revision of `core.check.prim` names a sentence that this RFC replaces |
| Diagnostics | The errors for a missing proof keep their text, since the core still knows which operation it is |
| Trust model and Lean model | Nothing new is trusted. The checker, which is trusted, gets a check of the form of a body, about 40 lines, in Rust and in the Lean model |

## Alternatives

- **An ordinary call, whose result is known only by its `gives`.** It needs no rule of its
  own, and refuses the two programs above. It also makes `+` slower to check: 250 ms in place of 136.
- **Leave the facts in the elaborator, and make its proof cheaper.** For `&` that could
  reach the same speed. The facts would still be written in Rust, one case per
  operator.
- **Let the proof search know the bounds of `&`, `/` and `%`.** Decided against in RFC 0156, since it makes
  every search look for them.
- **A table of proofs in the compiler, in place of a body.** The core would check the same
  form. A new fact would again need a change in the compiler as well as in the template.
- **No exception for numerals.** It is simpler to state, and refuses programs that check today.

## Prior art

Lean declares `Nat.add` as an ordinary function, and its kernel computes it natively on
numerals. Rust has intrinsics without a body, and `impl Add for u32 { fn add(self, o: u32) -> u32 { self + o } }`,
where the `+` inside is the machine's: the bodies here read the same way.

## Unresolved questions

[The issue](../../issues/declared-operators.md) lists four choices for the owner, each with a
recommendation that this text follows. Not tried by anybody: the Lean model, conversions
(`as`), operators on `bool` and `char`, the check of a body's form, the theorem for the first entry, and
so also a call of a declaration by name, which the trial's own checker refuses.
