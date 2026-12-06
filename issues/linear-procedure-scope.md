# What `linear` assumes and where it stops

- **Kind:** decision
- **Status:** open
- **Blocks:** proved arithmetic in the core checker
- **Rules:** `logic.hole.linear`, `logic.hole`

## Question

`logic.hole.linear` says `linear` decides linear arithmetic over `Int` and `Nat`. The core model and the compiler's core checker now have a procedure for it, and four choices in it are the owner's. Each is made the cautious way; none accepts anything false.

## 1. No atom is taken to be at least zero

A term of the core carries no type where the search sees it, so the procedure cannot tell a `Nat` from an `Int`. It assumes nothing about sign.

```
prove(a <= a + b);        // not proved: b may be below zero for all it knows
```

- **A.** Leave it. Proved arithmetic states the range of every runtime value as a fact (`0 <= x`, `x < pow2(32)`), and those facts are what `linear` uses.
- **B.** Give the search the type of each variable, and have `linear` assume `0 <= x` for a `Nat`.

Recommended: A now. B is the right end state for logical variables a contract declares as `Nat`, and needs types in the core's terms, which is a change to the core's syntax.

## 2. A difference is an atom with a case distinction

`sub a b` is `a - b` on the integers, and on the naturals only where `b <= a`. The procedure assumes: `b <= a` and the difference is `a - b`, or `a < b` and the difference is at most zero. Both readings satisfy that.

```
needs(@(b <= a))  prove((a - b) + b == a);     // proved
                  prove((a - b) + b == a);     // not proved
needs(@(0 < a - b)) prove(b < a);              // proved
```

- **A.** Keep it.
- **B.** Read `sub` as exact wherever it is the result of a runtime subtraction, which cannot have gone below zero. That needs the checker to state `b <= a` as a fact after the operation; then A already gives exactness, with no second reading.

Recommended: A, and the fact after a runtime subtraction when arithmetic is proved in the core.

## 3. A case distinction is used only when one side is ruled out

An inequality `x != y`, and each difference, is two cases. The procedure does not try combinations. It asks of each distinction whether one side is impossible given everything else; if so it assumes the other and asks again of the rest.

```
needs(@(0 <= a), @(a < 3), @(a != 0), @(a != 2))  prove(a == 1);    // proved: one value at a time
```

Not proved: a goal true in each of four combinations of two distinctions, where neither distinction has an impossible side taken alone.

- **A.** Keep it. Work grows with the square of the number of distinctions.
- **B.** Search the combinations up to a limit. Complete below the limit; work doubles with each distinction.

Recommended: A until an example needs B.

## 4. Fixed limits, and what the rule says

The rule says "decides". The procedure gives up, answering "not proved", past any of: a constant or coefficient above 2^62 in size; 256 inequalities before or after an atom is eliminated; 16 case distinctions. Elimination with rounding also misses some contradictions that exist only over the integers. A limit means a fact added to a function can make a goal in it stop being proved.

- **A.** Keep limits, and change the rule's text to say the procedure is sound and not complete, with the limits stated in the specification so that every implementation has the same ones.
- **B.** Make it a decision procedure: arbitrary precision, and the Omega test in place of elimination with rounding. No limit on numbers; the cost is unbounded in the worst case and the procedure is several times the code, written twice.

Recommended: A. What the model and the compiler must agree on is then a short list of numbers.

2^62 is too small to state the range of a `u64`. That is raised when 64-bit arithmetic is proved, together with [core-naturals-are-64-bits](core-naturals-are-64-bits.md).

## Log

### 2026-12-02, the pull request that adds `linear` to the core search
Raised with the implementation. All four are implemented as option A.

### 2026-12-05, RFC 0014

[RFC 0014](../design/rfcs/0014-compile-time-language.md) proposes moving the
search out of the core into the elaborator, where the types of atoms are
known. With that, it recommends B for choice 1, an exact natural subtraction
for choice 2, and B for choice 3, and replaces choice 4 with simplex and
branch-and-bound within a deterministic budget of steps that does not count
the size of numbers. Its decisions are in
[compile-time-language](compile-time-language.md).
