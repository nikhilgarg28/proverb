# Whether `rewrite` is still needed once strategies exist

- **Kind:** decision
- **Status:** later
- **Blocks:** nothing now; a later RFC that removes `rewrite` from the language
- **Rules:** `logic.rewrite`, `logic.rewrite.compare`, `logic.unfold.open`

## Question

[RFC 0101](../design/rfcs/0101-proof-strategies.md) gives steps that open a
definition and replace equals in a goal. `rewrite` does the same as a statement, for
the rest of its block. Does the language need both?

| Today | With strategies |
|---|---|
| `rewrite a => b by h; _`, on a goal | `prove!(_) by \|g: Goal\| g.substitute().check()` |
| `rewrite f(x) => unfold!(f(x)); _`, on a goal | `prove!(_) by \|g: Goal\| g.open(names!(f)).check()` |
| the same, on a fact | `g.learn(names!(f))` |
| a value of type `Turn<n>` used as `Turn<m>` | `t by h` (`logic.transport`) |

What would be lost is the reach of one `rewrite`: it covers every proof to the end
of its block, those of `a + b` and of what a function returns among them. Without
it, the programmer states the fact once and `_` uses it:

```
let ok: @(a < 32) = prove!(_) by |g: Goal| g.learn(names!(small)).check();
v[a]
```

| # | Question | Options |
|---|---|---|
| W1 | Does `rewrite` go? | (a) yes, if converted proofs come out as short and check as fast; (b) no |
| W2 | What becomes of `unfold!`? | (a) it stays only in signatures, where it states a definition's body and nothing is proved, and proofs open definitions by strategies; (b) it stays as it is, usable anywhere. **The owner chose (b)** |

## The plan

1. Build RFC 0101, once it is accepted.
2. Convert the proofs of the heap and of `Vec`, which use `rewrite` most, and compare
   their length and the time to check them.
3. If they are as short and as fast, a small RFC removes the word. If not, the
   proofs that got worse show what `rewrite` is still for.

Nothing changes for existing code until then.

## Log

### 2026-12-23, project thread "Brainstorm compiler verification"

The owner asked: "Do we still need rewrite as language word vs proof search
strategy?" The plan above was the answer, and the owner said "Yes please do" to
recording it. W1 is answered by step 2.

A small example of each row of the first table was tried, on trial builds or on
today's compiler, and works. No proof of std has been converted. std on `main` has
199 rewrites. In 141 of them only one expression follows. The heap and `Vec`
branches have about 1,150 more. `logic.rewrite.compare` says that a rewrite also
changes how types compare, but today's compiler refuses `Turn<n>` for `Turn<m>`
under one.

The owner then asked whether `unfold!` goes too, which is W2. std on `main` writes
`unfold!` in 898 places: 658 inside a proof, 228 of those in a `rewrite`, and 240 in a
signature, as in `gives(@(unfold!(Self::step(self, item, final!(self)))))`. A
strategy cannot replace the last kind, since callers may not open `step`
themselves. W2 (a) was recommended. The owner chose (b): "Unfold makes sense though
once it's in the language we should permit its usage anywhere not just
signatures". `unfold!(f(x))` is a term for the body of `f`, and a term may be written
wherever a term may.
