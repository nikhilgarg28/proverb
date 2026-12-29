# Opening a logical call with implicit premises

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #973
- **Rules:** `logic.unfold.scope`, `elab.hole`

## Reproduction

```proverb
logic fn choose(i: Nat, j: Nat) -> Nat needs(@(i <= j)) { i }
logic fn open_it(i: Nat, j: Nat, h: @(i <= j)) -> @(choose(i, j) === i) {
    let _eq = prove!(choose(i, j) === unfold!(choose(i, j)));
    _
}
```

The two occurrences of the call ask for the same fact. Both must keep
their obligation. The opening must still be specific to the arguments
and the chosen body.

## Log

### 2026-12-29, PR #973

The interval width proof in #996 exposed P0312 on this equation even
with the premise in scope. Opening the declaration with a strategy
worked. Each occurrence had a fresh number for the implicit proof.
The equation matcher now compares the goals of plain implicit proof
slots. Explicit proof arguments and strategy requests keep their
ordinary comparison. The kernel checks the resulting equation.

The driver test fails on the original compiler. With the change it
checks the equation, rejects a weaker premise, a different call and
a different definition, then checks the restored source in the same
incremental cache.
