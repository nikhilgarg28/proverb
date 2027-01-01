# Describe the optional content of a listed place at a join

- **Kind:** design
- **Status:** open
- **Blocks:** A complete description of join checking in chapter 13
- **Rules:** `core.check.join`, `logic.facts.exits`

## Scope

```proverb
struct N { x: u32, y: u32 }

fn b(n: N, c: bool, v: u32) {
    let mut n = n;
    if c { n.x = v; } else { n.x = v; }
    prove!(n.x === v);
}
```

Both paths leave the same outer value `v` in `n.x`. Core can give the
listed variable for `n.x` a definition. Chapter 13 describes the variable
and the other parameters but omits this optional value. Document its
scope and type at the join, the agreement check at every jump, and how
the definition is available in the continuation.

## Log

### 2026-12-31, PR #1204

Raised while checking shared assignments against the Lean Core rules.
