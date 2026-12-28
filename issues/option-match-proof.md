# Check an option match in a proof block with an explicit goal

- **Kind:** task
- **Status:** open
- **Blocks:** direct reasoning about a successful allocation result
- **Rules:** `logic.match.refine`, `logic.prove`

## Reproducer

P0300 reports an unsupported proposition shape for the proof match.
A runtime `let Some` with a proof of impossibility in the other arm works.

```proverb
fn result(r: Option<usize>) needs(@(r === Some(0))) {
    prove!(r === Some(0)) by {
        match r {
            Some(_) => _,
            None => std::ops::unreachable(_),
        }
    };
}
```

## Done when

Check the selected constructor against the stated goal in both arms.
Dropping the equality precondition must fail. Keep proof elimination
separate from runtime computation.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.
