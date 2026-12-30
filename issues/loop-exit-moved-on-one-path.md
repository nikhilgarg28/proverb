# A value moved before only some of a loop's exits is refused

- **Kind:** task
- **Status:** closed
- **Closed by:** [PR #1030](https://github.com/nikhilgarg28/proverb/pull/1030), which adds the drop at each exit that kept the local.
- **Blocks:** none
- **Rules:** `values.open.join`, `core.check.loop`

## Goal

Where the exits of a loop meet, treat an owned local that some of them have
moved as the end of an `if` does.

`values.open.join` holds "where control-flow paths meet": an owned,
unborrowed local that is not plain may be whole on some paths and moved-out
on others, each path that has it whole drops it at its end, and it is
unavailable afterwards. The compiler does so after an `if` and a `match`.
At a loop's exits it reports P0305 instead:

```
struct L { n: u32 }
impl Drop for L { fn drop(&mut self) {} }
fn eat(_l: L) {}
fn f(c: bool, l: L) {
    loop {
        if c { eat(l); break; }
        break;                      // P0305: the paths disagree
    }
}
```

## Required behavior

The program is accepted, and `l` is dropped at the second `break`. A use of
`l` after the loop is rejected. A linear local whole on one path and moved
on another is still an error.

## Out of scope

The state at the top of a loop, which every path back must agree with.
Whether a loop's exit may also take a partly moved shape, which
`core.check.join` says it does not.

## Verification

Litmus cases for the three programs above, and a run test that counts the
drops.

## Log

### 2026-12-24, the review of RFC 0097

Found by comparing the end of a labeled block with the exits of a loop. It
does not depend on labels.
