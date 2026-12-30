# A value moved before only some of a loop's exits is refused

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #951 and PR #1004 resolved the language question. [PR #1030](https://github.com/nikhilgarg28/proverb/pull/1030) implements it.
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

### 2026-12-29, PR #1004

The shared Lean model accepts the same split when both arms explicitly
break. The compiler rejects it with P0305.

```proverb
struct R { n: u32 }
impl Drop for R { fn drop(&mut self) {} }
fn consume(r: R) {}
fn f(c: bool, r: R) {
    loop { if c { consume(r); break; } else { break; } }
}
```

There are two readings to resolve. The ordinary join rule may cover any
meeting of paths, including breaks, so the second arm drops its whole
value. A stricter reading could require equal incoming states at loop
exits, which would make the compiler's rejection intentional. The review
recommends the ordinary join reading. Chapter 13 excludes partially moved
shapes at loop exits, and the example uses only whole and moved states.
The model continues to accept it while this is open.

### 2026-12-29, owner decision on PR #1004

The owner confirmed the ordinary join rule for loop exits. The whole
value is dropped before its break and becomes unavailable after the loop.
This closes the language question. Fixing the compiler rejection is a
separate implementation change.

The wording and decision-register entry are in [PR #951](https://github.com/nikhilgarg28/proverb/pull/951).
