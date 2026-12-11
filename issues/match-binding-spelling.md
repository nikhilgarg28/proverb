# How a match pattern binds a value while testing it

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0029 (`ops.pat.bind`), on the owner's decision of 2026-12-09
- **Blocks:** binding a whole value inside a pattern (Rust's `n @ 1..=12`); nothing else in the end-to-end subset
- **Rules:** `logic.prop.build`, `logic.prop.match`

## Question

Rust writes `n @ 1..=12 => ..` to test a value against a pattern and bind
it. In Proverb `@` already belongs to proofs: `Among::At(0) @ _` builds a
proof of a declared proposition from witnesses and a proof of the arm's
condition (`logic.prop.build`), and `let Among::At(i) @ here = found;`
takes one apart (`logic.prop.match`). A pattern `n @ 1..=12` would parse as
the start of that form, and the current parser reports "expected a name for
the proof". The owner chose (2026-12-09) to put every other match form in
the end-to-end subset and to leave this one until its spelling is decided.

Programs that need it:

```
match age {
    n @ 13..=19 => teen(n),      // n is age, and 13 <= n && n <= 19 is known
    _ => other(),
}

match msg {
    Msg::Move(p @ Point { x: 0, .. }) => on_axis(p),
    _ => (),
}
```

Options, to be weighed in an RFC:

| # | Spelling | Notes |
|---|---|---|
| a | `pattern as n` | Reads left to right; `as` is already a keyword (casts, renaming imports), and a pattern is never cast |
| b | `n: pattern` | Short; clashes with typed bindings in `let n: T` and with struct field patterns `Point { x: 0 }` |
| c | `n @ pattern` with proofs moved to another spelling | Matches Rust; renames an accepted form (`logic.prop.build`) and every example using it |
| d | `n = pattern` | Unambiguous in a pattern, but reads as assignment |
| e | No binding form: bind the whole scrutinee once, as `match x { 13..=19 => teen(x) }` already allows | Covers the top level only; a nested part still needs a name |

Whatever the spelling, the binding has the pattern's facts: in the first
program the arm knows `13 <= n && n <= 19`.

## Log

### 2026-12-09

Raised when the owner asked which Rust match forms the subset should
support. All others go in the subset; this one waits on its spelling.

### 2026-12-09, decided

The owner chose Rust's `n @ pattern` (option c without renaming the
proof form). The two uses of `@` in patterns differ by what stands before
it: a new name binds the value, a constructor of a proposition names its
proof. `x @ y` with two new names is an error. No existing source puts a
bare new name before `@`, so nothing changes meaning. RFC 0029 states it
as `ops.pat.bind`, with `rest @ ..` in slices.
