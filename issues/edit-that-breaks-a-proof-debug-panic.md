# A debug build stops when an edit makes a proof wrong

- **Kind:** task
- **Status:** open
- **Blocks:** debug builds of the daemon, and one `build_commands` test
- **Rules:** none

## Problem

Check a file with `proverb check`, then change the last line and check again
with the same daemon:

```proverb
struct Pair { x: u32, y: u32 }
logic fn same(a: Nat, b: Nat) -> Prop { a === b }
logic fn witness(a: Nat, b: Nat, h: @(a <= b)) -> @(a <= b) { h }
```

to

```proverb
logic fn witness(a: Nat, b: Nat, h: @(a <= b)) -> @(b <= a) { h }
```

A debug build panics with "an edit left another verdict"
(`elab/src/from_source.rs`). Release builds don't make this comparison, and
Core refuses the program there as it should.

Cause: the comparison elaborates the whole program again and expects the same
verdict from both. A whole elaboration admits the definitions itself, so it
sees the wrong proof. The path for an edit leaves that to Core, which runs
later, so it reports success here.

`build_commands`'
`chapter13_checks_the_implementation_of_a_derived_relation` fails for this
reason.

## Log

### 2026-12-31, found

Seen on `main` 7ba02f46c2, with and without a derive in the program. The
comparison should either count a definition that Core refuses as an error of
the edit too, or compare after Core has checked both.
