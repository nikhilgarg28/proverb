# A second name for places that an accessor yields together, and writes on some paths

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `values.alias`, `values.alias.exclusive`, `fn.accessor.one`, `core.check.join`

## Goal

`values.alias` lets `&mut t` be named again where `t` is an alias. Where `t`
names the tuple of places that a `&mut` accessor yields, the compiler
reports P0300:

```proverb
let t = &mut p.both_mut();
let u = &mut t;     // P0300: not supported yet
u.0 = 1;
```

Lending `&mut t` to a function works, and so does a second name where the
accessor borrows nothing by `&mut`, as in `let t = &p.both(); let u = &t;`.

Writing such a tuple on only one path, or in a loop that it was named
before, is P0300 too, with or without a second name:

```proverb
match &mut p.both_mut() { (x, y) => { x = 5; } }

let t = &mut p.both_mut();
if t.1 == 2 { t.0 = 5; }
```

Naming the parts works: `let (x, y) = &mut p.both_mut(); if y == 2 { x = 5; }`.

An accessor can't yield such a tuple as one of its own places either. The
parts need not be next to each other in memory, so no whole place is there to
yield. This is P0300 too:

```proverb
fn f(p: &mut Pair) -> &mut (u32, u32) { p.both_mut() }
fn g(p: &mut Pair) -> (t: &mut (u32, u32), n: u32) { (p.both_mut(), 1) }
```

## Required behavior

The two programs that write on some paths compile, and code after the join
knows of the places what it knows of two aliases written there. `f` and `g`
stay refused, with an error that says why.

`u` holds every component of `t` until its block ends. A use of `t` in the
meantime is a conflict (P0307), as it is for an alias of one place.

A name for such a tuple is the hold of the accessor call today, since Core
holds one whole place at a time. A second name needs one hold for each
component, and a name in the elaborator that stands for all of them: in
places, in the terms a proof reads, and where flows join. The same holds
repair the writes on some paths: a join lists whole places
(`core.check.join`), which each hold is and the open tuple isn't.

## Out of scope

New rules in Core.

## Verification

A source run that writes through `u` and reads `p` after both end, one
that writes a tuple in a branch, in a `match` and in a loop, and
refusals of a use of `t` while `u` is live.

## Log

### 2026-12-31, PR #1183

Found while fixing P0907 for `f(&p.both())`. The compiler reported P0307
for a first name too; it no longer does.

The writes on some paths were found in the review of that PR. They were
P0307 before it and P0907 in its first version.

### 2027-01-01, PR #753

An accessor that yields such a tuple as one place was P0907. It is P0300 now.
