# A second name for places that an accessor yields together

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `values.alias`, `values.alias.exclusive`, `fn.accessor.one`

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

## Required behavior

`u` holds every component of `t` until its block ends. A use of `t` in the
meantime is a conflict (P0307), as it is for an alias of one place.

A name for such a tuple is the hold of the accessor call today, since Core
holds one whole place at a time. A second name needs one hold for each
component, and a name in the elaborator that stands for all of them: in
places, in the terms a proof reads, and where flows join.

## Out of scope

New rules in Core.

## Verification

A source run that writes through `u` and reads `p` after both end, and
refusals of a use of `t` while `u` is live.

## Log

### 2026-12-31, the PR that lends such a tuple as one place

Found while fixing P0907 for `f(&p.both())`. The compiler reported P0307
for a first name too; it no longer does.
