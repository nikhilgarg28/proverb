# Trait method calls make the core check grow with callers times methods

- **Kind:** task
- **Status:** open
- **Rules:** `mod.check`

## Goal

The core check of a function that calls trait methods costs about what it
costs when the same methods are inherent.

## What happens now

`spikes/name-lookup-costs/` puts 10 traits of 5 methods on one struct and
calls them from 1,000 functions (5,000 calls). The core check takes 728 ms;
with the same methods inherent, 22 ms. At 50 traits of 40 methods and
2,000 calling functions it takes 43.8 s. The cost grows with the calling
functions times the trait methods of the type, whether the calls are
written `s.m(..)` or `Tr::m(&s, ..)`.

Callgrind on a smaller package: `generics::prepare::prepare` is 54% of the
check, almost all in `Builder::signature`, called about 100 times for each
function prepared, and in dropping the cloned declarations; `CheckMemo::plan`
is 18%, mostly blake3 over those signatures.

## Required behavior

Each function prepares and hashes only the members it calls. The spike's
`trait` kind costs within twice `inherent` in the core check.

## Out of scope

Type checking's method lookup ([method-lookup-index](method-lookup-index.md)).

## How it is verified

The spike's figures before and after; `cargo xtask bench-gate` with a
program of trait calls added to the core checker's set.

## Log

### 2026-12-05, RFC 0014

Found while measuring name lookup for RFC 0014.
