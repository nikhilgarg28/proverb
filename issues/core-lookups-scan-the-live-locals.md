# The core checker finds a local by scanning the live locals

- **Kind:** task
- **Status:** later

## Goal

A local or permission is found by name with a scan of the list of those now live. That is a few comparisons of integers when a function has tens of live locals. With thousands it dominates: on the generated program `wide`, where no local ever goes out of scope, the checker executes about 7,100 instructions a statement against about 1,700 on `long`, the same functions with scopes.

Find a local in constant time.

## What stands in the way

The model's rules are written over ordered lists: where branches meet, the two lists of locals are compared position by position, a name may occur twice after the arms of a `case` bind it, and `end` removes from the middle. An index from name to position has to give the answers those lists give.

## Verification

`cargo xtask diff-core`, and the instruction count of `wide` in the compile-time log.

## Log

### 2026-11-30, the core checker rewrite

Recorded with the first measurement of `wide`.
