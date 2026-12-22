# Prevent a compiler stack overflow on a wrapping decrement in an adapter

- **Kind:** task
- **Status:** open
- **Blocks:** using wrapping subtraction in the generic take implementation
- **Rules:** `gen.std.iter`

## Goal

A compiler invocation must either check the adapter or give a bounded
diagnostic. Identify the recursive path and add a regression test without
changing arithmetic semantics or increasing the default stack size.

## Reproduction and verification

In the std prototype, change the positive-counter branch of
`Take<I, A>::next` from `self.remaining - 1usize` to
`self.remaining.wrapping_sub(1usize)`. Keep the preceding zero test and
the following call to `self.source.next()`. Regenerate std, build the
driver and check the iterator example through Core. Reduce the failing
case in a separate fixture and verify compilation also terminates on an
invalid variant.

## Log

### 2026-12-20, developing PR #348

The prototype overflowed its stack even with RUST_MIN_STACK set to
33554432. Ordinary subtraction checked successfully after the zero test.
The failing phase and sensitivity to the surrounding std definitions
still need to be isolated.
