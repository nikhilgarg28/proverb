# Functions callable in a constant

- **Kind:** decision
- **Status:** open

## Question

Functions callable in a constant, and whether one function can serve as both a runtime helper and a logic function. Two designs wait on it: `static mut` becoming a library cell `Slot<T>`, and the set-once cell `Once<T>` (`static.mut.model`)

## Where

[design/compile-time.md](../design/compile-time.md)

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2027-01-01, project thread on functions in constants

[RFC 0243](../design/rfcs/0243-const-fn.md) proposes `const fn` as in Rust. Nikhil agreed to the keyword, and to trusting the
compiler's run of such a function for statics. The RFC leaves out a second reading of the function as a logic function.

Open for Nikhil:

1. Is RFC 0243 accepted?
2. Should the starting values of the draft RFC 0241 (`static NEXT: Atomic<u64> = 0;`) be skipped, so that such statics are first built with
   `Atomic::new(0)`? Recommended: yes, since the first step of the build is all that they wait for.
