# Check a `Closed` parameter of an implementation

- **Kind:** soundness
- **Status:** open
- **Blocks:** nothing known
- **Rules:** `gen.any.closed`

## What is accepted

```proverb
use std::marker::Closed;

struct W<T> { t: T }

trait Tr { fn go(&self) -> u32; }

impl<T: Closed> Tr for W<T> { fn go(&self) -> u32 { 1 } }

fn use_it<S: Tr>(s: &S) -> u32 { s.go() }

fn through<T>(t: T) -> u32 { let w = W { t }; use_it(&w) }

fn direct<T>(t: T) -> u32 { let w = W { t }; w.go() }
```

`through` is accepted, though its `T` is an open name: finding the
implementation of `Tr` for `W<T>` does not check that `T` is closed. `direct`
calls the method itself and ends in P0907, an internal error, since the core
checks the marks of the function that it calls (`core.any.witness`).

## Why it should not be

`gen.any.closed` says that `Closed` is checked where a declaration is
instantiated. An implementation is one. Neither the core nor its Lean model
records the mark for an implementation, only for its functions, so neither
checks the evidence for `W<T>: Tr`.

## Impact

A method of such an implementation may hide its `T` in a trait value, so
`through` can hide a type that mentions the lifetime of a borrow, which the
constructor refuses in `through` itself. No program is known that reads freed
memory so: a borrowed value is still read only with `Alive<k>`, which no code
has after the borrow ends.

## Log

### 2026-12-31

Found with the check that an implementation's method has the bounds its trait
declares, which covers the parameters of the method, `Closed` included.
