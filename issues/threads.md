# Native threads

- **Kind:** design
- **Status:** later

## Question

Native threads. Needs a way for a type to say it must stay on its thread; shared state between threads needs invariants (locks, atomics); `acquire` of a `static mut` needs an atomic flag

## Where

`spec/12-deferred.md`

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.
