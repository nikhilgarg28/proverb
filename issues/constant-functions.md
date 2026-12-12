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

### 2026-12-11, RFC 0058

[RFC 0058](../design/rfcs/0058-const-parameters.md) proposes an answer to
the first half: a constant expression may call any function that needs
no permission but `Abort`, with no marker on the function (the owner's
decision C1 in [const-parameters](const-parameters.md)). That does not
by itself allow the two designs that wait here. `Slot<T>` and `Once<T>`
as the type of a static also depend on what types a static may have,
which that RFC leaves to `static.class` and RFC 0052. The second half,
one function serving as a runtime helper and as a logic function, is not
part of that RFC and stays open here.
