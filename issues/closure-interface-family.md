# Whether closures need an `Fn` / `FnMut` / `FnOnce` family

- **Kind:** decision
- **Status:** open
- **Rules:** `fn.closure.type`, `fn.closure.move`, `fn.closure.move.interface`

## Question

Rust types a closure by three interfaces that say how it may be called:
by `&self`, by `&mut self`, or once by value. Proverb has no such family.
A closure that does not escape has a closure type, `|A, &B| -> R`
(`fn.closure.type`), and a `move` closure implements whichever one-method
interface is expected of it (`fn.closure.move.interface`).

Does Proverb need the family, or something that does its work?

Options: keep what there is; add the three interfaces to the library and
have closures implement them; add one interface with the receiver's mode
as the only difference.

What the answer must weigh: whether generic code can today say "called
many times", "called while changing its captures" and "called once", and
what a closure that consumes a capture when called is given as its type.

## Log

### 2026-12-02, noted by the owner

Raised while listing where Proverb departs from Rust for constructs with a
close Rust analog. The owner asked for a note to discuss and decide it.
Nothing is decided.
