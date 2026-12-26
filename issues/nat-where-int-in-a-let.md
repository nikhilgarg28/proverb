# A `Nat` in a `let` or a branch of type `Int` breaks the checker

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `logic.int`, `types.logical`

## Goal

A `Nat` stands wherever logical code expects an `Int`, and elaboration writes the conversion there.

## Required behavior

Elaboration writes it for an argument, an element, an operand and a function's result. It leaves it
out in two places, and Core then refuses the program with P0907, which reads as a bug in the
compiler:

```proverb
pub logic fn first(n: Nat) -> Int {
    let i: Int = n;
    i
}

pub logic fn second(n: Nat, c: bool) -> Int {
    if c {
        n
    } else {
        5
    }
}
```

Both are to be accepted. One place that decides it for every expected type is better than a third
and a fourth case: the type checker knows each spot, and `K::ToInt` of the typed tree already says
the conversion for some of them.

## Log

- 2026-12-26: found while writing `foundation::arch::signed`, which subtracts instead.
