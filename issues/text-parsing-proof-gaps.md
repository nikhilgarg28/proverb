# What the proofs of `std::num` and `std::ascii` had to work around

- **Kind:** task
- **Status:** open
- **Rules:** `logic.hole.store`, `types.logical.model`

## Goal

Each program below checks, or is refused with a message about the program.
The library then drops the detour named with it.

## Internal errors

Both are valid programs that the checker of Core refuses (P0907).

```
logic fn over(b: Nat, lo: Nat) -> Nat { if decide!(lo <= b) { b - lo } else { 0 } }
logic fn whole(v: Option<Nat>) -> Option<Int> { match v { Some(n) => Some(n), None => None } }
```

The first checks with the other branch first
(`if decide!(b < lo) { 0 } else { b - lo }`), but then `unfold!` of it is
refused (P0300), since its body has a proof to find. So `digit_value` says
`b % 48` for `b - 48`, and `uppercase` does the like. The second checks as
`Some(widen(n))`, which `std::num::plus` uses.

## Facts that a direct `match` on a call loses

```
enum Half<T> { Low(T), High(T) }
fn split(x: u8) -> (r: Result<Half<u8>, u8>)
    gives(@(match r { Ok(Half::Low(v)) => v <= 7, Ok(Half::High(_)) => true, Err(_) => true }))
{
    if x > 7 { return Err(x); }
    Ok(Half::Low(x))
}
fn f(x: u8) {
    match split(x) {
        Ok(Half::Low(v)) => { let _low: @(v <= 7) = _; }   // P0312
        Ok(Half::High(_)) => {}
        Err(_) => {}
    }
}
```

With `Option` in place of `Result` it checks. So does
`let r = split(x); match r { .. }`. The same happens in a loop:
the arm of a direct match cannot update the loop's proofs.

```
fn next(a: u8) -> (r: Option<u8>) gives(@(match r { Some(v) => 1 <= v, None => true })) {
    if a == 0 { None } else { Some(a) }
}
fn f(n: usize) {
    let mut a = 1u8;
    let mut i = 0usize;
    let mut le: @(i <= n) = _;
    let mut p: @(1 <= a) = _;
    while i < n {                                            // P0312
        match next(a) {
            None => return,
            Some(v) => { a = v; i += 1; le = _; p = _; }
        }
    }
}
```

`let v = match next(a) { Some(v) => v, None => return };` with the updates
after it checks.

## Contracts that cannot be written

- **A payload with a proof field.** `match r { Some(s) => s.value === v, .. }`
  is refused (P0300) when `s` is `struct Small { value: u8, small: @(value < 8) }`.
  So `NonZero::new`, `NonZero::from_ascii` and `ascii::Char::from_u8`
  state nothing about the value they return.
- **A model that is a field's model.** `logic fn model(s: Snap<Self>) -> Nat { s.value }`
  is refused (P0200): a `Snap<u8>` is not read as its `Nat`. With it,
  `NonZero<T>` could have the number as its model.

## A generic `NonZero<T>`

`std::num::NonZero<T>` says "not zero" as `!(value === T::zero_value())`,
where `zero_value` is a logic function of the trait `Zeroable`. What still
gets in the way:

- **A comparison does not prove it.** `linear` takes `u32::zero_value()` for
  an unknown number, so the call below is refused (P0312).
  `let _h: @(!(x === 0)) = _;` before it is enough. Reading a constant as its
  number and reducing a function applied to its argument, both in `normal`
  of `linear.rs`, did not make it check, so the cause is not fully known.

  ```
  fn f(x: u32) -> NonZero<u32> needs(@(3 < x)) { NonZero<u32>::from_nonzero(x) }
  ```

- **A user's zero is hidden.** Outside `std` the body of `zero_value` is not
  visible to callers, so for a user's own type `from_nonzero` needs a proof
  about `T::zero_value()` itself. RFC 0063 (`open logic fn`) is for this.
- **A trait's signature cannot name an impl's logic function.** This valid
  trait is refused by the checker of Core (P0907).

  ```
  trait Zero: Model { logic fn zero_value() -> ModelOf<Self>; }
  impl Zero for u32 { logic fn zero_value() -> Nat { 0 } }
  trait Bridge { logic fn is_nil() -> @(<u32 as Zero>::zero_value() === 0); }
  ```

- **A `spec` cannot split a type's methods over two impls with different
  bounds.** The second impl's methods are refused as not completed (P0127).
  `from_ascii` puts its bound in a `where` clause of its own.
- **A user's trait can make a name in `std` ambiguous.** With `std` checked
  from source, the trait `Zero` above on `u32` made `Self::zero_value()` in
  `std::prim` refused (P0219, two methods of the name), though that module
  does not import `Zero`. `std::prim` writes `<Self as Zeroable>::zero_value()`.

## Smaller detours

- In a program, but not in `std`, a closure that is a proof and is the whole
  initializer of a `let` is asked for a capture list (P0209) when it uses a
  runtime local. In braces, or as an argument, it checks.
- A slice cannot be passed as the `List<Nat>` parameter of a logic function
  (P0200), though a proposition may name it there. The lemmas take the list
  from the type of a proof argument.
- In a contract, `f(s) === v` is accepted for a slice `v` and a logic
  function `f` that returns `List<Nat>`, and `v === f(s)` is refused (P0200).
- An `if` in a `match` arm of a recursive logic function is not reduced
  after `unfold!`, so the lemma below is refused (P0312). `trimmed_start`
  calls the function `either` instead.

```
logic fn skip(text: List<Nat>) -> List<Nat> {
    match text {
        List::Nil => List::Nil,
        List::Cons(b, rest) => if decide!(b === 32) { skip(rest) } else { List::Cons(b, rest) },
    }
}
logic fn one(b: Nat, rest: List<Nat>, w: @(b === 32)) -> @(skip(List::Cons(b, rest)) === skip(rest)) {
    rewrite skip(List::Cons(b, rest)) => unfold!(skip(List::Cons(b, rest)));
    if decide!(b === 32) { _ } else { unreachable(_) }
}
```

## Log

### 2026-12-23, building `std::num` and `std::ascii`

Found while porting PR 360 to the slice and array stack. Every program here
was run with the compiler of that stack at 16cdb25.

### 2026-12-23, one `NonZero<T>` for the twelve types

Its programs were run with the compiler of the stack at 9961ba0b.
