# Compiler gaps found while building Heap, Box and Vec

- **Kind:** task
- **Status:** open
- **Rules:** `gen.trait.super`, `types.array`, `types.logical`

## Goal

Each program below is within the language as specified, or gets an error a
user can act on. None of them blocks `std`: each has a way around it that
`std` uses today.

## Required behavior

1. A trait's member can name an associated type of the trait it builds on.

   ```proverb
   trait Base { type Item: Logical; }
   trait Sub: Base { logic fn first(a: <Self as Base>::Item) -> Nat; }
   ```

   Today this is P0300. Written `Self::Item` it is P0203, "no declared
   trait application supplies the associated type", in a runtime member
   too. `Vec` and `Box` over other kinds of memory need this.

2. The size of an array whose length is a parameter.

   ```proverb
   fn g<const n: usize>() -> usize { size_of<[u8; n]>() }
   ```

   Today this is P0300.

3. An equation between units: `fn f() -> @(() === ()) { _ }`. Today this
   is P0300.

4. Equality at a type parameter that is logical is reflexive.

   ```proverb
   fn f<T: Logical>(a: &T) -> @(snap!(a) === snap!(a)) { _ }
   ```

   Today this is P0312, "cannot prove the function's guarantee".

5. An array that is too long is reported as such, at its type.
   `let a = [0u8; 5000000000];` passes the type checker and stops in
   lowering with P0900, "array length exceeds u32", which the message calls
   a compiler bug.

6. The fix that W0003 offers for a name in a struct pattern keeps the
   program correct. For an unused `b` in `let P { a, b } = p;` it offers
   `let P { a, _b } = p;`, which is P0205 twice. It should offer `b: _b`.

7. `std` implements `Clone` for its own types and the primitive ones.
   `x.clone()` on a `u32` or an `Option<u32>` is P0203 today, so
   `Iterator::cloned` cannot be called on anything from `std`.

## Out of scope

Automatic drop of a `Box` and `*b` on one, which wait for RFC 0049.

## How it is verified

The programs of items 1 to 4 and 7 check, and run where they have a body
to run. Items 5 and 6 have a diagnostics test each, and the program that
the fix of item 6 gives checks without errors.

## Log

### 2026-12-23, PR #463

Found while building `Heap`, `Box` and `Vec`. Each was tried again on that
branch's compiler at 9bec99e04. Item 7 was read off `std`, which is the
same on `main` there.
