# Choices type checking made where the specification is silent

- **Kind:** decision
- **Status:** open
- **Rules:** `ops.int.bits`, `ops.int.convert`, `mod.vis.default`, `values.place`, `values.local`

## Question

Type checking checks the runtime code of each body. Where the
specification does not say, it chose.
[compiler/crates/types/TYPES.md](../compiler/crates/types/TYPES.md) lists
thirteen choices. These are the ones most likely to matter:

1. **A number that nothing fixes is an error.** `let n = 5;` with no later
   use that gives `n` a type is rejected, P0208. Rust takes `i32` for an
   integer and `f64` for a float. Taking none keeps every width a choice
   the program writes down; the cost is a suffix or an annotation now and
   then.
2. **What `==` and `<` are defined on.** Equality: the primitive types,
   `Ptr`, tuples, `Option` and `Result` whose parts have it, and a type of
   the program that implements `PartialEq` or `Eq`. Ordering: numbers,
   `char`, tuples whose parts have it, and a type that implements
   `PartialOrd` or `Ord`. `gen.std` says `a == b` calls `PartialEq::eq`;
   until the library declares which standard types implement it, this is
   the list.
3. **Bit operators and shifts.** `&`, `|` and `^` are taken on integers
   only, as `ops.int.bits` says, so `flag & other` on `bool` is rejected
   where Rust accepts it. A shift amount must have the type of the value
   shifted; Rust takes any integer.
4. **`let x;` with no value.** The specification has no such form, and
   `litmus/ops-using/using-key-escapes.reject.prvb` uses it. The checker
   lets such a local be assigned without `mut`. Is the form part of the
   language?
5. **How visible a method is with no keyword.** As any declaration: its
   file alone (`mod.vis.default`). Name resolution left this open (its
   choice 9, in [resolution-choices](resolution-choices.md)).
6. **A call as a place.** A call is a place when the function returns by
   `&` or `&mut`, so `first_mut(&mut v) = 7` is accepted and `get() = 3`
   is not.

## Options

For each: confirm the choice, or say otherwise and the checker changes
with a test that fails today.

## Log

### 2026-11-30, type checking

Raised with the type checker, which had to choose.
