# A bound isn't found through a parameter that an equality fixes

- **Kind:** task
- **Status:** open
- **Rules:** `gen.assoc`, `gen.impl.conditional`

## Goal

In generic code, an implementation applies whose type parameter is fixed by an
equality, also when that parameter has a bound of its own:

```proverb
trait De { type Target; }
trait Or { fn cmp(&self) -> u32; }
struct Pin<P> { p: P }
fn rs<S: Or>(_me: &S) -> u32 { 3 }
impl<P: De<Target = T>, T: Or> Or for Pin<P> {
    fn cmp(&self) -> u32 { 7 }
}
fn other<P: De<Target = T>, T: Or>(x: &Pin<P>) -> u32 { rs<Pin<P>>(&x) }
```

`other` gets P0225, "`Pin<P>` does not satisfy `Or` required by `rs`". Without
`T: Or` on the implementation it is accepted, and so is a call of `rs` with a
`Pin` of a known type. Rust accepts all of it.

Until then the Rust bridge leaves out implementations of this kind for traits
with methods, such as `Ord` for `Pin<P>`.

## Verification

The program above is accepted and runs, and the bridge prints `Ord` for `Pin`.

## Log

- 2027-01-01: found while building the chains of rayon's iterators.
