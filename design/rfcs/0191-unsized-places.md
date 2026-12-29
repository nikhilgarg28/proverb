# RFC 0191: Explicit unsized place parameters

- **Status:** accepted
- **Issue:** issues/borrowed-trait-arguments.md
- **Supersedes:** none

## Summary

The [owner decision](../decisions/explicit-unsized-places.md) extends the
borrow-only rule to generic declarations. Use `?Sized` for a parameter
that can denote a slice or text. Ordinary parameters remain sized.

## Motivation

```proverb
trait Trade {
    fn trade(&mut self, other: &mut Self) {
        let old = self; self = other; other = old;
    }
}
impl Trade for [u32] {}
```

The body assumes it can exchange whole values. A two-element slice and
a one-element slice have the same type but different extents. Exchanging
their descriptors inside a loan contradicts the fixed extent used by the
caller in RFC 0176. A postcondition equating the new first snapshot to
the old second one would prove that two equals one.

## Design

Reject the implementation above. Adding `trait Trade: ?Sized` instead
rejects the move in the body. A reader can use the following declarations.

```proverb
trait View<Q: ?Sized + ?Discard>: ?Sized {
    type Target: ?Sized + ?Discard;
    fn read(&self) -> &Q;
}
fn observe<T: ?Sized + ?Discard>(x: &T) -> bool { true }
```

Check arguments at every instantiation, including an implementation and
a function address. Check the body with only the capabilities of its
declaration. A caller that only sees `RefMut<k, Q>` or `B: BorrowMut<Q>`
still owes the bound on `Q`. An abstract projection has the guarantee
of its declaration until it reduces. This change gives no new way to
consume a slice, resize a loan or construct a dynamically sized value.

## Rules

| Rule | Examples |
|---|---|
| `types.param.type` | `litmus/gen-trait/unsized-view.accept.prvb`, `litmus/gen-trait/unsized-view.reject.prvb` |
| `core.ctx.unsized` | `litmus/gen-trait/unsized-view.accept.prvb`, `litmus/gen-trait/unsized-view.reject.prvb` |
| `types.static` | `litmus/gen-trait/unsized-view.accept.prvb`, `litmus/gen-trait/unsized-view.reject.prvb` |
| `types.static.form` | `litmus/types-static/form-nested.accept.prvb`, `litmus/types-static/form-local-array.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Apply the same default to `Self`, arguments and associated types. Relax each explicitly. |
| Contracts, logic and proofs | Models and snapshots remain observable through a borrow. Fixed extent continues to hold. |
| Ownership and permissions | `?Discard` controls disposal independently. |
| Erasure and runtime behavior | Preserve existing slice and text descriptors. There is no new run-time check. |
| Modules, compilation and caching | Carry the flag in the checked interface. A body edit cannot change a caller's obligations. |
| C interoperability | No new by-value ABI for slices or text. |
| Diagnostics | P0263 at an unsatisfied size requirement. |
| Trust model and Lean model | Check the same instantiations and whole-value operations in Lean and Core. No new primitive. |

## Alternatives

A syntactic check of the visible parameter types misses a helper called
through a handle. Inferring from all bodies makes a public interface
depend on implementation details. Refusing all generic borrows also
loses readers that work uniformly on borrowed arrays and slices.

## Prior art

[Rust's Sized bound](https://doc.rust-lang.org/reference/special-types-and-traits.html#sized)
is implicit on ordinary parameters and associated types. Proverb also
uses it for `Self`, so existing defaults can assume a sized receiver.

## Unresolved questions

None for this decision. Verify the generic reader, the rejected exchange,
the original contradiction, projections, bounds and sized array controls
in the build PR. The design examples specify outcomes.
