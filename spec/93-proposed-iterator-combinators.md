# 93. Proposed iterator combinators

[Draft RFC 0093](../design/rfcs/0093-iterator-combinators.md) extends
[std::iter](../std/iter/iter.prvb). These declarations are proposed
library signatures. Bodies and the existing iterator members are omitted.
`Item` and `Needs` in the method tables mean `Self::Item` and `Self::Needs`.
All fifteen defaults below carry the additional method bound
`where Self: Discard`, combined with any written bounds. Ordinary
unmarked type parameters require Discard. This leaves `next` available
to linear iterators without granting permission to abandon them.
Use [direct captures](91-proposed-direct-captures.md) for runtime literals.

## By-value conversion

r[std.iter.into]
Rename the by-value trait in `gen.std.iter` to `std::iter::IntoIterator`.
The prelude name `IntoIterator` and `std::IntoIterator` denote that same
trait. Its associated type and method are unchanged. An `Iterator` bound
alone supplies no `IntoIterator` implementation. A by-value loop steps
an iterator directly and otherwise calls `into_iter` once under
`ops.for.consume`. The rules for places and borrowed heads are unchanged.

## Building an iterator

r[std.iter.adapter]
The following are public default methods of `Iterator`. Each consumes
its receiver and stores its arguments in an ordinary public adapter type
with private fields. Construction evaluates the operands once in source
order and performs no step or callback invocation. Even `take(0)`
acquires its inputs. The right operand of `zip` and `chain` is already
an iterator. A caller may explicitly call `into_iter()` on a collection.

```
fn map<F: Mapper<Item>>(self, f: F) -> Map<Self, F>
fn filter<F: Predicate<Item>>(self, f: F) -> Filter<Self, F>
fn filter_map<B, F: Mapper<Item, Output = Option<B>>>(self, f: F) -> FilterMap<Self, F, B>
fn take(self, n: usize) -> Take<Self>
fn zip<J: Iterator>(self, other: J) -> Zip<Self, J>
fn chain<J: Iterator<Item = Item>>(self, other: J) -> Chain<Self, J>
```

r[std.iter.callback]
The stored callback must be an ordinary value implementing the indicated
public single-method trait. Its receiver permits state across invocations.
A mapper consumes its argument. A predicate borrows the item so that
the adapter may still yield it. The item, callback and
output types must all support Discard.
A consuming-only callback or a directly borrowed environment cannot
satisfy these stored roles. An owned scoped handle retains its key.

```
pub trait Mapper<T> {
    type Output;
    type Needs: ?Discard + Fungible;
    fn apply(&mut self, x: T) -> Self::Output needs(&Self::Needs);
}

pub trait Predicate<T> {
    type Needs: ?Discard + Fungible;
    fn test(&mut self, x: &T) -> bool needs(&Self::Needs);
}
```

r[std.iter.needs]
Amend `Iterator::Needs` in `gen.std.iter` to `type Needs: ?Discard + Fungible`.
The requirement is borrowed on each step. Adaptation needs no stepping
permission. For `I` on the left and `F` or `J` on the right, implement
the following projections. Supply pair evidence for any two possibly
linear Fungible types by their component equality proofs. Apply
`perm.tuple` recursively, including unit and repeated shared leaves.
For a runtime pair with separate sources, pass the component loans via
RFC 0024's tuple of places as retained by RFC 0091. Two shared positions
may point to the same place. No contiguous allocation or copy of an
owned permission is implied. Never store or duplicate a pinned token. Erase only under `erase.phantom`.

| Type | Item | Needs |
|---|---|---|
| `Map<I, F>` | `F::Output` | `(I::Needs, F::Needs)` |
| `Filter<I, F>` | `I::Item` | `(I::Needs, F::Needs)` |
| `FilterMap<I, F, B>` | `B` | `(I::Needs, F::Needs)` |
| `Take<I>` | `I::Item` | `I::Needs` |
| `Zip<I, J>` | `(I::Item, J::Item)` | `(I::Needs, J::Needs)` |
| `Chain<I, J>` | `I::Item` | `(I::Needs, J::Needs)` |

## Stepping

The standard implementations perform the following work per `next`.
An exhausted input can later resume unless its own contract says otherwise.
No adapter prefetches. In particular, do not turn a first `None` into
permanent exhaustion except for the explicit state transitions below.

| Adapter | Work and result |
|---|---|
| `map` | Pull once. Forward None. On Some, apply once and yield its result. |
| `filter` | Until input None or success, test each item once by shared borrow. Drop a rejected item before the next pull. Yield the original accepted item. |
| `filter_map` | As for filter, but pass each item by value. Skip callback None and yield the payload of callback Some. |
| `take` | At zero return None without a pull. Otherwise spend one unit of the remaining pull budget and return the input step, even on None. |
| `zip` | Pull left first. On left None return None without touching the right. Otherwise pull right once. On right None drop the unmatched left item and return None. Otherwise yield the pair. |
| `chain` | Start on the left. On its first None switch permanently to the right and pull it in the same call. Forward right steps thereafter. |

These are operational requirements for the supplied implementations.
Each implementation must also define `step`, `within`, `within_start`
and `within_step` and prove the postcondition of `next` under RFC 0041.
No sequence model, eventual termination, purity or cardinality follows
from `Iterator` alone. The client may use only declared contracts and
authorized restatements. Overridden defaults remain subject to ordinary
trait contract checking.

## Consuming an iterator

r[std.iter.consume]
These public default methods take ownership and borrow `&Needs`. The
closure types are immediate callbacks and accept direct borrowed captures.
No callback survives the call. Visit items in pull order and stop at the
first input None or earlier specified decision. No extra pull follows a
decision. Clean up still-owned state exactly once on normal return,
including short circuit and an empty input.

```
fn fold<A>(self, init: A, f: |A, Item| -> A) -> A needs(&Needs)
fn for_each(self, f: |Item| -> ()) needs(&Needs)
fn any(self, f: |Item| -> bool) -> bool needs(&Needs)
fn all(self, f: |Item| -> bool) -> bool needs(&Needs)
fn find(self, f: |&Item| -> bool) -> Option<Item> needs(&Needs)
```

| Method | Empty input | On each item |
|---|---|---|
| `fold` | Initial value | Move accumulator and item into the callback. Continue with its result. Return the final accumulator. |
| `for_each` | Unit | Pass the item by value and continue. |
| `any` | False | Return true on first true, otherwise false at exhaustion. |
| `all` | True | Return false on first false, otherwise true at exhaustion. |
| `find` | None | Borrow for the predicate. Return the first match by value in Some. Drop a nonmatch before continuing. |

## Integer reductions

r[std.iter.sum]
Add the following public defaults. `SumItem` is a runtime trait in
`std::iter`, distinct from the logical addition trait. Provide
implementations for all primitive signed and unsigned integers, including
pointer-width types. For those implementations `zero` is 0 and
`add_checked` is the type's `checked_add`. Other implementations supply
their own identity and operation. No algebraic laws are assumed.

```
pub trait SumItem {
    fn zero() -> Self;
    fn add_checked(self, rhs: Self) -> Option<Self>;
}

fn checked_sum(self) -> Option<Item> where Item: SumItem needs(&Needs)
fn sum(self) -> Item where Item: SumItem needs(&Needs, &Abort)
fn checked_count(self) -> Option<usize> needs(&Needs)
fn count(self) -> usize needs(&Needs, &Abort)
```

Sum starts at the item type's zero and adds left to right. Count starts
at `0usize` and adds one per yielded item, dropping each counted item.
An empty iterator gives zero. Checked variants return Some of the result,
or None at the first failed addition, without pulling again. The other
variants require `&std::perm::Abort` even for an empty input and abort at
the first failed addition. An upstream abort is never caught. No implicit
widening, wrapping, reassociation or conversion from a reference is allowed.
An explicit fold can choose a wider accumulator or wrapping arithmetic.
