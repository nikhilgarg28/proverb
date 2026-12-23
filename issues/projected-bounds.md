# May an implementation be bounded on an associated type?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0099; `ExactEquiv` for `Option` and `Result`
- **Rules:** `core.check.impl.founded`, `core.check.impl.founded.assoc`, `core.check.impl.founded.limit`, `core.check.trait.acyclic`

RFC 0044 (T1 and T2 in issues/impl-termination.md) rejects `where I::Item: Show` on an
implementation, so that finding implementations always ends without a limit.
The owner agreed on 2026-12-23 to relax the rule: "Yep let's relax the rule.
Most important thing for me is that compile time shouldn't suffer". The
direction is decided. The questions below are its details.

| # | Question | Options | Recommendation |
|---|---|---|---|
| Q1 | What the limit counts | depth, as Rust; every bound followed after the first projected one, in total; the different goals reached | **Total.** It bounds the work, not only the longest chain: with two bounds at each step, a depth limit of 128 allows 2^128 steps. Two integers per remembered result are enough. Its cost: traits that each need the other's bounds on the same item double the count at each nested level, so about 15 levels of such a type reach the limit. Counting different goals avoids that and needs a set per result. |
| Q2 | The numbers | 65536 bounds and a goal of size 4096; others | **65536 and 4096.** They are part of the language, so that a package checks the same everywhere. |
| Q3 | May a package raise the limit | no; an attribute, as Rust's `recursion_limit` | **No.** Add it when a real program needs it. |
| Q4 | Associated types defined through `I::Item::Item` | keep RFC 0044's rule; relax with the same limit | **Keep.** Working out a type then always ends by itself, matching heads only, and needs no count. An `Iterator` for a flattening adapter still names its inner iterator as a parameter. |
| Q5 | How to exclude a law proved from itself | reject an implementation built from itself, as declared; allow it where the types differ | **Reject as declared.** It is a check for a cycle in a graph, and exact types would need another termination argument. Its cost: RFC 0044 doesn't follow bounds of associated types, so `trait Node { type Child: Node + Eq; }` with `type Child = Self` is accepted by its text and is an error here. Traits without laws are not affected, and the standard library has no such implementation. |

## Programs to add with the build

Today's type checker reports P0236 on the implementation in each of these and
then searches through it anyway, without end. They would hang the test suite,
so the build of RFC 0099 adds them to `litmus/gen-impl-projected/`, for
`core.check.impl.founded.limit`. Each expects P0288 at the marked line.

`endless-growing.reject.prvb`: Is a search through associated types that meets a larger type at each step stopped?

```
trait Source { type Item; }
trait Show {}

struct Wrap<I> { source: I }
impl<I: Source> Show for Wrap<I> where I::Item: Show {}

struct Grow<T> { value: T }
impl<T> Source for Grow<T> { type Item = Wrap<Grow<Grow<T>>>; }

fn need<T: Show>(_t: &T) {}
fn f(w: &Wrap<Grow<u8>>) {
    need(&w); //~ error[P0288]: Show
}
```

`endless-doubling.reject.prvb`: Is a search through associated types stopped before its types become very large?

```
trait Source { type Item; }
trait Show {}

struct Wrap<I> { source: I }
impl<I: Source> Show for Wrap<I> where I::Item: Show {}

struct Double<T> { value: T }
impl<T> Source for Double<T> { type Item = Wrap<Double<(T, T)>>; }

fn need<T: Show>(_t: &T) {}
fn f(w: &Wrap<Double<u8>>) {
    need(&w); //~ error[P0288]: Show
}
```

`endless-plain-fan-out.reject.prvb`: Do bounds that name no associated type count once the search has gone through one that does?

```
trait Source { type Item; }
trait Reads<D> {}
trait Show {}

// each Wrap doubles the goals, all of them different
struct Leaf {}
impl<D> Reads<D> for Leaf {}
struct Wrap<T> { value: T }
impl<D, T: Reads<(D, u8)> + Reads<(u8, D)>> Reads<D> for Wrap<T> {}

// each step adds a Wrap
struct Grow<T> { value: T }
impl<T> Source for Grow<T> { type Item = Grow<Wrap<T>>; }
impl<T: Reads<u8>> Show for Grow<T> where <Grow<T> as Source>::Item: Show {}

fn need<T: Show>(_t: &T) {}
fn f(g: &Grow<Leaf>) {
    need(&g); //~ error[P0288]: Show
}
```

`huge-argument.reject.prvb`: Is the size of a type limited while an associated type is worked out?

```
trait Source { type Item; }
trait Show {}
impl Show for u8 {}

// the destination doubles at each Wrap, and the result is u8
trait Pump<D> { type Out; }
struct Leaf {}
impl<D> Pump<D> for Leaf { type Out = u8; }
struct Wrap<T> { value: T }
impl<D, T: Pump<(D, D)>> Pump<D> for Wrap<T> { type Out = <T as Pump<(D, D)>>::Out; }

struct Grow<T> { value: T }
impl<T> Source for Grow<T> { type Item = Grow<Wrap<T>>; }
impl<T: Pump<u8>> Show for Grow<T>
where <T as Pump<u8>>::Out: Show, <Grow<T> as Source>::Item: Show {}

fn need<T: Show>(_t: &T) {}
fn f(g: &Grow<Leaf>) {
    need(&g); //~ error[P0288]: Show
}
```

## Log

### 2026-12-23

RFC 0099 drafted.
A fresh adversarial review found that a law could be proved from itself through a
supertrait, and that the limit first drafted missed some endless or very
large searches. The draft now covers both, and Q5 was added.

A second review found that the cycle check rejected recursive associated types
needlessly, that it must cover logical members too, and that the count and the
size limit could be read two ways. The draft was changed for each.
