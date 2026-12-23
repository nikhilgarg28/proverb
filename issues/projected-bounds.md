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
| Q2 | The numbers | 16384 bounds, 128 one under another and a goal of size 1024; others | **16384, 128 and 1024.** They are part of the language, so that a package checks the same everywhere. The first draft had 65536 and 4096 and no depth limit. In the build, endless searches then took over 30 seconds before their error, and one type that grows at each step ran out of stack. With these numbers every example stops in under a second. 128 is also the depth Rust allows by default. |
| Q3 | May a package raise the limit | no; an attribute, as Rust's `recursion_limit` | **No.** Add it when a real program needs it. |
| Q4 | Associated types defined through `I::Item::Item` | keep RFC 0044's rule; relax with the same limit | **Keep.** Working out a type then always ends by itself, matching heads only, and needs no count. An `Iterator` for a flattening adapter still names its inner iterator as a parameter. |
| Q5 | How to exclude a law proved from itself | reject an implementation built from itself, as declared; allow it where the types differ | **Reject as declared.** It is a check for a cycle in a graph, and exact types would need another termination argument. Its cost: RFC 0044 doesn't follow bounds of associated types, so `trait Node { type Child: Node + Eq; }` with `type Child = Self` is accepted by its text and is an error here. Traits without laws are not affected, and the standard library has no such implementation. |

## Log

### 2026-12-23

RFC 0099 drafted.
A fresh adversarial review found that a law could be proved from itself through a
supertrait, and that the limit first drafted missed some endless or very
large searches. The draft now covers both, and Q5 was added.

A second review found that the cycle check rejected recursive associated types
needlessly, that it must cover logical members too, and that the count and the
size limit could be read two ways. The draft was changed for each.

The build chose three details, for the owner's review:

- The limits went down to 16384 bounds and size 1024, with a new depth limit
  of 128 (Q2 has the measurements).
- In Core, an implementation's bound on `I::Item` becomes a hidden parameter
  that a binding fixes, `I: Source<Item = $impl0>` with `$impl0: Show`, as a
  function's already does. Core follows evidence and has no new search.
- An implementation with logical members also has the supertraits of such a
  bound's trait as bounds, because its proofs may use their laws. So a law
  that leads back to itself this way is found by the limit (P0288), before the
  cycle check (P0326).

A bound on `ModelOf<T>` becomes a hidden proof parameter in Core instead.
**Owner, 08:39Z (card): "Hidden proof parameter"**, in place of the hidden
type parameter agreed at 08:08Z, which would have brought a second `==` for
`ModelOf<T>` beside the one `T: Eq` gives.
