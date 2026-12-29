# Can a clone implementation rely on a trivial inherited predicate?

- **Kind:** decision
- **Status:** closed
- **Closed by:** Owner decision in RFC 0177 on 2026-12-29
- **Blocks:** omitting a trivial is_clone override while proving the inherited relation
- **Rules:** `logic.unfold.defaults`, `logic.unfold.generic`, `gen.trait.contract`

## Question

RFC 0177 gives is_clone a true default. Chapter 22 keeps an inherited
logic body opaque even inside the implementation. Referring to the
default in a postcondition leaves an unprovable goal (P0312), and
attempting to unfold it is forbidden (P0250). Should implementations
repeat a trivial body for now, or should the language expose the
inherited equation to a selected implementation under a separate rule?

## Options

1. Keep chapter 22. Write the override where needed and revisit this
   when RFC 0063 on open logic functions lands. This is compatible with
   the default and changes no proof rule.
2. Prioritize RFC 0063 and declare the predicate open. This makes an
   override's body part of its public interface, including visibility
   checks. Generic use must still go through the declared laws.

## Log

### 2026-12-29, standard library borrow thread

The owner chose a true default. A source probe with a non-Copy
CachedReading reproduced both diagnostics. Supplying the body and
opening the local definition worked. Recommend option 1 while RFC 0063
is separate. The checked Copy law is required in either case.


### 2026-12-29, standard library borrow thread

The owner chose the relation with a true default and a guarded proof.
Repeat the trivial body where needed until RFC 0063 lands. Keep
the existing opacity rules. See [the decision](../design/decisions/clone-relation.md).
