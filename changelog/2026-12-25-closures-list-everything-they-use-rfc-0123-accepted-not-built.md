# Closures list everything they use (RFC 0123, accepted, not built)

2026-12-25

- The list in front of a run-time closure names the permissions and facts that
  its body uses, as well as the values
  ([chapter 123](../spec/123-proposed-closure-lists.md)). Before, a stored closure
  took its permissions from what the body needed.
- An entry may be a type: `[r, &Alive<k>, @(i < n)] |x| ..`. A permission listed
  as `&T` is held while the closure lives, like any borrow, and a fact is proved
  where the closure is written.
