# Open questions

Three lists: questions with a design note, rules in the specification that
are provisional, and areas with no design.

## Questions under discussion

| # | Question | Where |
|---|---|---|
| O-1 | How a `for` loop keeps a fact that mentions its loop variable, using the ordinary `let mut` mechanism | `design/for-loops-and-kept-facts.md` |
| O-2 | How a type obtains structural implementations of `Eq`, `Ord`, `Hash`, `Clone`, and what the declaration looks like | `design/derivation.md` |
| O-4 | Whether class declarations use a colon (`struct P: Copy`) or an attribute (`#[derive(Copy)]`) | `types.class.syntax`, `design/derivation.md` |
| O-5 | `for x in &xs` over built-in slices and arrays | |
| O-6 | A scoped place binding, `let s = &mut v[1..];`, that names a place to the end of the block (decisions P1 to P4) | [design/place-aliases.md](design/place-aliases.md) |
| O-7 | Threads: a thread-bound property of types, or no threads until invariants are designed | `spec/12-deferred.md` |
| O-8 | Pure helpers are written twice, once for the logic and once for run time. Is there a sound single form? | |
| O-9 | Concurrent I/O as a library: tasks with their own stacks, an `io` argument, and `move` closures that own their captures (decisions C1 to C6) | [design/async.md](design/async.md) |
| O-12 | Nothing can be proved about the place an accessor yields after the call, because a place cannot be bound to a name. `Arena::get` works around it by passing the expected value in. Related to O-6 | [examples/arena.prvb](examples/arena.prvb) |
| O-13 | Should the authoritative-set resource be a generic library type, so its laws are proved once? The arena and the allocator record both use it, and `assoc` is long by hand | [examples/arena.prvb](examples/arena.prvb) |

## Provisional rules

These rules are in the specification as the drafter wrote them and have not
been confirmed.

| Rule | What to confirm |
|---|---|
| `logic.forms` | `snap(x)`, `model(x)`, `final(x)`, `prove(P)` spelled without `!` |
| `logic.eq.use` | Equalities are used through `sym`, `trans`, `congr`, `subst`; a hole does not rewrite |
| `logic.match.refine` | A `match` on a logical variable replaces it in the goal and in the facts in scope |
| `logic.rewrite.compare` | The order of evaluation and replacement when comparing under active rewrites |
| `logic.unreachable` | Callable from runtime code |
| `types.param.logical` | A user-declared opaque logical type qualifies; a logical type argument is a variable |
| `values.modes.operators` | Comparison operators borrow; arithmetic operators take by value |
| `values.match.assign` | Assigning a `&mut` scrutinee in an arm that binds nothing |
| `fn.contract.return` | An explicit proof for a `gives` entry is attached to the returned expression with `#` |
| `fn.accessor.one` | A tuple of places as an accessor result |
| `ops.checked.elide` | Dropping overflow checks that `linear` proves dead |
| `ops.result-facts` | Built-in operators give facts about their results |
| `ops.index` | The shape of `Index`: a permission parameter and a logic member for the bound |
| `ops.for.kept` | A `for` keeps no fact about its loop variable (pending O-1) |
| `mem.lend.slice` | `with_raw` for slices |
| `mem.inline.forget` | `forget_empty` as a primitive |
| `core.*`, `elab.*` | Chapters 13 and 14 are a first statement of the core and the elaboration. The checking rules are given for the main forms, not all; the soundness statement is unproved |
| `mem.abandon` | The argument that leaving out the read is sound has not been written against the memory model |
| `mem.containers.release` | `Book<a>` and the block-counting convention are named, not defined |
| `life.rules` | The eleven rules are named and described; their exact signatures are not written |

## Not yet designed

- Module and import syntax; visibility keywords.
- Strings and text.
- The `Try` interface behind `?`, and conventions for error types.
- Whether an unused `Result` is an error.
- The surface for importing and exporting C: header selection, name
  mapping, exported functions.
- The stored-proof format.
- A mode for an output the callee initializes.
- The standard library's conventions for handles (the working assumption is
  `Drop`, with `!Discard` kept for protocols).
- Projection of a library reference through an enum payload.
- In the core: checking rules for closures and accessor extents in full; the
  model of lifetimes over the ledger; a mechanized version of chapter 13.

## Housekeeping

- The domain, the `proverb-lang` GitHub organization, and trademarks have
  not been checked. On crates.io the bare name `proverb` is taken by an
  unrelated utility; `proverb-lang` is free on npm, PyPI and crates.io.
