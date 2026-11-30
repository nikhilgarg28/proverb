# Open questions

Three lists: questions with a design note, rules in the specification that
are provisional, and areas with no design.

## Order of work

What a first release for single-threaded systems software needs, in the
order it is to be taken. Each line names the entry below that holds it.

1. Cleanup on early exit (O-15).
2. Modules, visibility and the C boundary (not yet designed, below).
3. Functions callable in a constant (O-8).
4. A worked example that needs these and the binary operations of chapter 6: a package that decodes a
   length-prefixed column of `f32`, rejects truncated input, round-trips
   every bit pattern, releases its buffer on every error path, and is
   callable from C.
5. Text, second pass: an owned string and borrowing interfaces; iteration
   leftovers (O-21).

After the first release, in no fixed order: threads (O-7), interface
values and function pointer types with contracts, invariants and shared
mutation, concurrent I/O (O-9), layout and views (O-20, O-25). The
deferred table of the specification says what each waits on.

## Findings from the Lean model

The executable model of the core in `lean/` raised eight questions about
chapters 8 and 13. They are in [lean/LOG.md](lean/LOG.md) and have not been
applied to the specification.

## Questions under discussion

| # | Question | Where |
|---|---|---|
| O-1 | How a `for` loop keeps a fact that mentions its loop variable, using the ordinary `let mut` mechanism | `design/for-loops-and-kept-facts.md` |
| O-7 | Native threads. Needs a way for a type to say it must stay on its thread; shared state between threads needs invariants (locks, atomics); `acquire` of a `static mut` needs an atomic flag | `spec/12-deferred.md` |
| O-8 | Functions callable in a constant, and whether one function can serve as both a runtime helper and a logic function. Two designs wait on it: `static mut` becoming a library cell `Slot<T>`, and the set-once cell `Once<T>` (`static.mut.model`) | [design/compile-time.md](design/compile-time.md) |
| O-9 | Concurrent I/O as a library: fibers, an `io` argument, small I/O interfaces with park and wake, library stacks, three standard runtimes (decisions C2 to C10; C1 is adopted as `fn.closure.move`) | [design/async.md](design/async.md) |
| O-13 | Should the authoritative-set resource be a generic library type, so its laws are proved once? The arena and the allocator record both use it, and `assoc` is long by hand | [examples/arena.prvb](examples/arena.prvb) |
| O-15 | Cleanup on early exit: `?` is refused while a linear value is live, so fallible code over linear containers nests `match`. `using` does not answer it, because its exit takes no arguments; `defer` would | [design/c-and-zig-audit.md](design/c-and-zig-audit.md), [design/scopes.md](design/scopes.md) |
| O-19 | Constants attached to fields in a type's shape, for per-field options in derived code | [design/derivation.md](design/derivation.md) |
| O-25 | Layout: mutable shapes, and how a borrowed shape's projections are typed. To be taken with views (O-20) | [design/derivation.md](design/derivation.md) |
| O-20 | Parked: a struct of one place as a place (views), for user-defined types like `str` and `Path`. Its cost is a general account of unsized types. Until then, a proof argument beside `&[u8]`, or a struct around a `Ref` | [design/views.md](design/views.md) |
| O-21 | Iteration, what is left: what `next` states about an item, iterators that own a linear buffer, and facts and final values across a `for` | [design/iteration.md](design/iteration.md) |
| O-24 | A lifetime nested under another, for references from separate sources that must share a type. The planned form is a scope that creates `j` under `k` and gives the proof, which needs `using` to hold a permission shared for its block as it holds a place. Not needed yet | [spec/10-lifetimes.md](spec/10-lifetimes.md) |

## Provisional rules

These rules are in the specification as the drafter wrote them and have not
been confirmed.

| Rule | What to confirm |
|---|---|
| `logic.forms` | `snap(x)`, `model(x)`, `final(x)`, `prove(P)` spelled without `!` |
| `text.lit.interface` | A string literal as a value of a type that implements `Literal` |
| `text.fmt.holes` | The grammar of holes |
| `fn.closure.forward` | Passing a received closure on |
| `static.mut` | The notation `impl static mut NAME: T` and the conditional `gives` used to state `acquire` and `release` |
| `ops.for.facts` | A `for` over an iterator keeps no facts of its own |
| `perm.tuple` | Tuples of permissions are needed shared only |
| `ops.using.order` | Exits and drops interleaved in reverse order of declaration |
| `ops.using.key` | The key named by a tuple pattern, `using (k, name) = e;` |
| `life.lend` | `lend` and `lend_mut` trusted rather than written with one-field views; the rule *Lend held* is stated in words |
| `gen.interface.assoc-bound` | A bound on an associated type of an interface built on |
| `gen.derive.shape` | The shape types and the view of a value as its shape |
| `const.expr` | What a constant's initializer may contain |
| `core.ctx.own.cell` | An initialized cell is the home of what its value holds |
| `core.check.drop-def` | A destructor is checked as taking `self` by value |
| `core.check.accessor.pass` | Returning a yielded place passes the access to the caller |
| `values.alias.exclusive` | The root of a `&mut` alias is unreadable in logical code too |
| `values.alias.tuple` | Tuple patterns for an alias of a tuple of places |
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

- The architecture of the compiler. Settled so far: its front end emits core
  programs and proof terms, and the checker that examines them is the one
  defined in Lean (`lean/`); the compiler itself is likely written in Rust,
  and may later be written in Proverb.
- The manifest; the contents of the prelude; the format of a package's
  signature file.
- The `Try` interface behind `?`, and conventions for error types.
- Whether an unused `Result` is an error.
- The stored-proof format.
- Sugar for an output the callee initializes, and partial declarations of
  imported structs, if bindings prove painful to write.
- The standard library's conventions for handles (the working assumption is
  `Drop`, with `!Discard` kept for protocols).
- Projection of a library reference through an enum payload.
- In the core: checking rules for closures and accessor extents in full; the
  model of lifetimes over the ledger; a mechanized version of chapter 13.

## Housekeeping

- The domain, the `proverb-lang` GitHub organization, and trademarks have
  not been checked. On crates.io the bare name `proverb` is taken by an
  unrelated utility; `proverb-lang` is free on npm, PyPI and crates.io.
