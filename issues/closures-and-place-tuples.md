# Closures as generics, and tuples of places in the core

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0024 on 2026-12-09, recorded on PR #128
- **Blocks:** RFC 0024; the core-conformance stage that completes the core (closures and tuples of places), and elaboration of closures
- **Rules:** `core.check.place-tuple`, `core.decls.closure-trait`, `elab.closure.type`, `elab.closure.param`, `elab.closure.call`, `elab.closure`, `elab.closure.facts`, `elab.closure.value`, `elab.closure.captures`, `elab.closure.local`, `core.place-tuple.runtime`, `core.syntax.statements`, `core.check.closure`, `core.syntax.places`, `elab.table`

## Question

[RFC 0024](../design/rfcs/0024-closures-and-place-tuples.md) takes the
closure out of the core: a closure without `move` becomes a type argument,
an implementation of a trait generated for its closure type, and its
captures lent as two tuples of places. The owner chose closures out of the
core in principle (2026-12-09); four choices remain, and one consequence needs the owner's word (C4).

| # | Question | Options | Recommended |
|---|---|---|---|
| C1 | How is a closure without `move` represented after elaboration? Blocks elaboration of closures | (a) A type parameter bounded by a trait generated per closure type, a struct with no fields per closure, and the captures lent as `&(reads..)` and `&mut (changes..)`. (b) Keep a closure form in the core and specify its checking. (c) A code pointer and an environment pointer, which needs an existential or trusted casts | (a): it uses only generics, traits and tuples of places, which the core has, and a callee is checked once as any generic function |
| C2 | What does a closure's body know about what it captures? Blocks `elab.closure.facts` | (a) Only their types. (b) The facts known where it is written that mention only the places it reads. (c) As (b), plus an invariant on the places it changes, written by the user and re-proved at the end of each call | (b): those places are held by `&` for the whole call, so the facts stay true; (c) can come later with syntax for the invariant |
| C3 | Where may a tuple of places stand in the core? Blocks `core.check.place-tuple` | (a) Only directly under `&` or `&mut`, as an argument or the place of a `hold`, every part with that one mode. (b) Also with a mode per part, as an argument | (a): mixed modes exist only for accessor results, and closures need two uniform tuples |
| C4 | A function that passes a new closure wrapping its own closure parameter to itself instantiates itself at a new struct type at each level, and `gen.recursion` (RFC 0007, accepted) rejects that in both development and release checking. Accept that consequence? Blocks C1 (a) | (a) Yes: such a function is rejected, and the user passes the closure on unchanged or writes a named struct. (b) Choose C1 (b) or (c) instead, under which it is accepted | (a): the pattern is rare in code without escaping closures, and `gen.recursion` was decided for exactly this kind of type growth |
| C5 | A `move` closure passed unmarked where a closure type is expected: moved or lent? Blocks `elab.closure.value` | (a) Moved, as every unmarked argument is, and dropped after the call; `&g` and `&mut g` lend it. (b) Always lent, so `g` stays usable | (a): an unmarked argument is by value everywhere else (P0202), and `&g` says the lending |

## Log

### 2026-12-09

Raised with RFC 0024, after the owner asked for a core that is nearly
complete and preferred closures elaborated to structs.

A fresh review of the draft (2026-12-09) found that permissions of the
context, free logical and const variables, the runtime form of a borrowed
tuple, capture granularity, when `holds` is proved, facts through other
logical values, closures bound by `let`, and passing a `move` closure were
not covered. The rules now cover each; C5 was added.

The owner took every recommendation (2026-12-09): C1 the generic and trait
representation; C2 a body knows the facts about the places it reads only;
C3 tuples of places only under `&` or `&mut`, one mode for every part; C4
the rejection by `gen.recursion` is accepted; C5 a `move` closure passed
unmarked is moved, and `&g` or `&mut g` lends it. The owner also agreed to
no built-in `Fn`/`FnMut`/`FnOnce` traits: the receiver of a one-method
trait gives those behaviours. The RFC stays `proposed` until the owner
records its acceptance.

### 2026-12-09, accepted

The owner accepted RFC 0024 (2026-12-09, 02:20 UTC), with no further
decision on tuples of places.
