# 94. Proposed optimization hints

[RFC 0094](../design/rfcs/0094-optimization-hints.md) proposes adding
`#[hint(...)]` to the closed directive set of `syntax.attr`. It leaves
`#[attr(...)]` and its placement unchanged.

## Placement

| Immediately before | Allowed payloads |
|---|---|
| Runtime function or method declaration with a body | `cold`, `inline(prefer)`, `inline(always)`, `inline(never)`, `optimize(size)` |
| `if` or `while`, including pattern conditions | `likely`, `unlikely`, `unpredictable` |
| Whole `match` | `unpredictable` |
| Individual match arm, before its optional name and pattern | `likely`, `unlikely` |

Use one payload per directive. Spellings are literal and case-sensitive.
No imports or user-defined payloads participate. Under `cfg.helpers`, check syntax and placement
even for hints supplied by inactive `cfg_attr`. Count duplicates only
among directives retained after configuration. Reject unknown or malformed payloads, repeated
categories and all other placements. In particular, no hint attaches to a
bare block, binding, assignment, return, guard, boolean operand, pattern,
`for`, unconditional `loop` or arbitrary expression. An eligible branch
can itself be a subexpression, including a function's tail expression.
A directive before `let` cannot reach the initializer.

Removing valid directives preserves typing, proof obligations, ownership,
evaluation order and observable behavior. A backend may ignore any
preference. None permits assuming a fact, deleting a check, speculating
an observable effect or requiring a particular instruction.

r[hint.function]
A runtime definition may carry one hint of each of three categories on
its declaration. Cold predicts few calls. Inline requests a bias within
the normal cost model (`prefer`), an attempt at every eligible direct call
even over the size budget (`always`), or retaining the call boundary
(`never`). Optimize requests smaller code (`size`). With no directive
the profile decides. An explicit inline preference takes priority over
incidental effects of cold or size. Even two identical inline hints
conflict. Generic definitions, default method definitions and defined
extern functions qualify. Imported prototypes, required methods without
bodies, logical functions and closures do not. A specialization follows
the chosen definition. An override inherits no hint from a default method.
Hints are excluded from type equality, trait compatibility and ABI.

r[hint.condition]
A runtime `if` or `while` may carry at most one prediction. It describes
the outcome of the entire test each time execution reaches it. Likely
favors entering the then arm or loop body. Unlikely favors the other
outcome. Unpredictable signals difficulty predicting the result without
specifying a probability. This includes `if let` and `while let`.
In an else-if chain, `else #[hint(likely)] if ...` targets only the
nested test. No prediction on a compound test applies independently to
its operands. Short-circuiting, bindings and facts on each path are unchanged.

r[hint.match]
A runtime match can carry one `unpredictable` hint on its dispatch.
Each arm can independently carry one `likely` or `unlikely` hint on
selection of that arm after pattern and guard success. Selection is
relative to all executions reaching the match. Likely arms rank above
unmarked arms, which rank above unlikely arms. Ties are permitted,
including multiple likely arms. A match prediction and arm preferences
can coexist. They describe predictability and relative frequency
respectively. Neither changes first-match order, guard evaluation,
exhaustiveness, binding modes or proof facts. These rules apply also
to boolean matches.

## Library operations

The following ordinary functions in `std::hint` require import or
qualification and have no needs blocks. Their checked bodies determine
behavior on every target. Ordinary function-pointer restrictions apply.

r[hint.value]
`black_box<T: Copy>(x: T) -> (r: T) gives(@(r === x))` returns its argument
and requests that optimization consume the input and treat the result
as opaque. It promises no timing, synchronization or secrecy.

r[hint.prefetch]
`prefetch_read<T: ?Discard>(x: &T)` and
`prefetch_write<T: ?Discard>(x: &mut T) gives(@(final!(x) === x))`
return unit and request preparation of the addressed storage for a
future read or write. Both require the written loan and restore its
permissions. Neither initializes, reads or writes the payload logically,
lets the address escape or synchronizes. Omitting the hardware request
preserves argument evaluation and its checks.
