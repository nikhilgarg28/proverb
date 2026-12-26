# RFC 0146: A statement may not ignore a value

- **Status:** accepted
- **Issue:** issues/ignored-values.md
- **Supersedes:** none

## Summary

A statement `e;` whose expression gives a value is an error. `let _ = e;`
ignores the value on purpose. There is no list of types that must be used, and
no mark.

```
v.push(40);               // error: a `Result<(), u32>` is ignored
v.pop();                  // error: an `Option<u32>` is ignored
let _ = v.pop();          // ignored on purpose
v.push(40).or_abort();    // gives ()
lemma(x);                 // gives a proof, which is no run-time value
```

## Motivation

With RFC 0143, `v.push(40)` returns a `Result` when memory runs out. As a
statement by itself it is accepted today, and a failed push goes unnoticed: the
program goes on as if the element were there. A value that may not be
discarded is already an error (`types.class.discard`), but a `Result<(), u32>`
may be discarded.

The same mistake exists for every type. `x.wrapping_add(1);` does nothing, and
its author probably thought that it changes `x`.

## Design

The rule looks only at the type of the statement's expression. These types are
no value to lose, and are accepted:

- `()`, as for an assignment, a loop, or a call with no result.
- `!`, as for `return`, `break` and `abort()`.
- A proof `@P`, or a tuple of proofs only. The statement `lemma(x);` exists to
  bring its fact into scope.

Anything else is an error, whatever its size. A permission takes no space at run
time but is a value: a call that returns one and is ignored loses it.

A block, `if` or `match` with a `;` behind it is one expression, and the rule
reads its type. The statement `x;` is an error too.

In generic code the rule reads the type as it is written. A result of type `T`
is ignored even if a caller chooses `()` for `T`, so the answer does not depend
on the caller.

`let _ = e;` does what `e;` did for a call: it runs `e` and drops its value, and
the facts that the call gives stay in scope. For a variable, `let _ = x;` leaves
`x` where it is.

A linear value keeps the error it has today, in `make();` and in
`let _ = make();` alike, because `let _ =` would not be a way out.

The rule holds in running code. In logic code nothing changes.

### What it costs

Measured with a build that prints each such statement and changes nothing else:

| Code | Files | Files with such a statement |
|---|---|---|
| `std` and `foundation` | all | 1 statement, `self.pop();` in `clear` |
| Programs in `examples/` | 23 | 0 |
| Programs that the compiler's tests run | 209 | 1 |
| Examples in `litmus/` | 2,455 | 46 |
| Packages in `litmus-packages/` | 2,227 | 4 |

A function with another error is not counted, so a few rejected examples may be
missing. The 4 packages and 43 of the 46 examples change: they get `let _ =`, or a name that begins with `_`
where the statement was to move a variable. Each keeps its verdict. The other
three ignore a linear value and stay as they are.

## Rules

| Rule | Examples |
|---|---|
| `ops.statement.value` | `litmus/ops-statement/ignored-result.reject.prvb`, `litmus/ops-statement/ignored-in-generic-code.reject.prvb`, `litmus/ops-statement/ignored-if.reject.prvb`, `litmus/ops-statement/ignored-variable.reject.prvb`, `litmus/ops-statement/ignored-on-purpose.accept.prvb`, `litmus/ops-statement/unit-never-and-proof.accept.prvb`, `litmus/ops-statement/let-underscore-linear.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One check of a type that is already known. |
| Contracts, logic and proofs | Facts from a call stay in scope with `let _ =`. |
| Ownership and permissions | `types.class.discard` is unchanged and still rejects a lost linear value. `ops.statement.result` no longer lets a `;` discard a value. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | Local to a function body. |
| C interoperability | A call of a C function that returns a status needs `let _ =` to ignore it. |
| Diagnostics | New error `P0289`. It names the type, and for a `Result` its help offers `?` and `.or_abort()` before `let _ =`. |
| Trust model and Lean model | The Lean reference checks the same rule. |

## Alternatives

**Only `Result`, or a mark such as Rust's `#[must_use]`.** The compiler would
know a type of `std` by name, or each author would have to remember the mark, and
a forgotten mark is silent.

**A warning.** `--deny-warnings` turns it into an error, but a program that loses
a failure would still build by default.

**A mark for results that callers often ignore,** as Swift has. With one such
statement in all of `std`, it would not pay for itself. It can be added later
without breaking a program.

## Prior art

Rust warns about an ignored value only when its type or function is marked
`#[must_use]`, and has a lint for every ignored value, `unused_results`, that is
off by default. Swift warns about every ignored result unless the function is
marked `@discardableResult`. Lean reports an ignored value in a `do` block as an
error, and `let _ ←` or `discard` ignores it.

## Unresolved questions

None. The owner accepted this RFC on 2026-12-25 22:19Z.
