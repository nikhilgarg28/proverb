# RFC 0094: Constants of logical types

- **Status:** draft
- **Issue:** issues/logical-constants.md
- **Supersedes:** none

## Summary

A `const` item may have a logical type. Its initializer is logical code,
it has no run-time value, and it stands for its value wherever logical
code may use a value of its type. It can also be a type's logical
argument, which is why this RFC exists:

```
pub const FULL: Frac = Frac { num: 1, den: 1 };

pub struct Box<T, A: Allocator = Global> {
    grant: Grant<T, a, FULL>,      // was `{full()}`, which no type may hold
    ..
}
```

The type alone decides which kind a constant is: there is no `logic
const`. A constant whose type is logical (`Nat`, `Int`, `Frac`, a
`#[derive(Logical)]` struct, a logical tuple) is a logical constant. A
constant whose type is plain data is a run-time constant, as today.

Accepting this RFC adds three rules (`const.logical`,
`const.logical.expr`, `const.logical.index`). It also widens `const.item`,
which today allows only plain data, and adds a fourth line to `const.use`.
Run-time constants are unchanged. The owner chose the plain `const`
spelling, with initializers that may be any logical expression, on
2026-12-20 (L1, L2 in `issues/logical-constants.md`).

The compiler and the Lean reference already implement this on the Box/Vec
branch (`claude/project-thread-jhctml`), ahead of acceptance, as the owner
asked ("please build it out"). The examples below have been run there.
They have not been run on `main`.

## Motivation

The Heap's permission for one cell, `Grant<T, a, f>`, is indexed by the
fraction `f` of the cell it covers (RFC 0082 `heap.grant`). Writing,
moving out and freeing need the whole cell, so Box, Vec and every
`PlaceMut` impl name the whole fraction in a type:

```
impl<T: ?Discard, a: Loc> PlaceMut<T, a> for Grant<T, a, {full()}> { .. }
```

That does not type. A logical type argument is a variable, a named
constant or a literal (`types.param.index`, RFC 0080). A call is none of
these, and `const.item` allows only plain data, so `Frac` cannot be a
constant. The alternatives were to add a parameter `f` plus a proof
`@(f === full())` to every such type, or to allow calls inside `{..}`. The
first adds a parameter and a field to each type. The second puts
evaluation into type equality. The rule already allows a named constant,
so a constant of type `Frac` is the smallest change.

## Design

### What a logical constant is

```
#[derive(Logical)]
struct Pt { x: Nat, y: Nat }

const ORIGIN: Pt = Pt { x: 0, y: 3 };
const THREE: Nat = ORIGIN.y;
logic fn double(n: Nat) -> Nat { n + n }
const SIX: Nat = double(3);

logic fn ys() -> Nat { ORIGIN.y + THREE }      // uses in logical code

fn main() {
    let h = prove!(SIX === double(3));         // a proof sees the value
    let k = prove!(unfold!(THREE) === ORIGIN.y);
    let m = prove!(unfold!(double(3)) === 6);  // opening `double` is its own step
}
```

A logical constant behaves like a logic fn with no parameters, written
without parentheses. Its initializer is checked as a logic fn's body at
the declared type. Like a logic fn, it is erased, and nothing of it
reaches the compiled program.

Its value is known wherever it is used, as `const.use` already says for
every constant ("evaluation sees through it"). It is not sealed the way a
logic fn's body is (RFC 0063). The search and the kernel see `SIX` as
`double(3)`. `unfold!(C)` is accepted and gives that value, so a proof can
name the step it relies on.

Revealing the value does not reveal more than the type allows. `FULL`'s
value is `Frac { num: 1, den: 1 }`, but outside `foundation` no code can
read `Frac`'s private fields, so a proof outside can only compare it as a
whole.

### As a type argument

```
struct Tag<f: Frac> { .. }
const ONE: Frac = Frac { num: 1, den: 1 };
const OTHER: Frac = Frac { num: 1, den: 1 };

fn same(t: Tag<ONE>) -> Tag<ONE> { t }        // accepted
fn mixed(t: Tag<ONE>) -> Tag<OTHER> { t }     // P0200: expected `Tag<OTHER>`, found `Tag<ONE>`
```

A logical constant may be a logical type argument (`types.param.index`).
Two arguments are the same when they name the same constant. Type equality
never evaluates: `ONE` and `OTHER` are different arguments, even though
their values are equal, and so are `ONE` and a literal of equal value. A
proof may still show that their values are equal, and code that needs one
type from the other converts explicitly, as it would for any two indices.

This keeps type checking free of evaluation, which matters for compile
time. It also matches the rule as it stands, because "a named constant"
was always compared by name.

### What the initializer may be

The initializer is any logical expression that the constant's own type
accepts: literals, other logical constants, logic fn calls, struct and
tuple literals, `match`, `if` and the logical operators. A logical
constant may not call a run-time fn, read a run-time constant's value in a
run-time way, or name a local. A logical constant is a definition, so
cycles are rejected as cycles between logic fns are (`logic.fn.total`).

## Rules

| Rule | Examples |
|---|---|
| `const.logical` | `litmus/const-logical/value-in-logic.accept.prvb`, `litmus/const-logical/unfold-wrong-value.reject.prvb`, `litmus/const-logical/initializer-calls-logic-fn.accept.prvb` |
| `const.logical.expr` | `litmus/const-logical/initializer-calls-logic-fn.accept.prvb`, `litmus/const-logical/initializer-calls-runtime-fn.reject.prvb` |
| `const.logical.index` | `litmus/const-logical/index-names-constant.accept.prvb`, `litmus/const-logical/index-other-constant.reject.prvb` |

Changed legacy rules, revised in the acceptance PR. `const.item`: "`T` is
plain data" becomes "`T` is plain data or a logical type
(`const.logical`)". `const.use` gains a fourth sentence: "A logical
constant is used only as `const.logical` says." `const.expr` and
`const.eval` then apply to run-time constants only.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A new kind of type argument, a named logical constant, compared by name. Run-time types still never hold a logical constant's value at run time. |
| Contracts, logic and proofs | A logical constant is a zero-parameter logic definition whose value proofs see. `unfold!(C)` is allowed. |
| Ownership and permissions | None. A logical type holds no permission. |
| Erasure and runtime behavior | Erased entirely. A run-time constant is unchanged. |
| Modules, compilation and caching | A constant is visible as its `pub` says. Its value is part of its module's interface, as a run-time constant's value already is. |
| C interoperability | None: a logical constant has no symbol. |
| Diagnostics | No new codes. A runtime call in the initializer is the error a logic fn body gives for one. |
| Trust model and Lean model | No new trust. The Lean reference registers the constant as a logic fn of no parameters. |

## Alternatives

- **`logic const NAME: T = e;`.** This makes the kind visible without the
  type. The owner rejected it: the type already decides, as it does for a
  `Nat` field or parameter, and a second keyword would only repeat it.
- **Calls inside `{..}` type arguments.** This makes type equality
  evaluate, or compare calls by their text. Either way, type checking gets
  slower and less predictable.
- **A parameter plus a proof** (`Grant<T, a, f>` with `@(f === full())`).
  This works today. It adds a parameter and a field to every type that
  names the whole fraction, and every use carries the proof.
- **Comparing constants by value.** This would make `ONE` and `OTHER` the
  same type, but it puts evaluation into type equality.

## Prior art

- **Lean:** a `def` with no arguments is a constant, reducible by
  definitional unfolding.
- **Rust:** `const` items are compared by value when used as const generic
  arguments, after evaluation. This RFC compares by name instead, as
  RFC 0058 (C2) already keeps arithmetic out of types.
- **Dafny:** `const` fields of ghost types are ghost.

## Unresolved questions

None open. Patterns that name a logical constant (`match n { THREE => .. }`)
are not part of this RFC. A later RFC may add them.

Implementation sequence, already done on the Box/Vec branch:
1. Typer: a logical constant is registered as a zero-parameter logic fn
   signature, and a type argument that names it is `Kind::Constant`.
2. The typed tree records its uses as calls.
3. Elaboration lowers it as a definition and inlines its value.
4. The Lean reference registers it the same way.
5. Litmus cases above.

On acceptance, the acceptance PR revises `const.item` and `const.use` and
moves the three rules out of the proposed chapter.
