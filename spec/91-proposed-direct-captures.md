# 91. Proposed direct captures for runtime closures

[Draft RFC 0091](../design/rfcs/0091-direct-captures.md) revises
[chapter 4](04-functions.md) and [RFC 0024, chapter 26](https://github.com/nikhilgarg28/proverb/blob/fea2a81de07eea401fa08df312fd8f6c3a015de8/spec/26-proposed-closures-and-place-tuples.md).
The following patch takes effect only on acceptance. Logic and proof
lambdas, quantifiers, closure types, and generated format callbacks keep
their own binding rules.

## Source

r[syntax.closure.direct]
Replace the runtime closure alternative of `syntax.expr` with

```
closure = captures? "|" list(pattern (":" type)?) "|" ("->" type)? expr
captures = "[" list(capture) "]"
capture = ("mut" | "&" | "&" "mut")? (name | "self")
```

An empty parameter list uses `||`. At an expression start, a bracketed sequence followed by an opening
bar and a complete parameter header
is parsed as a closure, checking every entry against the capture grammar.
This takes priority over an array followed by an operator. Parenthesize the
array to force that reading. Other arrays and postfix indexing keep their
grammar. The keyword `move` stays reserved. No initializer, type, path,
rename, rest entry or `move` prefix is a capture form.

r[fn.capture.names]
A capture names a distinct enclosing runtime binding, including an in-scope
receiver. The list is exhaustive even when absent, which means `[]`.
Resolve entries outside the literal and bind them and the parameters inside
it. Reject duplicate bindings including a clash with a parameter. An inner
literal may reach an outer runtime local only through each intervening
literal's captures. A runtime read, even in a dead branch, must resolve.
Items, generic arguments, erased evidence and ambient call requirements
are separate. A use of a local as ordinary data always requires its name.

r[fn.capture.mode]
Each entry takes the binding's existing type. At literal evaluation,
in list order, `x` and `mut x` copy a Copy value or move a movable value.
The first binds immutable owned state and the second mutable owned state,
independent of source mutability. Neither can move out of a borrow.
`&x` and `&mut x` borrow a whole place using ordinary argument rules,
including mutability, active holds and overlap. An alias can be reborrowed
within its rights. A binding introduced by `let` suffices for a computed
value or field. Every entry takes effect even when unused. No capture
adjustment calls `lend`. See [place aliases](03-values-and-places.md).

r[fn.capture.storage]
A direct borrow makes the entire literal second-class. It may be called,
locally bound or forwarded within the loan, never returned or stored as
data. An immediate closure argument borrows its places for the call, as an
argument `&x` or `&mut x` does ([values.modes.meaning](03-values-and-places.md)).
The borrow starts when the call does, after every argument is evaluated, so a
later argument may change such a place and the closure then sees the change.
Owned entries are copied or moved where the literal stands. A local callback holds them to
block exit as an alias does. An owned literal, including `[]`, is an
anonymous struct. It is Copy if all owned fields are Copy, linear if any
is linear and otherwise follows ordinary field cleanup. An owned handle
retains its indices and permissions. An owned field that mentions a local
scope key cannot escape that scope. The same restriction applies to hidden
witnesses in types, bodies or evidence.

r[fn.capture.call]
The expected one-method bound supplies the parameter types and modes.
Check the body against its contract, infer associated output and borrowed
requirements, then check the complete implementation, including any laws.
An ambiguous target needs more context. A shared receiver reads, an
exclusive receiver may update mutable state and a consuming receiver may
consume owned fields. A repeatable call must leave all captures whole.
An immediate callback must permit zero or more invocations. Its owned
temporary must have legal cleanup even on the zero-call path. Borrow an
existing callable with `&` or `&mut` when its receiver permits. Only a
captureless literal can convert directly to a function pointer under the
existing signature and contract restrictions.

## Elaboration amendment

r[elab.capture.environment]
Keep RFC 0024's generated signature trait for an immediate callback.
Declare `Shared: ?Discard` and `Excl: ?Discard`. Pass the logical
environment as an explicit erased logical argument and the proof of
`holds` as a proof requirement. Preserve explicit arguments and their
modes. Borrow permissions from existing places. Never move a scope's
permission into temporary storage. A stored callable borrows its ambient shared
requirements at each invocation through the expected trait's associated
`Needs`, where available. A missing requirement is an error. No mutable
ambient requirement is inferred for a stored callable by this proposal.

For a mixed callback build a private record of the owned entries once.
Lend its fields alongside the directly borrowed places, grouping by
required shared or exclusive access. Retain the owner for cleanup after
the loan. Keep its state between calls. For a stored callable use the
owned record itself as the implementation receiver. A forwarded immediate
callback passes its existing environment and evidence. Capturing such a
callback for a wrapper requires explicit access sufficient to reborrow
its exclusive part. A wrapper cannot turn it into a storable value.
Type-growing recursion is still rejected.

r[elab.capture.facts]
Prove stable facts at construction, when the owned values are fixed and
the direct loans start. A shared loan may use facts preserved by its hold.
An immutable owned field may carry checked dependent proof fields about
its captured value. A changed capture starts each invocation with only
its type and maintained invariants. An old snapshot never substitutes for
its current value. Use the dependencies of checked proofs, including their
types, and recheck the generated body with those premises. A stored fact
cannot confer a permission to read its subject.

The generated implementation abstracts over all free types, constants,
indices and implementation evidence, including dependencies used only by
the body. Compare resolved signature identities modulo binder renaming,
preserving modes, dependencies and logical arguments across packages.
The usual scope, coherence and erasure checks apply. A non-Phantom
Fungible value can require runtime storage.

## Applying the patch

| Existing rule family | Change on acceptance |
|---|---|
| `syntax.expr`, `fn.closure`, `fn.closure.move.capture` | Replace inferred places and the prefix with the direct grammar, names and modes above. |
| `fn.closure.second-class`, `fn.closure.no-consume`, `fn.closure.move` and its class, trait, needs and unnamed-type rules | Use environment contents and receiver mode. Keep the unnamed owned type and its ordinary generic use. |
| `fn.pointer.from`, `fn.pointer.closure`, `fn.closure.forward`, `gen.any.scope` | Read owning closure as an all-owned literal. Retain function-item conversions and the hidden-witness check. |
| `elab.closure.type`, `.param`, `.call`, `.captures`, `elab.closure`, `.local`, `.facts`, `.value`, `elab.table` in RFC 0024 | Apply the environment and fact rules above. Remove the late loan after all arguments, implicit capture discovery, and permission transfer via put/take. |

Retain the predecessor's tuple-of-places, cross-package trait equality and
Core closure withdrawal rules. Tuple components still undergo ordinary
dependent-field checks. Erase Phantom components before assigning runtime
slots. A discontiguous tuple cannot supply a contiguous address by fiat.
