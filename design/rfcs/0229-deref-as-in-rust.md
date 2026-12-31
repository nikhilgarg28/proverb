# RFC 0229: Following a type as Rust does

- **Status:** draft
- **Issue:** issues/deref-as-in-rust.md
- **Supersedes:** none

## Summary

`*x` would be the value that `x` leads to, as in Rust, in place of `x.*`. A dot and an index would follow any number of types. A
reference would be followed at an argument, so `width(&b)` works for a `Box<Point>` where a `&Point` is wanted.

The owner asked for this on 2026-12-31: "we should move over to rust syntax for pointer dereference and broader deref trait - so it reads more like rust.
No point in keeping separate spelling." It reverses
[the decision of 2026-12-25](../decisions/deref-as-in-zig.md) to do what Zig does. If accepted, it would supersede [RFC 0148](0148-deref.md), which is accepted and partly built.

That "broader deref trait" also means following at an argument is a reading of those words, and the RFC marks it as
[a choice](#unresolved-questions). Nothing here has run.

## Motivation

```proverb-loose
width(&b.*)         // today, for b: Box<Point>
width(&b)           // Rust, and this RFC
n.* += 1            // today
*n += 1             // Rust, and this RFC
r.*.x               // today, for r: Ref<k, Box<Point>>
r.x                 // Rust, and this RFC
```

[RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192), a draft, gives references Rust's meaning. A body would then follow a reference on most lines that use one. If the
meaning is Rust's, a spelling of our own helps nobody: agents write `*n`, and code that moves between the languages would change for no reason.

## Design

### The step

`*x` calls `deref` or `deref_mut`, as `x.*` does today. As in Rust it binds after a dot, so `*node.next` is what the field leads to. The
parentheses of `(*x).f` are seldom needed, since the dot follows by itself.

What is unlike Rust stays unlike it: a value that isn't `Copy` can't be moved out of a box by `*b`.

### The dot and the index

They look at each type on the way and take the first that has the member. A private member is passed over, as in Rust. A
type that leads to itself ends the search with an error, where Rust has a limit on the number of steps.

### Arguments

`&b` where a `&Point` is wanted becomes `&*b`. This happens only when the wanted type is known. For `fn kind<T: Kind>(x: &T)`, `kind(&b)` lends the box, and
the box has to implement `Kind`, as in Rust. An operand isn't followed: `b == 3` is an error that names `*b`.

RFC 0148 had two arguments against this. The reader of a call doesn't see whether the box or its value is lent. And the order of arguments can matter: for
`fn same<T>(x: &T, y: &T)`, `same(&p, &b)` is accepted and `same(&b, &p)` isn't. Both are true, and both are so in Rust. The second gives an error
and never another meaning.

### The trait

```proverb-loose
impl Deref for Named {
    type Target = Point;
    fn deref(&self) -> &Point { &self.at }
}
```

Rust's implementation would be enough. `shows`, the logic fn that says what is known of the value, gets a default that says nothing. A type whose value matters to
proofs writes it, as `Box` does. A step that isn't written still gives its fact, so `b.x` is known to be the `x` of what the box holds.

`type Needs = ();` is still written until RFC 0227 is built, which passes the permission of a reference by itself.

## Rules

| Rule | Examples |
|---|---|
| `ops.deref.coerce` | `litmus-packages/deref-as-in-rust/any-type-stops-it.reject.json`, `litmus-packages/deref-as-in-rust/argument-follows.accept.json`, `litmus-packages/deref-as-in-rust/by-value.reject.json`, `litmus-packages/deref-as-in-rust/exclusive-follows.accept.json`, `litmus-packages/deref-as-in-rust/let-and-field-follow.accept.json`, `litmus-packages/deref-as-in-rust/operand.reject.json` |
| `ops.deref.auto` | `litmus-packages/deref-as-in-rust/dot-through-two.accept.json`, `litmus-packages/deref-as-in-rust/fact-through-a-dot.accept.json`, `litmus-packages/deref-as-in-rust/index-through-two.accept.json`, `litmus-packages/deref-as-in-rust/leads-to-itself.reject.json`, `litmus-packages/deref-as-in-rust/nearest-member-first.accept.json`, `litmus-packages/deref-as-in-rust/no-such-member.reject.json` |
| `ops.deref.trait.shows` | `litmus-packages/deref-as-in-rust/fact-through-a-dot.accept.json`, `litmus-packages/deref-as-in-rust/implemented-as-in-rust.accept.json`, `litmus-packages/deref-as-in-rust/nothing-known-without-shows.reject.json` |
| `ops.deref.star` | `litmus-packages/deref-as-in-rust/moved-out.reject.json`, `litmus-packages/deref-as-in-rust/star-reads-and-writes.accept.json` |
| `ops.deref.written` | `litmus-packages/deref-as-in-rust/postfix.reject.json`, `litmus-packages/deref-as-in-rust/star-binds-after-the-dot.accept.json`, `litmus-packages/deref-as-in-rust/star-reads-and-writes.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Type inference has one more thing to try at an argument, when the wanted type is known |
| Contracts, logic and proofs | One fact for each step, as today. More steps are left unwritten, so a failed proof may be about a call that the program doesn't show. The message has to name the step |
| Ownership and permissions | `x` is held while the place is in use, as today |
| Erasure and runtime behavior | One call for each step, inlined as today |
| Modules, compilation and caching | None |
| C interoperability | None. `Ptr<T>` doesn't implement the trait |
| Diagnostics | `x.*` names `*x`. An operand and a value name `*x` |
| Trust model and Lean model | The core doesn't change. The Lean model of the type checker changes for the dot, the index and the argument |

Existing code has to be rewritten: 99 files under `std`, `litmus`, `litmus-packages` and `examples` have a `.*`, by a search of the text. `x.*` becomes `*x`, with parentheses where a dot
or an index follows and more than one step isn't meant. A tool can do it from the syntax tree.

## Alternatives

- **Keep RFC 0148.** More is visible in the text. Code that uses references would read unlike Rust on most lines.
- **Only the spelling.** `*x`, with one step for a dot and none at an argument. It keeps what RFC 0148 wanted to be visible. An agent that writes Rust would still get errors for `width(&b)`.
- **Both spellings.** Two ways to write one step help nobody.

## Prior art

Rust's [`Deref`](https://doc.rust-lang.org/std/ops/trait.Deref.html), its
[coercions](https://doc.rust-lang.org/reference/type-coercions.html) and its
[method lookup](https://doc.rust-lang.org/reference/expressions/method-call-expr.html). Rust's trait has no contract. RFC 0148 describes Zig's.

## Unresolved questions

For the owner, in [the issue](../../issues/deref-as-in-rust.md): whether an argument is followed as in Rust. Recommended: yes. The rest of the RFC doesn't depend on it.

The build goes in this order: the Lean model of the type checker, the parser with both spellings, the rewriting of existing code, the removal of `.*`, then the dot, the index and the
argument.
