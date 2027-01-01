# RFC 0229: Following a type as Rust does

- **Status:** accepted
- **Issue:** issues/deref-as-in-rust.md
- **Supersedes:** RFC 0148

## Summary

`*x` would be the value that `x` leads to, as in Rust, in place of `x.*`. A dot and an index would follow any number of types. A
reference would be followed at an argument, so `width(&b)` works for a `Box<Point>` where a `&Point` is wanted.

The owner asked for this on 2026-12-31: "we should move over to rust syntax for pointer dereference and broader deref trait - so it reads more like rust.
No point in keeping separate spelling." It reverses
[the decision of 2026-12-25](../decisions/deref-as-in-zig.md) to do what Zig does, and supersedes [RFC 0148](0148-deref.md), which was partly built. What that RFC says and this one doesn't change stays.

On 2027-01-01 the owner also agreed to following at an argument, and to arithmetic on references to numbers ([decision](../decisions/deref-as-in-rust.md)). The owner accepted the RFC the same day ([decision](../decisions/rfc-0229-accepted.md)). The new rules haven't run.

It goes with [RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192), and should be accepted and built with it. Today a parameter `n: &u32` is a name for the place and not a reference, so `*n` would be an error, and for a
`b: &Box<Point, Malloc>` the meaning of `*b` would change when RFC 0227 comes.

## Motivation

```proverb-loose
width(&b.*)         // today, for b: Box<Point, Malloc>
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

They look at each type on the way and take the first that has the member. A private member is passed over. For a method, each type is tried by value, then as `&U`, then as `&mut U`. All this is as in Rust. A search ends with an error after 128 steps, or when a type comes up again.

### Arguments

`&b` where a `&Point` is wanted becomes `&*b`. This happens only when the wanted type is known. For `fn kind<T: Kind>(x: &T)`, `kind(&b)` lends the box, and
the box has to implement `Kind`, as in Rust. An operand that is a box isn't followed: `b == 3` is an error that names `*b`.

RFC 0148 had two arguments against this. The reader of a call doesn't see whether the box or its value is lent. And the order of arguments can matter: for
`fn same<T>(x: &T, y: &T)`, `same(&p, &b)` is accepted and `same(&b, &p)` isn't. Both are true, and both are so in Rust. What decides is first the type that the result
is wanted with, and then the arguments from the left. So `let q: Both<'_, Point> = both(&b)` lends the point, where a call without that type would lend the box.

`r + 1` for an `r: &u32` works in Rust, because the number types implement `Add` for references too. Here it is a rule of its own, `ops.deref.operand`, for the operators of the built-in numbers. `a == b` and `a < b` for two references come with RFC 0227.

### The trait

```proverb-loose
impl Deref for Named {
    type Target = Point;
    fn deref(&self) -> &Point { &self.at }
}
```

Rust's implementation would be enough, without a contract. That needs two exceptions to accepted rules, for this trait alone: the contract may be left out, and the implementation may open the default of `shows`. Generic code can't open it. `shows`, the logic fn that says what is known of the value, gets a default that says nothing. A type whose value matters to
proofs writes it, as `Box` does. A step that isn't written still gives its fact, so `b.x` is known to be the `x` of what the box holds.

`type Needs = ();` is left out of this sketch. The examples write it, since RFC 0227 takes away the need for it only for references.

## Rules

| Rule | Examples |
|---|---|
| `ops.deref.coerce` | `litmus-packages/deref-as-in-rust/any-type-stops-it.reject.json`, `litmus-packages/deref-as-in-rust/argument-follows.accept.json`, `litmus-packages/deref-as-in-rust/assignment-follows.accept.json`, `litmus-packages/deref-as-in-rust/by-value.reject.json`, `litmus-packages/deref-as-in-rust/computed-in-a-let.accept.json`, `litmus-packages/deref-as-in-rust/exclusive-as-shared-follows.accept.json`, `litmus-packages/deref-as-in-rust/exclusive-follows.accept.json`, `litmus-packages/deref-as-in-rust/expected-result-decides.accept.json`, `litmus-packages/deref-as-in-rust/leads-to-itself-at-an-argument.reject.json`, `litmus-packages/deref-as-in-rust/let-follows.accept.json`, `litmus-packages/deref-as-in-rust/operand.reject.json` |
| `ops.deref.operand` | `litmus-packages/deref-as-in-rust/arithmetic-may-overflow.reject.json`, `litmus-packages/deref-as-in-rust/arithmetic-on-a-reference.accept.json`, `litmus-packages/deref-as-in-rust/arithmetic-through-two.reject.json` |
| `ops.deref.trait.shows` | `litmus-packages/deref-as-in-rust/default-not-opened-generically.reject.json`, `litmus-packages/deref-as-in-rust/fact-through-a-dot.accept.json`, `litmus-packages/deref-as-in-rust/implemented-as-in-rust.accept.json`, `litmus-packages/deref-as-in-rust/nothing-known-without-shows.reject.json` |
| `ops.deref.auto` | `litmus-packages/deref-as-in-rust/dot-through-two.accept.json`, `litmus-packages/deref-as-in-rust/fact-through-a-dot.accept.json`, `litmus-packages/deref-as-in-rust/index-through-two.accept.json`, `litmus-packages/deref-as-in-rust/leads-to-itself.reject.json`, `litmus-packages/deref-as-in-rust/nearest-member-first.accept.json`, `litmus-packages/deref-as-in-rust/no-such-member.reject.json`, `litmus-packages/deref-as-in-rust/reference-implements-too.accept.json` |
| `ops.deref.limit` | `litmus-packages/deref-as-in-rust/ever-larger-types.reject.json`, `litmus-packages/deref-as-in-rust/leads-to-itself-at-an-argument.reject.json`, `litmus-packages/deref-as-in-rust/leads-to-itself.reject.json` |
| `ops.deref.star` | `litmus-packages/deref-as-in-rust/moved-out.reject.json`, `litmus-packages/deref-as-in-rust/star-reads-and-writes.accept.json` |
| `ops.deref.written` | `litmus-packages/deref-as-in-rust/postfix.reject.json`, `litmus-packages/deref-as-in-rust/star-binds-after-the-dot.accept.json`, `litmus-packages/deref-as-in-rust/star-reads-and-writes.accept.json` |

`ops.deref.limit` has only refused examples, because all it does is refuse. The examples are paper examples.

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

None.

The build goes in this order: the Lean model of the type checker, the parser with both spellings, the rewriting of existing code, the removal of `.*`, then the dot, the index and the
argument.
