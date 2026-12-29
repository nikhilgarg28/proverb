# 194. Proposed: probes, `...` and `todo!()` (RFC 0194)

**Every rule in this chapter is proposed by
[RFC 0194](../design/rfcs/0194-probes-and-unwritten-parts.md). None is
accepted and none is implemented.** The last section lists the accepted
rules that change if the owner accepts it.

## A proof the implementation writes

r[mod.spec.hole]
`...` is a token of its own. In a spec it stands for one proof that the
implementation writes. It is written in one of two places:

- after `by`, in `prove!(P) by ...` and in `e by ...`
  ([ops.by](37-proposed-proof-slots.md));
- as a whole argument of a call, or a whole entry after `#`
  ([fn.contract.explicit](04-functions.md)), where a proof is due.

The proposition to be proved is fixed without the hole: `prove!(_) by
...` is an error, and so is a hole whose proposition depends on
something that only the hole could settle.

A hole is written only in a body in a spec: the body of a run-time
function, or of a logic function whose result is a proof. It is not
written in a signature, in a logic function with another result, in a
default body of a trait, in a constant, in a `trusted` function, inside
a proposition, in the proof given to another `by`, or anywhere outside a
spec. `..` keeps its meanings: a range, the rest of a pattern, and the
fields of a struct that the spec does not list (`mod.spec.fields`).

```
let r = get(&m, k);
prove!(r === Some(v)) by ...;        // the implementation gives the proof
let x = read_at(xs, i, ...);         // and here, the proof of i < length(xs)
```

r[mod.spec.hole.fill]
A function of a spec whose body has a hole is *open*: the implementation
writes the whole function again, with a proof in place of each hole. The
two are compared as syntax trees, from the first attribute to the
closing brace. White space and comments are ignored. The copy has no
visibility (`mod.spec.restate`), and that is not a difference. A member
of an `impl` is copied in a block with the same head, as an open member
is. The comparison is on the source as written, once the enclosing
modules are selected and before anything inside the function is
(`cfg.selection`). Everything else is the same, names of parameters and
locals included, except that each `...` in the spec faces one proof in
the copy. The first difference is an error, shown at both places. A copy
that still has a hole is an error at the hole.

What fills a hole is what may stand there in ordinary code. After `by`
that is `_`, a proof, or a procedure or strategy, as
[logic.prove](05-logic.md) and [ops.by](37-proposed-proof-slots.md)
allow. As an argument or an entry it is an expression for a proof of the
hole's proposition, such as `prove!(_) by linear`. In each place it is
logical code: it runs nothing, moves nothing, and cannot leave the
function. It may name private items of the implementation. It does not
affect the type of anything outside it, and what it declares ends with
it. An attribute such as `#[decreases]` cannot be added in the copy: a
proof by recursion goes in a private lemma that the hole's proof calls.

The completed copy is the function's one body. A hole adds no
assumption: what is known after it is what the same statement with a
written proof gives.

In a module with no active implementation (`mod.spec.complete`), the
body in the spec is checked with each hole taken as proved, and each
hole is reported with the module. Such a module is incomplete, so
nothing is built or run from it.

## Probes

r[test.probe]
`#[probe]` marks a function that is checked and never runs. It is a free
`fn` of a module, with a body, no visibility, no written result and no
`gives`. It is not `extern`, `trusted`, a logic function, an accessor or
a test. It may have generic parameters, ordinary parameters, bounds and
`needs`. Its body has at least one `prove!(P)` with a written
proposition, outside nested functions and closures; a probe with none is
an error at its name.

A probe's body is checked as any function's is, so each `prove!` in it
holds for every argument that meets its `needs`, on each path that
reaches it. It holds from the contracts of what the body calls, not from
their bodies.

A probe is checked wherever the module's functions are: by a check, a
build and a test run. It is not under `cfg(test)`. No code is generated
for it. Nothing may name it, so no caller learns anything from it.
`#[cfg]`, `#[cfg_attr]` and `cfg!` are not written on a probe or in it,
and `#[cfg_attr]` does not supply `#[probe]`. This is checked on the
source as written, before anything in the probe is selected. A module
may still be selected as a whole.

```
#[probe]
fn overwrite(m: &mut [Slot], k: u32, a: u32, b: u32) needs(@(!full_for(snap!(m), k))) {
    put(&mut m, k, a);
    prove!(!full_for(snap!(m), k)) by ...;
    put(&mut m, k, b);
    let r = get(&m, k);
    prove!(r === Some(b)) by ...;
}
```

r[test.probe.closed]
In a probe written in a spec, everything outside the holes is closed as
the spec's signatures are
([mod.spec.closed](51-proposed-module-specs.md)): it is an error for it
to select a declaration, import or trait implementation written inside
an implementation. An `unfold!` or a name in `names!` there opens only
what a signature in the spec could open
([mod.spec.final](51-proposed-module-specs.md)). The probe's own
parameters, locals and nested declarations count as written in the spec,
in the copy too. What fills a hole is not limited so.

A probe may name a logic function that the spec declares without a body.
What such a claim or condition means is then only what the spec's
contracts and lemmas say about that function.

## Code that is not written yet

r[ops.todo]
`todo!()` is an expression of type `!`, written where code is not ready.
When it is reached, the program writes `not written yet` and the source
location to standard error, and ends as `abort!()` does
([ops.abort](06-operations.md)). As it never returns, it meets any
result type and any `gives`.

It needs no permission. It calls `std::ops::todo`, a trusted function
that nothing else may name. It is written only in code that runs: not in
a logic function, a contract or a proof, not in a probe, and an
evaluation at compile time that reaches it is an error. A proof that is
not ready has no such form.

Each `todo!()` is a warning. Parameters are not reported as unused in a
function whose body has one. A statement after it in the same block is
never reached, which is an error as elsewhere (`ops.reachable`). A build
with `--release`, of a program, a library or tests, is an error while
selected code of any package in it has one, whether or not that code can
be reached, and the error lists each. A check only warns.

```
fn half(x: u32) -> (r: u32) gives(@(r + r === x)) { todo!() }
```

## Rules revised on acceptance

| Rule | Revision |
|---|---|
| `syntax.lex.tokens` | `...` is one token |
| `syntax.expr` | `...` may follow `by`, and may be an argument in a call |
| `syntax.attr` | Add `#[probe]`, with no arguments |
| `builtin.syntax`, `syntax.expr.builtin` | Add `todo!()`, with no arguments |
| `mod.spec.items` | A function whose body in the spec has a hole is open |
| `mod.spec.final` | A complete item is still written once. A function with a hole is not complete |
| `mod.spec.restate` | A function with a hole is written again under `mod.spec.hole.fill`, which allows no renaming |
| `mod.spec.complete` | A missing copy is reported at the function in the spec |
| `perm.root`, `ops.abort.authority`, `overview.aborts` | `todo!()` is a second way to end the process, without `Abort`, which a release build does not have |
| `logic.prove`, `ops.by` | `...` may stand after `by`, in a spec |
| `cfg.placement`, `cfg.helpers` | Not written on a probe or inside one |
