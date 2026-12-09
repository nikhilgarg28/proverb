# RFC 0023: Erased functions in place of permission steps

- **Status:** proposed
- **Issue:** issues/erased-fns.md
- **Supersedes:** none

## Summary

A permission step today is a `logic fn` with a permission in its
signature: a "logic fn" that is not a term, cannot appear in a proposition,
and is never equal to another call of itself. The core gives it a statement
of its own, `step`. This RFC removes the category. A function that takes,
gives or borrows permissions and has no runtime effect is an ordinary `fn`
marked `#[attr(Erase)]`. The compiler checks that a marked function is
erasable and rejects it if not, and removes every call of it. A function
that is not marked always runs. A `logic fn` is then always pure, a term.

The core loses `step` and `core.check.step`: a call of an erased function
is a call, checked by `core.check.call`, and the signature carries an
`erased` flag that `core.check.erase` checks.

Accepting this RFC authorizes the rules of
`spec/23-proposed-erased-fns.md` and the revisions it lists. It changes the
accepted rules `logic.fn.kinds`, `logic.fn.step.results`,
`logic.fn.step.calls`, `core.syntax.steps`, `core.check.step`,
`core.syntax.functions`, `core.check.call`, `core.check.enter.pinned`,
`perm.fungible`, `perm.fungible.same.kind`, `mem.trusted`,
`mem.containers.release` and `logic.unfold.checked`. It builds on RFC
0003's roots (`perm.root`), which the owner has accepted, and on the
marker syntax `#[attr(..)]` of the macros RFC that RFC 0018 also uses.
`core.check.enter.pinned` is the name RFC 0017 gives the rule that was
`core.check.enter.deed`. Nothing here has been run: the examples are
fixtures a compiler has not yet checked.

## Motivation

The deed rules are declared today as

```
pub trusted "Split separates a combined stake" logic fn split(
    a: C, b: C, deed: Deed<C>(prior, C::join(a, b))
) -> (left: Deed<C>(prior, a), right: Deed<C>(prior, b));
```

`logic fn` says "a term of the logic", and this is not one: two calls of
`split` with equal arguments are two actions, the result is not equal to
the call, and the call may not appear in a proposition
(`logic.fn.kinds`, P0230). What `split` is, to its user, is an action that
happens at a point in the program and costs nothing at run time. A `fn`
already reads that way: a call of a function is an action, its results are
fresh, and its caller knows only its contract. What is missing is the
promise that it costs nothing, and the check that makes the promise safe.

In the core, the same split costs a statement form. `step` has its own
argument rule, its own reading for a body (reading 11 of
`issues/core-relations-readings.md`), its own clause in
`core.check.enter.pinned`, and a separate signature, while a call already
takes `needs` and binds `gives`.

## Design

### The marker

```
impl<C: ?Discard + Charter, prior: Asset<C>, old: C> Deed<C>(prior, old) {
    #[attr(Erase)]
    pub trusted "Split separates a combined stake" fn split(a: C, b: C)
        needs(Deed<C>(prior, C::join(a, b)))
        gives(Deed<C>(prior, a), Deed<C>(prior, b));
}

#[attr(Erase)]
fn halves<C: ?Discard + Charter, x: Asset<C>>(a: C, b: C)
    needs(Deed<C>(x, C::join(a, b)))
    gives(Deed<C>(x, a), Deed<C>(x, b))
{
    Deed::split(a, b);
}
```

A function is erased only if it is marked. A marked function is checked
against two rules, and rejected where either fails:

- **Signature** (`fn.erase.signature`). Parameters, results and the types
  of `needs` and `gives` entries are logical, and the result is never `!`.
  A root appears only borrowed by `&`; a type parameter that may be a root
  counts as one. It has no address.
- **Body** (`fn.erase.body`). Every local and place is logical. No loop,
  no `abort`, no static, no closure, no function address, no import, no
  accessor, no drop glue. It calls only pure logic fns and erased
  functions, and the calls among erased functions form no cycle, a call of
  a trait member counting as a call of each implementation. So it returns
  on every path, and is never recursive.

### Why the two rules are enough

Under RFC 0003 every effect a program can have goes through a root: `Abort`
to stop, `Heap` to allocate, `Globals` for global and C library state,
`Stdio`, `Fs`, `Net` and the other host roots of RFC 0019. A function with
no runtime parameter, no runtime result and no root cannot change anything
its caller or the world can observe. What remains is whether it returns:

| Channel | Excluded by |
|---|---|
| Runtime inputs and outputs | Logical parameters and results (`fn.erase.signature`) |
| Abort, allocation, global and C library state, I/O, host | No root by value or by `&mut` (`fn.erase.signature`, `perm.root`, `static.mut.globals`, RFC 0019); a shared borrow of a root reads it and changes nothing |
| A static, read or written | No static named (`fn.erase.body`) |
| Drop glue, which runs code | Only logical values, and no drop of a value with glue (`fn.erase.body`) |
| A C import, even one that lists no root | No import called (`fn.erase.body`); RFC 0019 Q3 places a C library's state under `Globals`, and an erased body calls no foreign code at all |
| An effect of another function | Only erased functions called (`fn.erase.body`), and no accessor, closure or function address through which an unmarked one could run |
| An implementation reached through a trait | A marked member's implementations are all marked and checked; the cycle check counts a member call as a call of each implementation |
| Running forever | No loop, no cycle among erased calls, and a result that is never `!` (`fn.erase.signature`, `fn.erase.body`) |
| Stack overflow, which ends the process without `Abort` | No cycle; once erased, no call remains to take stack |
| An address taken and called later | No address (`fn.erase.signature`) |

Why returning matters: erasing a call that would not return lets the caller
continue with the `gives` of a call that never finished. Without the body
rule, `fn forge() gives(Deed<C>(x, a)) { forge() }` would mint a deed once
its call is removed.

A trusted erased function has no body; what it asserts is its contract,
as any trusted declaration does. The deed rules are the trusted erased
functions of `std`; the three functions a permission record declares
(`new`, `open`, `cast`) are the specification's (`fn.erase.generated`).

### What a `logic fn` keeps

A `logic fn` never takes a permission. A permission cannot be copied or
compared, and a term can be both. It never needs one: a permission's
indices are terms in scope (`x` and `a` of `Deed<C>(x, a)`), and a
permission record's current values are its snapshot
(`types.logical.snapshot.perm`), a plain logical value. A function that
consumes or changes a permission, or proves something by borrowing one, as
`validate` does, is an erased function.

### The core

`step x.. := g<..>(a..); s` goes. Its forms of argument are the logical
arguments of a call (`a ::= t | k | &k | &mut k | &p | &mut p`), which a
call already has. An erased call is written as any call, `u := g<..>(; a..) -> (x..)`,
into a local `u` of type `()`, which then ends: chapter 13 has no call
without a destination, and this RFC adds none. For that reason an erased
body may declare locals of type `()`, which `fn.erase.body` counts as
erasable along with logical types and structs whose fields all are. `FnSig` gains `erased`, and `core.check.erase` checks an
erased signature and body on core syntax, including the absence of a cycle
among the program's erased functions. `core.check.call` takes over the
text it cited from `core.check.step`: it checks the permissions passed in
`needs`, and a permission passed by `&mut` comes back at the type the
signature names for it, or at its own type where the signature names none
(issue E6). `core.check.enter.pinned` keeps its meaning: the pinned
permission is never an argument of an erased function, in any mode, since
such a function may change its type, as `split` by `&mut` would.

The model has this shape already: `CoreSpec.Rules` checks a step with a
body as a function (`StepSig.asFn`), and its body may call only the steps
declared before it. The build replaces `StepSig` with `FnSig` and the flag.

### Runtime meaning

A program with an erased call runs as the same program with the call
removed. Its logical arguments are already erased by elaboration; with the
call removed, nothing of it is compiled.

## Rules

| Rule | Examples |
|---|---|
| `fn.erase` | `litmus-packages/fn-erase/deed-split-erased.accept.json`, `litmus-packages/fn-erase/unmarked-not-erased.accept.json`, `litmus-packages/fn-erase/impl-marker-differs.reject.json`, `litmus-packages/fn-erase/impl-marker-unmarked-member.reject.json` |
| `fn.erase.signature` | `litmus-packages/fn-erase/deed-split-erased.accept.json`, `litmus-packages/fn-erase/runtime-parameter.reject.json`, `litmus-packages/fn-erase/root-in-needs.reject.json` |
| `fn.erase.body` | `litmus-packages/fn-erase/loop-in-body.reject.json`, `litmus-packages/fn-erase/recursive.reject.json`, `litmus-packages/fn-erase/calls-runtime-fn.reject.json`, `litmus-packages/fn-erase/calls-earlier-erased.accept.json` |
| `fn.erase.call` | `litmus-packages/fn-erase/deed-split-erased.accept.json`, `litmus-packages/fn-erase/results-not-identified.reject.json` |
| `fn.erase.generated` | `litmus-packages/fn-erase/record-new-open.accept.json`, `litmus-packages/fn-erase/record-opened-twice.reject.json` |
| `core.check.erase` | `litmus-packages/fn-erase/recursive.reject.json`, `litmus-packages/fn-erase/calls-earlier-erased.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A trait member may be marked; an implementation's marker matches the member's, both ways. `Fungible::same` (RFC 0003) becomes an erased member, since its arguments may be permissions, and a call of it is never a term, for any receiver |
| Contracts, logic and proofs | A logic fn is always a term. P0230 ("a permission step where a term is needed") becomes "a function where a term is needed" |
| Ownership and permissions | Unchanged: an erased call passes and binds permissions exactly as a step did |
| Erasure and runtime behavior | Calls of erased functions are removed. A function that is not marked runs, even if it could be erased |
| Modules, compilation and caching | Erasability is in the signature, so a caller compiles against the signature alone |
| C interoperability | An erased function has no address and no C linkage |
| Diagnostics | New codes for a marked function that fails `fn.erase.signature` or `fn.erase.body` |
| Trust model and Lean model | The deed rules and memory primitives stay trusted, under a new form of declaration; `TRUST.md` lists them as trusted erased functions in place of permission steps. `CoreSpec` replaces `StepSig` with `FnSig` and `erased` |
| Memory (chapter 9, RFC 0003) | Memory steps that take a runtime `Ptr` take its logical address `p.addr` instead; a bump arena's `free` is erased only if `Allocator::free` is an erased member (issue E4) |
| Migration | Each `logic fn` with a permission in its signature becomes a marked `fn` with its permissions in `needs`/`gives`; `std/perm` and the memory primitives are redeclared; P0230's text changes. No program that does not declare a permission step changes |

## Alternatives

- **Keep `step`.** Two kinds of logic fn, two forms of call in the core.
  It costs nothing now and keeps the vocabulary this RFC removes.
- **Infer erasure.** Erase any function whose signature and body pass the
  two rules, or slice away dead logical code until a body is empty. It needs
  no marker, but whether a call runs then depends on a body, which a caller
  does not see, and a rule that misses an effect erases it silently. The
  marker makes erasure a stated choice that the rules only confirm; a
  conservative rule then rejects a few erasable functions and never erases
  a function with an effect.
- **Decide from the signature alone.** A marker-free version of the first
  rule. Same objection: an unmarked function whose signature happens to be
  logical would stop running.

## Prior art

Ghost and lemma functions in Dafny and Verus, and Verus's `proof fn` with
`tracked` arguments, are erased by mode and checked for termination. Prusti
and Creusot erase `#[ghost]` code. In each, erasure is declared, not
inferred, and the erased code is checked total. This RFC declares it with
an attribute and checks totality by the simplest rule that covers the deed
rules: no loops and no recursion.

## Unresolved questions

The decision issue is [erased-fns](../../issues/erased-fns.md). It records
six choices, each with a recommendation:

1. The marker's spelling. Recommended: `#[attr(Erase)]`, open to every
   package, unlike `Lang`.
2. Recursion in an erased body. Recommended: none for now: the erased call
   graph, trait members standing for each implementation, has no cycle. A
   measure, as `logic.fn.total` allows a logic fn, can be added later; the
   core would then check a decreasing proof at each recursive call.
3. Whether a logic fn may call an erased function. Recommended: no. A term
   may not contain an action.
4. Memory steps that take a runtime pointer, and `Allocator::free`.
   Recommended: such a step takes the logical address `p.addr`; whether
   `Allocator::free` is an erased member is decided by the memory RFC,
   and until then a bump arena's release runs a call.
5. Roots borrowed by `&` in an erased function. Recommended: allowed. A
   shared borrow cannot spend, abort or write, and `Fungible::same` and
   proofs about `Abort` need it.
6. The type of a permission passed by `&mut`. Recommended: it comes back
   at the type the signature names for it, as with `split`'s caller today,
   or unchanged where the signature names none.

Implementation, after acceptance: the model first (`CoreSpec` with
`FnSig.erased` in place of `StepSig`, the litmus corpus regenerated, the
compiler's chapter 13 checker following), then elaboration, `std` (the
deed rules and memory primitives redeclared) and codegen.
