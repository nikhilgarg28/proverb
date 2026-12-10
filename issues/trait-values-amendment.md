# Amendments to trait values after the language review

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-10, accepting RFC 0053 (PR #166)
- **Blocks:** acceptance of RFC 0053; revising the draft RFC 0022; the build of trait values on the chapter 13 pipeline
- **Rules:** `gen.any.layout`, `gen.any.closed`, `gen.any.keys`, `gen.any.construct`, `gen.any.held`, `gen.any.compile`

## Question

RFC 0012 was accepted on 2026-12-07. A review on 2026-12-10 against the
language as it then stood (shared bodies with member tables, the finite-types
relation, `using` keys of any logical type) raised three choices.
[RFC 0053](../design/rfcs/0053-trait-values-amendment.md) writes out the
option the owner chose for each. Should it be accepted?

## Decisions

### A1. How trait values are compiled

- **(a) Member tables read from the value; each destructure compiled once**
  (chosen). Packages compile separately. A method call under a destructure
  is an indirect call.
- **(b) One copy of each destructure per witness list** (RFC 0012, decision
  14). Direct calls; needs the whole program.

### A2. How a body's layout is checked

- **(a) Inferred, by the finite-types relation** (chosen). No declaration
  on the holder.
- **(b) Declared with `#[derive(LayoutIndependent(T))]`** (RFC 0012).
- **(c) Inferred, with the marker as an optional assertion.** Can be added
  later.

### A3. What a trait value may hide

A soundness gap: a generic function's lifetime parameter is not a `using`
key, so `gen.any.keys` lets it hide one.

```
fn wrap<k: Lifetime>(r: Ref<k, Set<u32>>) -> AnyShow {
    AnyShow(Box::new(Keep { r, n: 0 }))          // accepted by RFC 0012
}

fn leak(v: &mut Vec<AnyShow>, set: &Set<u32>) {
    using r = set.lend();
    v.push(wrap(r));                              // the key of r is hidden in v
}
```

- **(a) One rule on local names: `using` keys, destructured names, and
  parameters not bounded `Closed`; `Closed` allowed on logical
  parameters** (chosen).
- **(b) Count lifetime parameters as keys.** Leaves keys of other logical
  types and destructured logical values.

### A4. Which names are open (after the review of the first draft)

The first draft listed the local names. The review found that a closure's
lifetime parameter (`life.scope`), a trait's `Self`, and a call result equal
to a key were not on the list.

- **(a) Every type, const and logical variable is open unless it is a
  `Closed` parameter or a logical result its function declares
  `Closed`** (chosen).
- **(b) The same with no `Closed` on results.** An allocator identity
  created at run time could never be hidden.
- **(c) Keep a list and extend it.**

### A5. Hiding a destructured type under another trait

`impl<T: Show> Describe for T` lets a destructured `S: Show` satisfy
`Describe`, but no static `Describe` table exists for it.

- **(a) Only under traits of the bound it was destructured with, and their
  supertraits** (chosen).
- **(b) Any trait it satisfies,** with a table built at run time.

### A6. `Closed` on a trait method's own parameters

- **(a) Rejected** (chosen): a method reached through a table has one
  compiled body.
- **(b) Allowed, callable only on a concrete receiver.**

### A7. The name of the class

`Prebuilt` describes dictionaries built ahead of time; the class now also
bounds logical parameters and results, which have none.

- **(a) `Closed`** (chosen), with the rule renamed `gen.any.closed`.
- **(b) Keep `Prebuilt`.** Others considered: `Static`, `Unscoped`,
  `Escapable`, `Standalone`, `Durable`.

### Left open by RFC 0053

Where the type record's address lives in a trait value; how a class on a
logical parameter or result is represented in the compiler; compiling a
declaration per `Closed` argument list while sharing its other
parameters. None blocks acceptance.

## Log

### 2026-12-10, owner, project thread

- A1: after an example and a comparison with Rust's `dyn`, "Okay I follow
  your recommendation": (a).
- A2: "Sure that works for me": (a), with (c) possible later.
- A3: asked whether the general rule loses expressive power; told that it
  rejects RFC 0012's `make` unless a logical parameter can be bounded
  `Closed`; "sure, that works": (a) with that bound.
- Also decided, outside this RFC: the model stays opaque for the first
  build, with a transparent model designed separately; the core shape of
  the draft RFC 0022 takes the place-based open, binders by position with
  canonical bounds, and logical trait values through a place; build PR #107
  is closed and trait values are rebuilt on the chapter 13 pipeline.

### 2026-12-10, RFC 0053 (draft)

Opened with RFC 0053. The gap in A3 was first found by the review of the
draft RFC 0022 on 2026-12-08.

### 2026-12-10, fresh review of the first draft, and owner

A separate review session read the first draft and reported 14 findings.
Four needed design changes: closure parameters and other bindings missing
from the list of local names; three accepted programs whose tables were not
statics; a trait's `Self`; and "mentions" not defined under aliases. The
owner then chose A4 (a), A5 (a) and A6 (a) on decision cards. The RFC was
revised to those and to the remaining findings. The revised text has not
had a second fresh review.

### 2026-12-10, owner, project thread (A7)

"prebuilt as name isn't resonating with me even now. What else can we
call it? Closed?" and, after the candidates were listed, "let's do closed."

### 2026-12-10, owner, project thread (acceptance)

"Yes I accept it - please start building it now." RFC 0053 is accepted.
Chapter 23 carries the revised rules, `gen.any.prebuilt` is renamed
`gen.any.closed`, `gen.any.layout.marker` is removed, and the decided cases
listed in the RFC are changed. The points under "Left open by RFC 0053"
remain for the build.
