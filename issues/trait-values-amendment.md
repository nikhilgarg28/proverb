# Amendments to trait values after the language review

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0053; revising the draft RFC 0022; the build of trait values on the chapter 13 pipeline
- **Rules:** `gen.any.layout`, `gen.any.layout.marker`, `gen.any.prebuilt`, `gen.any.keys`, `gen.any.compile`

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
  parameters not bounded `Prebuilt`; `Prebuilt` allowed on logical
  parameters** (chosen).
- **(b) Count lifetime parameters as keys.** Leaves keys of other logical
  types and destructured logical values.

### Left open by RFC 0053

Where the type record's address lives in a trait value; whether `Prebuilt`
is the right name on a logical parameter; how a class on a logical
parameter is represented in the compiler. None blocks acceptance.

## Log

### 2026-12-10, owner, project thread

- A1: after an example and a comparison with Rust's `dyn`, "Okay I follow
  your recommendation": (a).
- A2: "Sure that works for me": (a), with (c) possible later.
- A3: asked whether the general rule loses expressive power; told that it
  rejects RFC 0012's `make` unless a logical parameter can be bounded
  `Prebuilt`; "sure, that works": (a) with that bound.
- Also decided, outside this RFC: the model stays opaque for the first
  build, with a transparent model designed separately; the core shape of
  the draft RFC 0022 takes the place-based open, binders by position with
  canonical bounds, and logical trait values through a place; build PR #107
  is closed and trait values are rebuilt on the chapter 13 pipeline.

### 2026-12-10, RFC 0053 (draft)

Opened with RFC 0053. The gap in A3 was first found by the review of the
draft RFC 0022 on 2026-12-08.
