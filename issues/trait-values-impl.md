# Implement trait values

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `gen.no-dyn`, `core.syntax.none`, `gen.any.type`, `gen.any.layout`, `gen.any.layout.marker`, `gen.any.class`, `gen.any.model`, `gen.any.held`, `gen.any.construct`, `gen.any.prebuilt`, `gen.any.keys`, `gen.any.destructure`, `gen.any.destructure.fresh`, `gen.any.scope`, `gen.any.fn-address`, `gen.any.no-impl`, `gen.any.compile`

## Goal

Implement RFC 0012 in the order its implementation sequence gives: the Lean
core first, then the compiler's core checker against it, then elaboration
and compilation.

## Required behavior

1. **Lean core.** An existential type with one or more type binders and
   bounds, its introduction (the constructor) and a statement-level
   elimination that binds fresh type variables for a block; the scope rule;
   opaque snapshots; soundness extended to them. Core litmus programs on
   both sides of each rule. `spikes/any-lean` may guide this but nothing may
   depend on it.
2. **Core checker** in the compiler, checked against the Lean core.
3. **Elaboration:** the constructor and pattern, the scope and freshness
   rules, `gen.any.layout` and its marker, `gen.any.prebuilt`,
   `gen.any.keys`, `gen.any.held`, with diagnostics per
   `design/diagnostics.md`.
4. **Compilation** with dictionaries (`gen.any.compile`).

## Out of scope

`Some<|S: B| Body>`, tuple structs in general, type-equality tests and
downcasting, frame-local dictionaries, inline storage: each needs its own
design first.

## Verification

Each stage: `cargo xtask check`, the Lean suite, `cargo test --workspace`,
and `cargo xtask diff-core` where elaboration is touched. Weaken each new
rule and show a test notices. The package cases in
`litmus-packages/trait-values` become executable as the stages that read
them land.

## Log

### 2026-12-07, after acceptance of RFC 0012
- Opened when the owner accepted RFC 0012 and asked for a build PR. The
  first build PR starts with stage 1.

### 2026-12-07, stage 1, first slice
- The Lean core has the existential type, its introduction and a by-value elimination, with the checks of `gen.any.construct`, `gen.any.destructure`, `gen.any.destructure.fresh`, `gen.any.scope` and `gen.any.class`, interpreter support and 19 core litmus programs. See `lean/LOG.md`.
- Least committal choice: equality of trait value types in the core is syntactic, and elaboration chooses binder names. This does not change any rule.
- Still to do in stage 1: destructuring through `&` and `&mut`, logical binders, and `gen.any.held` in the logic. Exporting the new programs to `litmus-core` waits for stage 2.

### 2026-12-07, build PR #107
- Stage 1 (Lean): by-value and borrowed destructures (`existOpen`, `existOpenAt`, a payload hold the body releases; at the release of an exclusive one the trait value is a new term), and `gen.any.fn-address`. 28 trait value core programs, exported to `litmus-core`.
- Stage 2 (Rust core): the same forms and checks; `cargo xtask diff-core` agrees on all 1052 core programs. Least committal choice kept: trait value types are compared syntactically, with binder names chosen by elaboration from the type alone.
- Stage 3 (front end): parsing, names, types and elaboration of trait value types and aliases, `Any(..)`/`Alias(..)`, `let`/`match` destructures by value, `&` and `&mut`, nested in a payload; `gen.any.layout` and its marker (P0241), `gen.any.prebuilt` (P0240), `gen.any.scope` (P0239), `gen.any.no-impl` (P0242), `gen.any.destructure.fresh` (P0101). std's `Ref` and `RefMut` declare `LayoutIndependent(T)`.
- Stage 4: decision 14 (C now, A later): every destructure is specialized per witness in every profile. Source programs run on C, Cranelift and LLVM in both profiles.
- Still to do: logical binders (Lean, both cores, front end); `gen.any.keys`; `gen.any.held`; `gen.any.model` facts beyond the fresh term at release; a source diagnostic for a use of a place while a destructure holds it (the core rejects it); `gen.any.fn-address` from source waits for function pointers in elaboration; the ten package cases that need syntax not yet parsed.
