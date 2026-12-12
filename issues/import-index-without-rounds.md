# The import index is built in repeated whole-package rounds

- **Kind:** task
- **Status:** later
- **Rules:** `mod.use`, `mod.use.glob`

## Goal

Imports are resolved per module, in parallel, by following each named
path to its declaration, with cycle detection.

## What happens now

`ImportIndex::build` in `resolve/src/imports.rs` resolves every import of
the package in rounds until nothing changes, on one thread. Rounds are
needed for glob imports and glob re-exports, whose bindings depend on
other imports. On the spike's package, resolution takes 8.8 ms with
qualified paths, 26 ms with named imports, 112 ms with globs and 510 ms
with a facade of glob re-exports (`spikes/name-lookup-costs/`).

## Required behavior

If RFC 0014 removes glob imports, the rounds go: a named import or
re-export is resolved by following its path, and a cycle of named
re-exports with no declaration is an error, as `mod.use` already says.

## Out of scope

Module cycles in general (a later section of RFC 0014).

## How it is verified

The spike's `named` kind within 1.5 times `qualified` in resolution.

## Log

### 2026-12-05, RFC 0014

Raised with RFC 0014's section on name lookup; waits for its decision on
globs.

### 2026-12-10, RFC 0050

Carried to `main` with RFC 0050, which takes over RFC 0014's item G1. The
text above is unchanged from pull request #95. The file is now
`compiler/crates/resolve/src/imports.rs`. Waits for RFC 0050's decision.
