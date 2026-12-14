# Compile trait values with dictionaries

- **Kind:** design
- **Status:** later
- **Blocks:** nothing
- **Rules:** `gen.any.compile`, `elab.dictionary`

## Problem

Trait values are compiled by specializing each destructure for every witness
list the program constructs (decision 14 in
[trait-values](trait-values.md)). That costs code size and needs the whole
program. RFC 0012 first proposed dictionaries: one address per trait of each
binder's bound, and destructured code compiled once.

## What it needs

- Runtime-sized stack slots in erasure and in the C, LLVM and Cranelift
  backends, for locals of a hidden type.
- A mode of the generic compiler without a per-instance adapter, for generic
  functions reached with a hidden type.
- A dictionary layout: members, supertrait and associated-type dictionaries,
  layout and drop of the hidden type.

`gen.any.prebuilt` already makes every such dictionary a constant or one
another trait value refers to, so the change would accept and reject the same
programs.

## Log

### 2026-12-07, deferred
- Recorded when the owner chose specialization per witness for the first
  implementation, with dictionaries later.

### 2026-12-10, RFC 0053
RFC 0053 (accepted) adopts member tables read from the trait value as the
compilation of trait values (`gen.any.compile`), on the shared bodies built
for generic functions. What this issue planned is now the accepted rule;
its remaining detail is the table and record layout, left to the build.
