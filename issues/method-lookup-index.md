# Method lookup scans every implementation of the receiver's type

- **Kind:** task
- **Status:** open
- **Rules:** `mod.method.outside`, `mod.method.clash`

## Goal

A dot call costs one lookup by type and method name, however many
implementations the type has.

## What happens now

`find_method` in `types/src/check.rs` walks every implementation of the
type, tests whether its receiver may match and whether its trait is in
scope, and compares each method's name. With 2,000 trait methods on one
type, type checking 10,000 dot calls takes 210 ms, against 61 ms for the
same methods inherent (`spikes/name-lookup-costs/`).

## Required behavior

An index from (type, method name) to candidate implementations, built with
the signatures; the trait-in-scope test applied only to the candidates.

## Out of scope

Which candidates are applicable: the rules are unchanged.

## How it is verified

The spike's `trait` kind within 1.5 times `inherent` in type checking;
existing method-resolution tests unchanged.

## Log

### 2026-12-05, RFC 0014

Found while measuring name lookup for RFC 0014.
