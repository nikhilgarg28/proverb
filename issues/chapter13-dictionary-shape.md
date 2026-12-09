# Shape of development dictionaries for chapter 13 erasure

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's decision of 2026-12-09 (option A, witness tables)
- **Blocks:** dictionary passing in `erase::chapter13` (development builds)
- **Rules:** `gen.compile`, `elab.dictionary`, `elab.specialize`

## Question

Chapter 13 erasure specializes today. The owner chose (2026-12-09) to port
development dictionaries to it as well. G3 in
[core-generics-choices](core-generics-choices.md) says dictionaries exist
to reduce compilation work, and may keep indirect calls and run-time layout
handling. What should a dictionary be?

## Options

**A. Witness tables (recommended).** One compiled body per generic
function. Each type parameter passes a value witness: size, alignment, and
how to copy, move and drop a value; generic structs and enums get their
layout at run time from their arguments' witnesses. Each trait bound
passes a table of the impl's runtime members. A local of parameter type
lives in a stack slot whose size is known only at run time. The IR gains a
dynamic stack slot, byte-offset projections and a sized copy; the three
backends and the Lean IR interpreter learn them. Compile work per instance
is one small entry adapter, so it does what G3 asks.

**B. Port the old design.** The old `erase/src/dictionary.rs` compiles one
shared control-flow body per generic function, and turns every statement
that touches a value of parameter type into a callback compiled for each
instance; the instance adapter owns typed slots and passes pointers. No new
IR forms. But each instance still compiles most of the body as callbacks,
so it saves little compile work over specialization.

## Log

### 2026-12-09, PR #132
Raised by the erasure thread after the owner chose to port dictionaries.
Erasure keeps specializing in both profiles until this is decided.

### 2026-12-09, PR #132
The owner chose A: witness tables, one compiled body per generic function,
with run-time layout from value witnesses and a member table per bound.
