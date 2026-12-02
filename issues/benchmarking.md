# Benchmarks as part of the language tooling

- **Kind:** design
- **Status:** later

## Scope

Benchmarking built in, at least as good as Go's.

## Ideas to examine

- A `bench` function run by the test tool, which sizes the run itself and reports time per operation with a spread.
- Allocations per operation, exactly and at no cost to design: allocators are passed as values, so the tool passes one that counts. No global hook is needed.
- The same for I/O: the tool passes a runtime that counts or simulates.
- A scope that measures the statements inside it with hardware counters (instructions, cycles, cache misses, branch misses): `using m = counters.measure() { .. }`. `Scope::exit` takes `&self` and returns nothing, so where the reading goes needs a design ([scope-exit-value](scope-exit-value.md)); the counters are an operating system resource and so come through the runtime argument, as all I/O does.
- Instruction counts as a reported unit, since they vary far less than time.
- Comparison of two runs with a statistical test, in the tool.
- A way to stop the compiler from optimizing a benchmark's result away.
- Whether a contract could bound a function's allocations, given that a counting allocator has a model.

## Questions it must answer

- What is language, what is the test tool and what is library.
- What works off Linux.

## Log

### 2026-11-30, conversation with the owner

Raised by the owner.

### 2026-12-02, Scope Needs companion

The current work is deliberately narrowed to a block timer and an allocation-counting wrapper using Scope::Needs (RFC 0005 companion patch). Broader benchmark scheduling, profiles and hardware counters remain deferred. Counts cover only operations through the wrapper, not all process allocations.
