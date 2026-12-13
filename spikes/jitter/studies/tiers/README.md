# One native caller, two implementations, two source versions

Run `cargo run --release --locked` with Rust 1.97+ on Linux x86-64.
This is a standalone mechanism experiment using cranelift-jit 0.138.0.
No Proverb checkout is required.

We compile foo(x) = bar(x) + 1 once. It receives a hidden pointer to a
version record, loads the entry address at offset zero, and calls it
with the version pointer and x. The same caller serves both versions.

1. In version 1, a Rust interpreter executes Mul(2).
2. Compile that bytecode to native code and change version 1's entry pointer.
3. In version 2, the interpreter executes Mul(3), Add(4).
4. Compile version 2 and change its own pointer. Check version 1 again.

This uses wrapping u32 arithmetic for a tiny custom instruction set.
It tests the same ABI in both tiers, including an interpreted callee
reached from a native caller. It does not implement the Proverb language,
a cache or a scheduler. There is one replaceable callee, one scalar ABI,
and no concurrent execution. All code is retained until every call is done.
Concurrent publication would require synchronization and lifetime management.

The timing covers creation of a fresh function in a warm JITModule,
lowering two instructions to CLIF, code generation, and finalization per
function. It excludes compilation of the caller, the Proverb frontend,
caching, execution and process startup. The 50 warmups and 1000 samples
use distinct constants. It is not a measurement of end-to-end edit latency.
