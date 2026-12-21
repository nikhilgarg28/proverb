# Jitter

Jitter is a standalone Rust workspace for demand-driven native execution.
The engine currently targets Linux x86-64 and LLVM 19. The store builds
independently. Neither crate depends on the Proverb compiler.

## Build and test

From this directory, use stable Rust with the LLVM 19 shared library on the
loader path. The engine loads LLVM when it creates its first ORC session
in a process. It tries `libjitter-orc-19.so`, `libLLVM.so.19.1` and
`libLLVM-19.so` in order. It resolves
the required symbols and checks the major version before registering the
target. In isolated mode only the worker needs ORC. The optional demo
compiler and unit tests also require `libLLVM-19.so` on the linker path
because the demo emits LLVM objects directly.

```sh
cargo build --locked -p jitter
cargo test --locked --workspace
cargo test --locked -p jitter-store
cargo run --locked --features demo --example embed
```

The [embedding example](examples/embed.rs) runs two isolated calls and
prints `main(20) = 42` and `main(0) = 7`. It uses an in-memory store.

The [fixture CLI](../spikes/jitter/README.md) exercises the engine with a
small unary language. Run its integration suite with
`cargo test --locked --manifest-path ../spikes/jitter/Cargo.toml`.
The optional `demo` feature provides the example compiler.

## Optional smaller ORC runtime

For frequent fresh launches, build a private shared library from LLVM's
static archives. This keeps the linker and x86 target that LLJIT uses
and limits exports to the C bindings in `src/orc/api.rs`. On Debian 13
use `llvm-19-dev`, GNU g++ and binutils, Python 3 and the zlib and zstd
development packages. From this directory run

```sh
python3 build-orc.py "$PWD/target/orc"
export LD_LIBRARY_PATH="$PWD/target/orc${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
```

Rebuild after changing the bindings. The script verifies the dynamic
exports before replacing the library. If the loader opens the library
but a symbol or version check fails, Jitter reports the error. Remove
the directory from the loader path to return to system LLVM. The
demo feature and unit tests always use full LLVM for ORC and code
generation so the two share one target registry.

## Embedding

1. Pin an immutable [Revision](src/revision.rs) or construct a
   [Program](src/lib.rs). Supply a symbol name, immutable input and
   environment digest per function. Include all compilation dependencies,
   including imported ABIs, in that input or environment.
2. Implement [Compiler and Codegen](src/lib.rs). Give each a versioned
   identity. Supply relocatable objects defining `jitter_body_NAME` and
   importing `jitter_call_NAME`. The image also binds the SysV functions
   `memcpy`, `memmove` and `memset` and the compiler runtime's 128-bit
   division helpers `__udivti3`, `__divti3`, `__umodti3` and `__modti3`.
   Objects refer to these by name. The image resolves the addresses locally
   without requesting IR or looking up arbitrary process symbols.
   An isolated guest can call the non-returning SysV function
   `jitter_abort(uint64_t payload)`. Its child reports the opaque payload,
   then aborts. `Image::run` returns a `TestAbort` error after child exit.
   The embedding compiler interprets the payload. This symbol is absent
   from in-process execution.
   An isolated revision can also declare aligned zero-initialized storage
   through `Revision::zeroed` and initialized bytes through
   `Revision::initialized`. The host validates all declarations before launch.
   Use `Initializer::new` for ready bytes and `Initializer::deferred` for
   data whose producer can retain the validated revision. Concurrent
   readers share the first result, including a failure. A payload with a
   different length from its declaration fails before transmission.
   On the first link that imports initialized bytes, ORC requests them from the
   pinned revision and publishes one aligned address in that process.
   After a child reports a successful link, the host can promote the
   exact object it validated for that child. It passes a private socket
   before streaming the symbol and object, so a large payload can drain
   while the host writes. The template consumes the bytes only for that
   symbol during synchronous prelink and reports the linked name before
   accepting another fork. It loads missing data independently.
   Later children inherit the parent's allocations by copy on write.
   Table bytes and relocation lists travel only on first import. The worker
   builds a data-only ELF object whose relocations import lazy call gates.
   ORC resolves those imports after the generator returns. ORC cannot
   load a segment aligned beyond a page. For tables aligned above 4096
   bytes the worker prebinds their gates and patches the allocation on
   first use. Each relocation names a revision-local function
   and specifies a byte offset. The offsets are ordered and disjoint.
   The driver checks those names together before starting a worker.
   The image writes lazy gate addresses, so linking a table never
   materializes a function body. Both use one namespace. Objects import
   these regions by name as
   `jitter_data_NAME`. Import checking uses the pinned declarations even
   on native cache hits. Addresses are local to a process. The revision identity
   and the inputs of dependent objects must cover each region's layout.
   Host entries take and return a single
   unsigned 64-bit value. The embedding compiler owns signature agreement
   for internal calls and must validate the revision before execution.
3. Start a [Service](src/engine.rs) in a Tokio runtime. Pass its client
   to a [Pool](src/isolate/mod.rs) and supply an executable that dispatches
   `--image-worker` immediately after exec. The worker runs single-threaded
   with a trusted host socket on stdin. Prepare an image, run individual
   entries, then drop images before shutting the service down.
   `Service::start` gives each shard a thread. For an isolated runner
   with a multi-thread Tokio runtime and timers enabled,
   `Service::start_on_host` runs those same queues as tasks. Keep
   synchronous ORC callbacks off the runtime threads in this mode.
4. Use [jitter-store](store/src/lib.rs) for storage. Open one store handle
   per private local cache directory and share it across compiler queries
   and native requests. Give each stage a separate versioned namespace.
   Keep transactions short and revalidate inputs before using cached results.
   See the [storage contract](store/README.md). The engine omits persistent
   backends by default. Proverb enables Gravel and LMDB through the store crate.

An embedder that replaces the compiler service on each revision can keep
one `isolate::ImageFactory` on the same runtime. Its `prepare` method
forks a fresh image for the supplied pool and snapshot. Only the blank
worker survives between requests. Changing the executable path, timing
mode or address-space limit starts a new worker. Keep the executable at
that path and its environment fixed for the lifetime of the factory.

To overlap ORC initialization with compilation, optionally call
`ImageFactory::prestart(executable, &limits, timed)` before constructing
a pool. It returns true when it launches a worker. The call sends only
the memory limit, timing mode and an empty list of roots. The next
acquisition waits for readiness under its usual timeout, discarding a
dead or incompatible process. Until acquisition there is no revision
and no guest code can run. Dropping the factory reaps an unused worker.
An early launch costs memory and CPU even if compilation fails.

For successive revisions use `ImageFactory::prepare_revision` with
no initial roots. Call `Image::detach` on an exclusively owned image
after the children have finished, before shutting down the old service.
It drains promotion and returns an optional single-use `Base` with no
compiler references. Pass this to the same factory on the same runtime.
Implement `Revision::retained` only for inputs known to agree with
`resolve`. Its default declines reuse.

A live base must match the build and factory. Every installed function
needs an identical input and environment. Imported functions must still
exist. Zeroed storage, initializer layouts, relocation targets and bytes
of materialized initializers must agree. A failed check prevents inheritance.
A transferred template is frozen. Children link other bodies privately.
An image can keep up to 8 MiB of private object names and bytes for
repeated requests in that revision. None of those bytes transfer with
the base. No operation rewrites a linked gate.

The scheduler serves queued demand before queued prefetch. When every
slot on a shard is busy, the next demand can still join an in-flight
request for the same artifact, including a prefetch. Both callers receive
the same success or failure. A distinct demand waits at the head of the
queue until a slot opens. This holds at most one additional job per shard
outside the bounded channels. If demand joins before a compiler request
is dispatched, a cache miss goes to the compiler at demand priority.
An already dispatched compiler request keeps its priority and runs once.

A test that exhausts its budget returns an error carrying
[`isolate::TestTimeout`](src/isolate/mod.rs). The budget starts after
the pool admits the request and includes work on demand. A timeout
leaves the parent available for subsequent tests. Startup and linking
errors have their own diagnostics.

Language-specific checks, report encoding and decisions about AOT fallback
belong to the embedding driver. See the [Proverb adapter](../compiler/crates/driver/src/jit.rs)
for a second consumer.

## Packing and cache ownership

On a native miss the host looks up the function's [IR slot](store/README.md#publishing-erased-ir).
Return one complete record from `Compiler::compile`. The service publishes it
to the same store as native objects. The compiler owns the record format and
its identity. The store owns transactions and checksums. An eager producer
can use the same slot without linking the execution engine.

A backend that recognizes an incompatible or malformed record can attach
`jitter::InvalidIr` as error context. Only a cached record with this marker
triggers a fresh compiler request. Jitter releases the codegen permit first.
An error on fresh input, a regular backend error or a guest failure propagates
without retry.

### Native startup reads

For a new image, call `Service::preload` with a stable entry digest before
cloning clients. Call `finish_preload` after the first run. The previous
launch supplies at most 16 native keys. One optional batch overlaps setup
and retains at most 64 KiB per object until the launch ends. Demands never
wait for that batch. They recompute the full current key and validate the
object as usual. Missing, stale, late or invalid results use the ordinary
scheduler. Prefetches and later runs use the scheduler directly.
