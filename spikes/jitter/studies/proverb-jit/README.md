# Lazy native execution for Proverb

This standalone experiment runs trusted, single-file Proverb programs on Linux x86-64. It uses the real frontend, proof checker, erased IR, ABI, layouts and Cranelift lowering. It keeps all program artifacts in RAM. It never links or writes user executables.

## Run

After following the build instructions below, run these commands from the prototype directory.

```sh
./target/release/proverb-jit
./target/release/proverb-jit --bench
./target/release/proverb-jit samples/fibonacci.prvb samples/fibonacci.prvb
./target/release/proverb-jit --prioritize=cold samples/v1.prvb
printf '%s\n' samples/v1.prvb samples/bad.prvb samples/v2.prvb | ./target/release/proverb-jit --stdin
```

With no arguments it runs the embedded four-step demo. Paths on the same command line share one session. In stdin mode, send one file path per line to re-read it after each edit. EOF ends the session. Invalid source reports a diagnostic and stdin mode can continue. Only use trusted examples. There is no sandbox, timeout or recovery from native aborts.

## Build from source

Use a temporary directory with the prototype beside a checkout named proverb. Run the following from this study directory. The paths in Cargo.toml and the Rust module attributes depend on this layout. The experiment uses private backend interfaces from commit 4c7bf5e00be8aa30c0c966a4b3dfc72defdd35cf. Tested with Rust 1.100.1 and Cranelift 0.138.0.

```sh
d=$(mktemp -d)
mkdir "$d/proverb-jit"
cp -R Cargo.toml Cargo.lock src samples "$d/proverb-jit/"
git clone --no-checkout https://github.com/nikhilgarg28/proverb.git "$d/proverb"
git -C "$d/proverb" checkout --detach 4c7bf5e00be8aa30c0c966a4b3dfc72defdd35cf
cd "$d/proverb-jit"
cargo test --release --locked
cargo run --release --locked -- --bench
```

## How to read the demo

1. The first call compiles main, choose and double. The untaken cold branch gets a stub but its body remains uncompiled.
2. Running identical source reuses the verified image and native code.
3. Changing double from multiplication by 2 to multiplication by 3 recompiles only double. The existing choose calls the new body. The result changes from 41 to 61.
4. Reverting restores 41 from the previous cached version, without compilation.

## Implementation

- src/main.rs maps exact source text to a checked and erased executable. Each session has one current native engine. No pointers escape it.
- src/check.rs uses separate in-memory check receipts for scoped and runtime checks. Changed source still goes through parsing, resolution, typechecking, elaboration, checking, erasure and backend preparation. Entry selection happens before erasure. A changed signature, function list, layout or type table conservatively resets the native engine.
- src/native.rs keeps one HashMap per function index. The key is the full serialized erased function, and the value is its finalized machine-code address. Each source selection populates stable slots. A nonzero slot goes straight to native code via a generated ABI-specific stub. A null slot calls the Rust resolver synchronously, which lowers the body through Proverb's existing backend, finalizes it with Cranelift and fills the slot. The generated caller keeps its original address. The priority flag compiles requested bodies before main. There are no background workers.
- src/tests.rs covers lazy compilation, an edit, a revert, an untaken branch becoming active, whitespace changes, priority requests, signature changes, an invalid proof, recursion, loops, unit and generic dictionary calls.
- src/bench.rs measures 31 fresh in-memory sessions per workload after three warmups. Cold means the session caches are empty inside a running process. Samples exclude disk access, process startup and output. Each phase reports its own median, so adding phases may differ from the median total. See results.txt for one run on a shared host.

## Limits

Only one program runs at a time. Editing happens between executions. Old images and machine code can accumulate without eviction. The engine rejects statics, bodyless declarations, non-host targets and 128-bit integers. Native stack exhaustion, failed assertions, overflow and in-flight compiler errors can terminate the process. One stub per referenced function adds cold compilation cost and an extra call frame. This is a prototype, with no deployment or persistent daemon.
