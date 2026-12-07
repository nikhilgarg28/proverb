# Spike: Rust crates from Proverb through a generated bridge

Exploratory. Nothing here is a design decision. RFC 0016
(`design/rfcs/0016-rust-interop.md`) proposes the design this spike explored;
the Lean model of the bridge type system is in `lean/`.

The spike needs two small compiler changes, kept here as `compiler.patch`
(marked `SPIKE(rust-interop)`), so that nothing outside `spikes/` depends on
the spike. To reproduce: `git apply spikes/rust-interop/compiler.patch`,
build the compiler in release, run `run.sh`, then revert the patch.

## What it does

```
bridge.toml ──bridgegen.py──► shim/            Rust crate: one extern "C" fn per item
     │                         app/src/bridge.prvb  Proverb module: types + trusted imports + methods
     │                         layout.lock     sizes of inline Rust types (checked in)
     ▼
cargo build (shim) ──► libpvshim.a ─┐
proverb build (app) ──► program.o ──┴─► link ─► executable
```

- `bridge.toml` is what `proverb add` would write: crates, the Rust types
  Proverb holds, and Rust signatures. Bridge types are named by their Proverb
  names inside signatures.
- `bridgegen.py` maps each signature, writes the shim and the Proverb module,
  runs cargo, and maps rustc errors back to `bridge.toml` lines.
- `adapters.rs` is the escape hatch: hand-written Rust, bridged by the same
  rules (batch APIs, callbacks, closures).
- `run.sh` reproduces everything below.

Compiler changes (two, both small): elaboration lowers a trusted C import with
no intrinsic to a bodyless trusted Core function, and the driver binds every
such function to the C symbol of the same name and links extra inputs from
`PROVERB_SPIKE_LINK`.

## Type mapping used

| Rust | Proverb | How it crosses |
|---|---|---|
| `u8..u64`, `i32`, `i64`, `bool` | same | by value |
| `usize` | `u32` | checked in the shim; overflow aborts with a message |
| `&str`, `&[T]`, `&mut [T]` | same | pointer to Proverb's `{data, u32 len}`; zero-copy; no UTF-8 re-check |
| declared type, `repr = "boxed"` | linear struct `{ h: u64 }` | `Box<T>` pointer; `free()` runs Rust's drop |
| declared type, `repr = "inline"` | struct of `[u64; n]` / `[u32; n]` | bytes moved by value; size checked at compile time against `layout.lock` |
| inline + `copy = true` | `#[derive(Copy)]` struct | Rust `T: Copy` asserted at compile time |
| inline with drop glue | linear struct | `free()` runs Rust's drop in place |
| `&T` / `&mut T` of a declared type | `&T` / `&mut T` | pointer to the handle or inline bytes |
| `Option<T>`, `Option<&scalar>` | generated enum `Opt_T` | converted by value; `Option<&u32>` copied |
| `Result<T, E>` | generated enum `Res_T_E` | converted by value; linear if a payload is |
| `String`, `Cow<str>` (default) | linear `RString` handle | zero-copy; `len()`, `read(&mut [u8])`, `free()` |
| `String` with `string = "copy"` | extra `out: &mut [u8]` param, returns needed length | copied into the caller's buffer, no handle |
| `Box<dyn Fn(u32) -> u32>` | linear `FnU32` handle | Rust closure callable from Proverb |
| Proverb `pub extern fn` | named in `[[callback]]` | Rust calls it by symbol (`adapters::fold_matches`) |

Handles are unforgeable: their field is private to the `bridge` module.
Handles are linear: forgetting `free()` is a compile error.

## Correctness results

All on Linux x86-64, C and Cranelift backends (LLVM backend not installed).

| Check | Result |
|---|---|
| 17 behavioural checks: regex compile/match/errors, Unicode text, `String` results both ways, dates (invalid dates, year rollover, `Copy`), `HashMap` (1000 inserts, get present/absent, batch), Rust closure, callback into Proverb | all pass, both backends |
| valgrind | no leaks, no errors (one 1 KB block still reachable: Rust's stdout buffer) |
| Rust length > `u32::MAX` | aborts: `proverb bridge: a Rust length exceeds u32…` (exit 134) |
| Rust panic inside a crate | aborts with the panic message (exit 134); never unwinds into Proverb |
| Dropping a `Regex` without `free()` | compile error (core checker: value that cannot be discarded) |
| `Regex { h: 12345 }` outside the bridge | compile error (private field) |
| Three wrong signatures in the spec | each reported at its `bridge.toml` line with rustc's expected/found |
| Inline layout drift | compile-time assert in the shim (`layout.lock is stale for …`) |

## Performance results

2-core container; ns per operation; representative of several runs (E4 is noisy).

| Experiment | Cranelift dev | C `-O2` release |
|---|---|---|
| E1 native Proverb call | 3.1 | ~0 (inlined) |
| E1 bridged Rust call, `u32 -> u32` | 4.7–5.2 | 1.5–1.8 |
| E2 `HashMap` lookup, one call per key | 14–17 | 10–13 |
| E2 same, batch adapter (one call for 4096 keys) | 10–11 | 10–11 |
| E3 small value inline (`NaiveDate`, 4 bytes) | 12–13 | 5.8–6.9 |
| E3 same value boxed | 33–37 | 19–22 |
| E4 `replace_all` → handle (length only) | ~310 | ~290–420 |
| E4 → handle + copy out | ~325–355 | ~290–440 |
| E4 → copied straight into caller buffer | ~280–310 | ~280–395 |

Build cost: cold `cargo build` of regex + chrono + shim 19.8 s; regenerating
with nothing changed 1.1 s; adding one bridged function 1.1 s. `proverb check`
of the app 0.03 s; `proverb build` including linking the 44 MB shim 0.3 s.

What the numbers say:

- **A bridged call costs about 1.5 ns in release** — one non-inlined call. For
  any Rust function doing real work (hashing, parsing, regex) it disappears in
  the noise: per-key `HashMap::get` is within ~1–3 ns of the batch adapter.
- **Batching matters only when per-item work is a few ns.** The escape hatch is
  available but rarely needed for performance.
- **Inline representation is the big default win for small values**: 3× faster
  than boxing, because boxing allocates per value. Small `Copy` types should be
  inline by default; large or drop-heavy types can stay boxed.
- **String results**: the copy is cheap next to the work that produced the
  string; the handle wins only when the result is large and not read in full.

## Closures

- **Rust → Proverb** works today: a Rust closure becomes a linear handle
  (`FnU32`) with `call` and `free`. The generator needs one handle type per
  signature (only `Fn(u32) -> u32` is implemented).
- **Proverb → Rust** works today only through a named `pub extern fn`:
  `adapters::fold_matches` calls Proverb's `on_match` for every regex match,
  with Proverb's state threaded by value. This is static dispatch (inlinable
  under LTO) and needs no function pointers.
- **Proverb closures as Rust closures** (e.g. passing a capturing lambda to
  `Vec::retain`) are blocked by the compiler: function-pointer values are not
  elaborated to Core yet, and `extern fn` definitions accept only by-value
  conservative types (no `&mut State`, no `u64`). Needed: function-pointer
  values plus an `(fn, env)` pair the shim wraps in a Rust closure.

## Gaps found

In the compiler:
1. Trusted C imports have no runtime binding (patched here).
2. Function-pointer values do not elaborate (blocks dynamic callbacks).
3. `extern fn` definitions: no `&`/`&mut` parameters, no `u64`.
4. A trusted import cannot return `&str`/`&[T]`, so a Rust `&str` result
   cannot be lent without copying (needs the accessor-return path).
5. Slice lengths are `u32` in the C representation; Rust lengths are checked.
6. Proverb's LLVM backend pins LLVM 19; rustc 1.97 uses LLVM 22, so
   cross-language LTO between them is not possible without pinning both.
7. `let _ = e` and `let` bindings of string literals do not elaborate yet.

In the generator (spike quality):
- one concrete enum per `Option`/`Result` instance (`Opt_Date`, `Res_Regex_RegexError`)
  instead of `std` `Option`/`Result`;
- one closure signature; no Proverb types inside Rust generics; no `&str` returns;
- a Rust panic message names the crate's source line but not the bridge item
  (thread shows as `<unnamed>` because Rust's runtime start-up never ran).
