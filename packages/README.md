# Packages

Packages kept beside the compiler, so that a change of the language or of std
that breaks one is seen in the same pull request.

| Package | What it is |
|---|---|
| `mimalloc` | `Mimalloc`, an `Allocator` over the C library mimalloc |
| `jemalloc` | `Jemalloc`, an `Allocator` over the C library jemalloc |

## C allocators

```toml
[dependencies]
mimalloc = { path = "../packages/mimalloc", trusted = "*" }
```

```rust
use mimalloc::Mimalloc;

let mut v: Vec<u32, Mimalloc> = Vec::new();
v.push(40).or_abort();
```

`trusted = "*"` accepts the package's declarations of the library's two C
functions, which no proof covers.

The C library and its header have to be installed, for example Ubuntu's
`libmimalloc-dev` or `libjemalloc-dev`. For a library elsewhere, set
`LIBRARY_PATH`, `CPATH` and, for a shared library, `LD_LIBRARY_PATH`.

Ubuntu's shared versions of both libraries also define C's `malloc` and
`free`. A program that links one of them therefore gets it behind `Malloc`
too. That is sound, since both ends of each block change together, but such a
program can't compare the two allocators' speed.

`compiler/crates/driver/tests/allocator_packages.rs` runs both packages over
stand-ins for the C libraries.
