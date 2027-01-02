# Spike: Proverb's `Vec` and `Box` as Rust's, without a copy

Question, from Nikhil: can values of our std types become values of Rust's std types and back without a copy, by `transmute` or otherwise?

**Answer: yes for `Vec` and `Box` with the C allocator, by handing over the block. Not by `transmute`.** Nothing of this is built into the compiler.

## What ran

On macOS, Apple silicon, dev (Cranelift) and release (LLVM). Both also under macOS's checks of the heap (`MallocGuardEdges`, `MallocScribble`, `MallocCheckHeapEach`), and `leaks` found none.

- `src/main.prvb` and `r/src/lib.rs`: a Proverb `Vec<u32, Malloc>` is lent to Rust code that wants a `&mut Vec<u32>`. Rust sorts it in the same block, grows it to 100,002
  elements, and Proverb goes on with that block and grows it again. Rust also takes the elements and drops them. A `Box` crosses by value in both directions.
  With `len` and `cap` swapped on the Rust side the program fails.
- `allocator.rs`: a block from `aligned_alloc`, as Proverb asks for it, is grown, shrunk and freed by Rust's `Vec`, and a block from Rust's allocator is freed with `free`. For alignments up to 4096.
- Handing over 100 MB took 1 µs, and copying it took 9 ms.

To run: `CPATH=$PWD/inc proverb run`, and `rustc -O --edition 2024 allocator.rs && ./allocator`.

## What was found

| Type | Without a copy? |
|---|---|
| `Vec<T, Malloc>` | Yes, both ways, by value and behind `&` or `&mut` |
| `Box<T, Malloc>` | Yes, both ways. The compiler allows it in C declarations already |
| `&[T]`, `&mut [T]`, `&str` | Yes, as today |
| `Option`, `Result` by themselves | By a branch at the call, as today. Only what is in them matters |
| `Vec<Option<T>>` and the like | No. The two languages store the tag differently: Rust's `Some(5u32)` is the words 1 and 5, and Proverb promises no layout |
| `String` | Proverb has none yet. If it holds a `Vec<u8, Malloc>` of UTF-8, it works as `Vec` does |
| Hash maps, `Rc`, `Arc` | No. Each language has its own layout. Rust's stay Rust's |

- **The struct can't be transmuted.** In this version Rust's `Vec` is the words capacity, pointer, length, and ours is pointer, length, capacity. Rust promises no order.
  `Vec::from_raw_parts` is the promised way. Three words are moved.
- **The allocator must agree.** Rust's default on Unix gets memory from `malloc` or `posix_memalign` and gives it back with `free`, and so does `Malloc` with `aligned_alloc`. That both end in `free` is so today, but
  I know of no promise by Rust that it stays so. Each Proverb release fixes the version of Rust, so it can be tested for each. Not run on Linux. A program whose crates set a `#[global_allocator]` can't convert. rustc knows of it when it links.
  A `Vec` from the packages mimalloc and jemalloc, or from an arena, can't convert either, and its type says so.
- **Elements.** `Vec<T>` becomes `Vec<T>` of the same `T`, and by `rust.generic.bytes` such a `T` has the same bytes in both. So numbers and a program's own types work, and nested vectors don't: the inner ones would have to be converted one by one.
- **Proofs and permissions.** What is in an element moves with it, as in any generic Rust function. After Rust had a vector, each element is still a whole `T`, but nothing is known of their number, order or values beyond what `len()` tells.
  Rust may drop elements, so `T` has to allow that, as `rust::Type` asks.
- **The compiler's rules need one addition.** A trusted declaration can't return or change a `Vec`, since only `foundation::corp` may make a claim. `Box` has an exception (`foreign.own.cross`). `Vec` needs the same.

## Proposal

1. `foreign.own.cross` allows `Vec<T, Malloc>` beside `Box`, as pointer, length and capacity.
2. Rust's `Vec` and `Box` get two functions in the bridge, one from Proverb's type and one back.
3. A Rust function that takes `&mut Vec<T>` can be lent Proverb's own `Vec`, as in this spike.
4. A program with a `#[global_allocator]` gets an error at such a conversion, with the name of the crate.

It needs an RFC, since 1 adds trust: that Rust and `Malloc` free alike, and that Rust returns a vector whose first `len` elements are there.
