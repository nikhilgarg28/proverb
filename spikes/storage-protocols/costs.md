# What is left at run time

Every Share, `Init`, `Uninit`, `Block`, `Cell`, proof argument and `Post`
is Phantom or logical and erases (RFC 0080, G3/G4). This table lists what
each operation in the spike compiles to after erasure, assuming LLVM.

| Operation | After erasure | Notes |
|---|---|---|
| `load::<C, S>(p, ..)` | `load S, ptr p, align S::ALIGN` | one instruction |
| `load_unaligned` | `load S, ptr p, align 1` | |
| `store::<C, S>(p, .., v)` | `store S v, ptr p, align S::ALIGN` | |
| `copy` / `move_bytes` / `fill` | `llvm.memcpy` / `llvm.memmove` / `llvm.memset` | inline for small sizes |
| `forget` | nothing | logical bytes only |
| `Share::trade/split/join/empty/drop_empty/valid` | nothing | `#[attr(Erase)]` |
| `Ptr::addr/with_addr/map_addr/cast/offset` | integer ops on one word | `cast`: nothing |
| `recover(a, ..)` | nothing (the word is the address) | provenance is logical |
| `malloc::<C>` / `free::<C>` | `call malloc` / `call free` | Phantom args removed before the C ABI |
| `map_anon` etc. | `call mmap` / `munmap` / `mprotect` | hosted targets |
| `Heap::alloc::<T>` | `call malloc(size_of T)` + null check | |
| `Heap::free` | `call free` | |
| `Uninit::write` / `Init::set` | one `store` | |
| `Init::read` | one `load` | |
| `Init::take` | one `load` | `forget` is free |
| `Init::halve` / `unite` | nothing | |
| `UninitRange::split_at`, `retype_uninit` | nothing | |
| `Arena::new` | `call malloc(cap)` + three word stores (struct) | `fresh_key` erased |
| `Arena::put` | align-up, compare, add, one `store` | the Exchange (`carve`) erases |
| `Arena::get` | one `load` | |
| `Arena::reset` | one word store (`next = 0`) | |
| `Pages::zeroed::<T>` | `call mmap` | no writes: the kernel zeroed the pages |
| `cast::<T, U>` | bitcast or nothing | |
| `transmute::<T, U>` | bitcast, or a copy through a stack slot for aggregates | |
| `Init::retype`, `InitRange::as_slice_of`, `view` | nothing | |
| `InitRange::read_unaligned` | one `load .., align 1` | |
| `atomic_load/store`, `rmw`, `cas`, `fence` | `load atomic` / `store atomic` / `atomicrmw` / `cmpxchg` / `fence` | one instruction each |
| `SpinLock::lock` / `unlock` | a `cmpxchg` loop / one atomic store | Guard Share erases |
| `Arc::clone` / `drop` | one `atomicrmw add` / `sub` (+ free on last) | tickets erase |
| `Here<t>`, `Open<fd>`, `Rc`'s tickets | nothing | Phantom |
| OS bindings (`read`, `fstat`, `open`, ...) | `call` with the C arguments only | Phantom and proof args removed |
| L0/L1 `asm fn` | the instructions, inlined | contracts and verification are compile time |
| `Box<T>` | one word | `Block` and `Init` erase |
| `Arena<k>` | three words | `books` erases |

## Where cost could creep in

- **Bounds and alignment checks** appear only where the program chose them
  (`Arena::put`'s capacity check). Everything the proofs establish is
  checked at compile time, never at run time.
- **Whole-value moves of aggregates** (finding F4 in README.md): without a
  compiler-provided `load_value`/`store_value`, std would write per-field
  scalar code. LLVM merges adjacent stores, but an aggregate store or
  memcpy is the honest lowering.
- **External blocks** lower to volatile loads and stores, as they must.
- **Compile time** is where this design spends: every Corp's Triple proofs
  are checked, but once, when std (or the Corp's crate) is checked. Users
  of `Init`/`Box` pay nothing extra.
