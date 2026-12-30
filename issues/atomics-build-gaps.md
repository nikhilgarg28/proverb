# What the first build of atomics and `Arc` leaves out

- **Kind:** task
- **Status:** open
- **Blocks:** the end of milestone M4 of RFC 0134
- **Rules:** `mach.atomic`, `mach.atomic.step`, `corp.trait`, `std.sync.own`

## Task

`foundation::corp::atomic` has the atomic steps, and `std::sync` has `Atomic`,
`Arc` and `Weak`. Missing from what chapter 134 says of them:

1. **Steps on `Ptr<T>`.** The value that a place shows is a `Word`, and that of
   a pointer is its location. A trait's `logic fn` can't name the location of
   a `Snap<Ptr<T>>` for a type parameter `T` (P0300), so `Ptr<T>` can't
   implement `Atom`. There is a point for the design too: `compare_exchange`
   compares addresses, and a freed block's address may come back. So a
   success can't promise that the pointer found is the one expected, only
   that its address is.
2. **A fence of its own.** `fence_acquiring` stands for a `fence` with an
   acquire. A release fence, for relaxed steps after it, is missing.
3. **`Drop`.** `Atomic`, `Arc` and `Weak` are linear and are ended by
   `into_inner` and `release`. They get their `drop` once `Drop` lists what it
   needs (RFC 0049).
4. **`Deref` and `get_mut`.** `Arc::get` lends the value until `x.*` works for
   library types. `Atomic::get_mut` needs a trusted function that lends a
   shared place as an ordinary one.
5. **Where the target lacks a step.** A 64-bit step on a 32-bit CPU without
   one is refused by the backend, and the error should be at the call.
6. **`Corp::Reach`** (`corp.apart`). Each Corp says which accesses a stake
   allows and proves that two stakes out together never allow two that clash.
   What is missing is a Corp that proves nothing and whose claims stay on one
   thread, for `Rc<T>`, `LocalMutex<T>` and `ThreadLocal<T>`. Until then every
   Corp has to prove it. A claim would hold a `K::Reach`, and the core knows no
   associated type that takes no bytes: it needs what `gen.assoc.copy` is for
   `Copy`, for `Phantom`.
7. **What a claim owns** (`types.owner`, `corp.send`). The type checker has
   both, the check for circles too. Missing:
   - `Keeps<S>` (`types.owner.hidden`).
   - In the core, `Send` of a claim still goes by its type arguments alone:
     it doesn't ask whether the Corp vouches, nor for `Over`. So the core
     would accept a claim on another thread that the type checker refuses.
     The core has no search for implementations, so the evidence would have
     to come from elaboration.
   - A state or a Corp implemented with `Logical` or `Closed` bounds: the
     solver gives no answer, and the declaration is refused (P0338).
   - An associated type defined as `Wants<T>` where `T` lacks a class that
     `Wants` asks for: accepted at the definition, before this too.
8. **Statics.** `static N: Atomic<u64> = 0;` comes with `static.shared`.

The trusted functions `no_claim`, `end_claim`, `exchange_beside` and
`holding_of` come from RFC 0174. So is the fence for the compiler alone
that keeps a relaxed read before later stores on x86-64. The first three
functions are proved in `lean/Proverb/Machine/Corp.lean`, for one thread.

Nothing here has run on an ARM CPU. The ARM code was read, not run.

## Log

### 2026-12-27, the build of milestone M4
Written with the build.
