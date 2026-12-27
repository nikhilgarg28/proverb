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
6. **`corp.apart`.** A Corp doesn't say yet which places a stake reaches, nor
   that it stays on one thread (`Reach`). Both must be there before `spawn` is.
7. **The rule for circles** (`types.owner.circle`) and `Keeps<S>` have a Lean
   model, `lean/Proverb/Owners.lean`, and no Rust.
   A permission's proof of what it is over needs the exact type that a stored
   value has (RFC 0166). No type of std can be part of a circle before there is
   a `Mutex`.
8. **Statics.** `static N: Atomic<u64> = 0;` comes with `static.shared`.

The trusted functions `no_claim`, `end_claim`, `begin`, `finish`, `holding_of`
and `exchange_beside` are not named in chapter 134. Each has the reason why it
is right in its declaration: a claim to the empty stake is made or dropped,
the first write and the last read of a shared place are plain ones, a claim
can be used with the location worked out, and an exchange may look at a lent
claim beside it. The chapter should say so.

On x86-64 a relaxed read is kept before what follows it by a fence for the
compiler alone. RFC 0168 describes an empty piece of assembly that takes the
value. That holds the same order, but it keeps the value in a register, and a
count then compiles to `lock xadd` in place of `lock inc`.

## Log

### 2026-12-27, the build of milestone M4
Written with the build.
