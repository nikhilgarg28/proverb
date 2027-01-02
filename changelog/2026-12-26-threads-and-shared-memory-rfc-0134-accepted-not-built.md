# Threads and shared memory (RFC 0134, accepted, not built)

2026-12-26

- `spawn` starts a thread with what its closure lists, and every thread is joined (`thread.start`, `thread.join`).
- `&x` means for all threads that `x` doesn't change (`types.borrow.still`). `Send` is on by default, and `Current<t>`
  is the right to what belongs to one thread.
- Atomics have all orders, and one that is too weak for its proof is an error (`mach.atomic.step`).
- `using m.lock() as mut x { .. }` can't deadlock with another lock block (`std.lock.block`, `std.lock.order`).
- Statics may be shared, and there are `ThreadLocal<T>` and `Lazy<T>`. A type can't own itself through a handle that is
  shared and open to change (`types.owner.circle`).
- A closure may name type parameters, as in `[n]<t> |x| ..` ([chapter 134](../spec/134-proposed-threads.md)).
