# Loops across a thread pool

- **Kind:** design
- **Status:** later
- **Blocks:** nothing
- **Rules:** `syntax.pack`, `across.apart`, `across.own`

## Question

[RFC 0167](../design/rfcs/0167-lanes.md) has `for k in 0..n across lanes { .. }`, where `across` says that no step sees
what another writes. The same promise is what a loop needs to run on several threads. How does a program say who runs
the steps?

```rust
for k in 0..out.len() across pool { out[k] = slow(xs[k]); }
```

RFCs 0134 and 0150 have threads, groups and pools, and no such loop. Rust programs use the library rayon for it.

## What is known

- **`lanes` is a word that the language knows**, because it changes how the body is compiled. A pool is a value, and only
  decides who runs which step. The owner asked for users to be able to bring their own (2026-12-26).
- **A trait could do that**, as `Iterator` does for `for`. The compiler would hand the loop over as a value of steps
  that is used up exactly once: split in two, or run. A pool that forgets a step, or runs one twice, would not compile. The
  value borrows what the body uses, so it cannot outlive the loop.
- **The check of the writes doesn't need the limits of lanes.** A body that calls and loops can still write only through a
  `&mut` or a permission, and both show. So the rule is `across.own`, for any body.
- **Atomics and locks work through `&`.** With them the order of the steps can show, and there is still no data race. A
  body for a pool should be allowed to use them, for example for a counter of progress.

## To settle

1. How does a pool say what it asks of the body, such as `Send` for what the steps use, and which permissions do the steps
   get?
2. Which places can a step own beyond `p[i + k]`? Whole rows, `out[2 * k]`, and `out[idx[k]]` with a proof that `idx` has no
   duplicates are the useful ones.
3. What does `pack` over a run-time number of steps give? An array needs a constant.
4. What happens to the other steps when one aborts, or when the fiber around the loop is cancelled?
5. Do fibers and GPUs follow `across` too?

It needs a prototype, and an RFC of its own.

## Log

### 2026-12-27, thread on native SIMD types
Raised while RFC 0167 was written.
