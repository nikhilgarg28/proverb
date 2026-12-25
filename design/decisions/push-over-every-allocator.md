# A container's function that asks for `&Abort` may end the program when memory runs out, whichever allocator it has; `Vec::push` works over all of them

- **Aliases:** —
- **Date (UTC):** 2026-12-25 21:36Z
- **Rules or area:** `mem.alloc.abort`, `mem.alloc.failure`
- **Source:** project thread "Build machine model, Box and Vec"
- **Serves:** issues/c-allocators-by-type.md
- **Recorded in:** RFC 0143
- **Audit:** Replaces the last sentence of `mem.alloc.failure`
