# Values may change behind `&` inside a cell, a type known to the compiler whose snapshot is an opaque id and whose content is only used with a right that names it

- **Aliases:** —
- **Date (UTC):** 2026-12-31 02:30Z
- **Rules or area:** `types.borrow.still`, `values.modes.meaning`, `Atomic<T>`, `Mutex<T>`
- **Source:** the owner in the project chat: "I'm sold on the idea of Cell - why don't you write an rfc describing the whole hierarchy of structs, permission model, opaque id per cell, changes in semantics of &, and everything else that will have to change as a result. Whenever possible mirror rust so that it's natural for a rust programmer"
- **Serves:** —
- **Recorded in:** RFC 0217 (a draft; its acceptance is a separate decision)
- **Audit:** changes the answer of 2026-12-25 that `&x` always means that `x` doesn't change, which was given unless the cost of the allocations was too large
