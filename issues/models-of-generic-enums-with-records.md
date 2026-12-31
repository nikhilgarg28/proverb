# Write the model of an enum at its own universe

- **Kind:** task
- **Status:** open
- **Blocks:** facts about a generic enum that holds a typed record
- **Rules:** `logic.level.param`, `types.logical.model.structural`

## Problem

```proverb
use foundation::typed::Rec;

struct Note { count: u32, seen: Rec }
enum G<T> { A(T), B(Note) }

fn k<T>(a: G<T>) -> (r: G<T>) gives(@(r === a)) { a }   // P0312
```

`Note` holds a record of typed memory, so its model and that of `G<T>` are one
universe above ordinary types. The same holds for
`enum G<T> { A(V<T>), C }` with `struct V<T> { x: T, note: Note }`. The enum at
a concrete type passes, and so does a struct in place of the enum.

The model of an enum's value is a case analysis on its snapshot. Both kernels
write that at `Sort 1`, whatever the universe of the model is, so the goal
above has no type and the search gives up. Nothing false can be proved. The
places:

- Rust: `mk::cases(.., 1, ..)` for a type's model function in
  `chapter13/kernel.rs`, and beside it the two for a payload that is replaced
- Lean: `.cases .. 1 ..` in the model function and in `withPayload`,
  `lean/Proverb/CoreSpec/Kernel.lean`
- the elaborator: `u: 1` in `from_typed/term.rs`, `binding.rs` and `logic.rs`

## To do

Take the universe from the model's type, and from the snapshot type where a
payload is replaced, in the Lean model first. PR 1121 makes the universe of a
case analysis a level that can be a parameter, which this needs, so it comes
after that.

## Log

### 2026-12-31

Found by the review of PR 1128. The `match` in logic on such an enum failed for
another reason, the universe of an arm's equation, and is fixed separately.
