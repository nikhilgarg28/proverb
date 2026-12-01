# Erased core

`Checked::new` checks serialized core before preparing its runtime
declarations. `erase` then processes each function independently, in parallel.
No source tree, proof term, permission, lifetime key or C construct occurs in
the output. Types and declarations have program-wide dense identifiers;
locals and loop labels have per-function identifiers.
Structured statements live in a per-function array, with child IDs instead
of individual boxed allocations. Reference types introduced by lending
are interned per function and merged deterministically after workers finish.

The supported input is core format 0: unsigned 32-bit integers, bool, unit,
pointers, structs, enums, structured control flow, calls and the model's
reference operations. Other integer widths and unresolved types are reported
as unsupported. Core format 0 cannot express the full language's generics,
foreign import declarations, source locations or explicit join points.
Optional linkage and public type-alias metadata classify foreign entries
and layouts. The core checker validates every extern function definition
before erasure, including unused functions. Publication requests are left
for the backend. Erasure retains Copy/Discard flags and whether logical
fields were removed, as well as enum linkage and alias targets (an erased
logical target is represented by absence). This lets the backend reject
ineligible standalone types after erasure without putting publication
checks in the core checker.

The IR keeps function calls even when they return unit. Moves and copies
both become reads. Logical fields and operations disappear. Runtime struct
identity, enum tags, borrows, references and assertions remain. Locals are
storage slots; `End` ends their logical lifetime, with no destructor invented
by this stage. Reusing a slot after `End` is valid because checked core has
already accounted for every access and drop.

Bindings use an undo journal across branches and loops. Only changes are
saved for a control-flow exit; the local table is not copied at branches.
The output order is the declaration order regardless of thread scheduling.
