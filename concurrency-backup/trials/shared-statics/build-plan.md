# Build of RFC 0241 (shared statics), worked out 2027-01-01, nothing built

Branch for the code: claude/shared-statics-in-place, on top of claude/lock-when (dbfba77fde). RFC branch: claude/rfc-0241-statics.

1. Core, Lean first (Kernel.lean `StaticDecl`, `Datum`, `datumValue`; Erase.lean `datumInit`, `staticStored`; then chapter13 in Rust):
   - a third kind of static beside plain and `mutable`: shared;
   - `Datum` gets the content of a cell (at a type with `cellOf`) and a part left out (only at a type without bytes);
   - its data is checked against its type without making a term;
   - naming it is a call of a trusted accessor without a body, `() -> &T needs(&Globals)`, which borrows nothing, as `static_get`.
     So its snapshot is a new variable at each use, and the proof kernel needs no axiom and no opaque constant.
2. Type checker: starting values where a type with `Global` is expected, checks of `start`, `trusted` for `..` and for cells.
3. std: `Atomic` as a struct with a `PrimitiveCell` (today `Content<i, T>`), `start` for `Atomic` and `Mutex`.
4. Programs with several threads on C, Cranelift and LLVM.

Step 1 doesn't depend on whether a static is written `= 0` or `= Atomic::new(0)`.
