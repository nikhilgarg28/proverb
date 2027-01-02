# Fixed layouts, `transmute` and `coerce` (RFC 0111, accepted, only `align` built)

2026-12-27

- `#[repr(..)]` fixes where a type's bytes are (`layout.repr`). `IntoBytes`, `TryFromBytes` and `FromBytes` are derived,
  and say which bytes are a type's values (`bytes.class`).
- `transmute` and `view` read bytes as another type, by value or behind a borrow, and need a proof that they are one of
  its values. A hole usually finds it, with two new steps (`transmute.proof`).
- `coerce` gives a value another type and leaves it what it is: newtypes, regrouped arrays, and types found equal at run
  time (`coerce.match`).
- A type parameter named in a contract may be fixed by the expected type, and never by what the caller has in scope
  (`fn.contract.determined`) ([chapter 111](../spec/111-proposed-fixed-layouts.md)).
