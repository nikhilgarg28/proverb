# Contracts, fungibility and capabilities ([RFC 0003](../design/rfcs/0003-fungible-contracts.md))

2026-12-08

- Accepted, not yet in force: every `needs` and `gives` entry is
  `Fungible`, and its type is determined by what a call writes, never by
  what is in scope; `#` passes a permission explicitly.
- Root permissions `Abort`, `Heap` and `Globals` exist only because an
  entry (`main` or a generated test entry) was granted them. `abort` and
  `assert` need `&Abort`, allocation needs the allocator's `Needs`
  (`Heap` for `System`), and acquiring a `static mut` needs `&Globals`. A
  trusted import names the root of each effect and may not give a root it
  does not take.
- No built-in operation tests at run time: arithmetic, narrowing `as` and
  signed `MIN / -1` are proved; a test is written with `assert` or an
  `Asserted` assurance. The checked column of `ops.split` is withdrawn.
- One container family: `VecIn<a, T>` becomes `Vec<a, T>`, there is no
  `Vec<T>` bound to `System`, and no container implements `Drop`.
- The decided examples change as the F23 audit in
  `issues/assurance-arithmetic.md` lists, when the build lands.
