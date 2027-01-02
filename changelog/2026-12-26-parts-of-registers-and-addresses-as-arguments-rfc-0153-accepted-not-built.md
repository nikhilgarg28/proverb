# Parts of registers and addresses as arguments (RFC 0153, accepted, not built)

2026-12-26

- The core gets a form for `rcx.u32()` as an input of an instruction, and for the address that `lea` takes
  ([chapter 153](../spec/153-proposed-asm-parts.md)). The text of an instruction names a part as `{d:32}`.
