# Memory operands of asm code in the core

- **Kind:** decision
- **Status:** open
- **Blocks:** the build of `asm.operand`, `asm.operand.memory` and `asm.mem.right`
- **Rules:** asm.operand, asm.operand.memory, asm.mem.right

## Question

RFC 0140 gives a register, what one holds, and a constant a form in the core, and says that memory
operands have none yet. What is the form?

The owner chose, on a card of 2026-12-25, a new kind of argument: the call says the address, the place,
the mode and the proofs. The alternative was a borrow, made by a trusted function just before the call.

What that means, to be written as rules and modeled in Lean before the compiler has it:

- **A read**, for a parameter of type `T` by value: the place is whole and may be read. The argument is
  its content, read as a `T`. An instruction reads before it writes, so the read takes no part in
  `core.check.apart`, as a copy of a register takes none.
- **A write**, for a parameter `d: &mut Mem<T>`: the place may be written. Before the call `d` is
  `Set(t)` where the place is whole at `t`, and otherwise a fresh `Mem<T>` of which nothing is known.
  After it `final!(d)` is `Set(v)` for a fresh `v`, and the place is whole at `v`. So a contract that
  says what `final!(d)` is says what the place holds, and a place without a value gets one.
- **An address** from registers, for a place behind a borrow, comes with the proof that it is the
  place's own. A frame place needs none: the compiler knows where it is.
- **Another type** than the place's comes with the proof of `transmute.value`.

The order of the build: frame places of the parameter's own type, then addresses, then other types.
Elements of stack data that has no value yet need the core to follow an array element by element, which
it doesn't do today. That part is open.

## Log

- 2026-12-25: opened, with the owner's choice of the form.
