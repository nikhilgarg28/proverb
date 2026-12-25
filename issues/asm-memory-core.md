# Memory operands of asm code in the core

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0142 on a decision card, 2026-12-25
- **Blocks:** the build of `asm.operand`, `asm.operand.memory` and `asm.mem.right`
- **Rules:** `core.asm.mem`, `core.asm.mem.code`, `core.asm.mem.exact`, `asm.operand`, `asm.operand.memory`, `asm.mem.right`

## Question

RFC 0140 gives a register, what one holds, and a constant a form in the core, and says that memory
operands have none yet. What is the form?

The owner chose, on a card of 2026-12-25, a new kind of argument: the call says the address, the place,
the mode and the proofs. The alternative was a borrow, made by a trusted function just before the call.

[RFC 0142](../design/rfcs/0142-memory-operands-of-asm-code-in-the-core.md) writes that down as rules
for places in the function's own frame. Are the rules the ones that were meant? The recommendation is
to accept.

What it leaves for later, in this order:

- **An address** from registers, for a place behind a borrow. It comes with the proof that it is the
  place's own.
- **Another type** than the place's, which comes with the proof of `transmute.value`.
- **Stack data element by element**, before the whole has a value. The core doesn't follow an array by
  its elements today, so this part is open.

## Log

- 2026-12-25: opened, with the owner's choice of the form.
- 2026-12-25: RFC 0142 drafted, for places in the frame.
- 2026-12-25: a first adversarial review found three serious problems: an unoptimized LLVM build used a
  wrong address for a field, the core's rule took a local of a register's type for a place in memory,
  and nothing was said of places that overlap. The build and the rules are fixed for all three.
- 2026-12-25: a second review found nothing unsound and no wrong code. It found that the RFC claimed a
  C build of an example that one refuses, which is corrected, and valid blocks that the compiler
  refused: in a branch or a loop, with a variable that one way into a label writes, and with a part of
  a variable of a generic type in a development build. Those are fixed in the build.
- 2026-12-25: the owner accepted the RFC on a decision card.
