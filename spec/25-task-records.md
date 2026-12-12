# 25. Task records

**Proposed by RFC 0021.** Nothing in this chapter is accepted or
implemented in the compiler. It states how a function is compiled when
tasks use split stacks. It adds nothing to the source language.

## Terms

A **slot** is a fixed number of cells that a function's lowered code
reads and writes. A **register** is a value of the lowered code that is
not in a slot. A slot is **lent** from the point where its address leaves
the function until its scope ends. A **record** is the range of cells that
holds a function's slots on the running task's **record stack**. The
**extent** at a call is the number of cells of the record, counted from
its start, that the callee may not use.

A **certificate** gives, for the state before each instruction of a
function, the registers that are live, the slots that are live, and the
slots that may be lent.

## The record

r[task.record.fixed]
A record does not move while its function is active. The address of a slot
is the same before and after any call, whether or not the task was parked
during the call.

r[task.park.writes]
A callee, and a park of the task during a call, may write every register,
every byte of the native stack other than each frame's saved frame pointer
and return address, every record cell at or past the call's extent, and
every cell of a slot lent by the caller. It writes no other cell of the
caller's record.

## The certificate

r[task.cert.flow]
A register or slot that an instruction reads is live before it. A register
or slot live after an instruction is live before it, unless the
instruction defines it. A slot that may be lent before an instruction may
be lent after it, unless the instruction ends the slot's scope. These hold
along every edge of a branch.

r[task.cert.whole]
A store defines a slot only when the slot is one cell. A larger slot that
is live after a store to it is live before the store.

r[task.cert.entry]
On entry to a function no slot is live, and the only live registers are
its parameters.

r[task.scope]
A scope instruction starts or ends the scope of one slot. It defines the
slot with undefined contents, and after it the slot is not lent. Nothing
writes a slot through an address taken in an earlier scope of it.

## The layout

r[task.layout.store]
A slot written by a store shares no cell with any other slot live after
the store.

r[task.layout.lent]
A slot that may be lent at a call is live before the call, and shares no
cell with any other slot that may be lent there or is live after the call.

r[task.layout.extent]
At a call, every slot live after the call and every slot that may be lent
lies wholly below the call's extent.

## Calls

r[task.call.registers]
No register other than the call's result is live after a call. The
machine code holds no value in a machine register or a native-stack slot
from before a call to after it: such a call uses a convention under which
the callee preserves no register, and after register allocation the
compiler checks that no spill slot is live across the call.

r[task.call.record]
After a call, the function finds its record from the running task's record
stack pointer, which the callee and a resume leave as the function set it
for the call.

## The checker

r[task.check]
The compiler checks every function it lays out against
`task.cert.flow`, `task.cert.whole`, `task.cert.entry`,
`task.layout.store`, `task.layout.lent`, `task.layout.extent` and the
first sentence of `task.call.registers`, given the layout and a
certificate. A function that fails produces no code, and the failure is
reported as a defect of the compiler. How the layout and the certificate
are computed is not constrained.
