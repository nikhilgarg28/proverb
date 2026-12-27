# 175. The memory of a waiting fiber

**Proposed by [RFC 0175](../design/rfcs/0175-memory-of-a-waiting-fiber.md).** Nothing here is accepted or
built. The chapter says how a function that may wait is compiled. It adds nothing to the source language, and it makes
`fiber.memory` of [chapter 150](150-proposed-waiting-and-fibers.md) exact.

A **waiting call** is a call of a function that may wait. A **variable** here is any value of the lowered code
that has a place in memory. It is **lent** from the point where its address leaves the function until its scope ends. It is **live** where its present contents may
still be read.

r[fiber.cut]
A function that may wait is compiled as pieces: one from its entry, and one from after each waiting call. A piece gets the address of the function's
frame and the result of the call, and nothing else of the function is kept in a register or on the thread's stack. A waiting call and
the return from it leave nothing on the thread's stack.

r[fiber.cut.which]
A function may wait if it takes `&mut Suspend`, `&mut Locked<A>`, or a value that holds one of them, as a parameter or by `needs`. This is decided for each
function with its type arguments filled in. The type of a function pointer and the signature of a trait's method decide it in the same way for a call through them. A thread and a fiber run the same
code.

r[fiber.frame]
The frame of a function that may wait lies in the block of the fiber or thread that runs it, from its call until it returns, and doesn't move. It holds the address of its caller's
next piece, and each variable that is live after a waiting call or lent at one. Waiting changes nothing in it.

r[fiber.frame.grow]
A callee's frame starts after the part of the caller's frame that is still needed. If it doesn't fit in the block, a further block is taken for it. When the callee returns, the block is
given back or kept for a later call. A fiber keeps at most one block that no frame uses, and none while it waits.

r[fiber.frame.write]
Where a variable is written, it shares no byte with another that is live after the write.

r[fiber.frame.lent]
A variable that may be lent at a waiting call shares no byte with any other that may be lent there or is live after the call. All of these lie in the part of the frame that
the callee doesn't use.

r[fiber.frame.check]
The compiler checks the frame of every function that may wait against `fiber.frame.write` and `fiber.frame.lent`, and checks the list of live and lent variables that it uses for this:
what is read is live before the read, what is live after a step is live before it unless the step writes all of it, and what is lent stays lent until its scope ends. No code is made from a frame that
fails.

r[fiber.trace]
The program contains, for each piece, its function, its place in the source, and where the frame of its caller starts. The list of callers that an abort prints
goes through frames in a block as it does through frames on a stack.
