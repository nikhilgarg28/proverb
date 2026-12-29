# 175. The memory of a waiting fiber

These rules are from [RFC 0175](../design/rfcs/0175-memory-of-a-waiting-fiber.md), which the owner accepted on 2026-12-27. Nothing here is
built. The chapter says how a function that may wait is compiled. It adds nothing to the source language, and it makes
`fiber.memory` of [chapter 150](150-proposed-waiting-and-fibers.md) exact.

A **waiting call** is a call of a function that is cut (`fiber.cut.which`). A **variable** here is any value of the lowered code
that has a place in memory. It is **lent** from the point where its address leaves the function until the loan ends. A loan made for an argument of a call ends when the call returns, unless the
result may refer to it. Any other ends with the block that made it. A variable is **live** where its present contents may still be read. A call may read all that is lent to it.

r[fiber.cut]
A function that is cut is compiled as pieces: one from its entry, and one from after each waiting call. A piece gets the address of the function's
frame and the result of the call, and nothing else of the function is kept in a register or on the thread's stack. A waiting call and
the return from it leave nothing on the thread's stack. A piece finds out anew which thread it runs on.

r[fiber.cut.which]
A function is cut if the type of a parameter or of an entry of its `needs` reaches `Suspend`, in the sense of `types.class.send`. The type of a function pointer decides it for a call through the pointer. A thread and a fiber run the same
code.

A body that is compiled once for several type arguments has at most two versions. The first is for type arguments that don't reach `Suspend`. In the second, each abstract type that may stand for one
that does counts as one that does. A function of such a type's table that isn't cut is called there through an entry that is. A type that a trait value hides with `?Send` counts in this way
wherever the value is opened. A method with type parameters of its own has an entry for each version.

r[fiber.cut.entry]
A function of another language, a pointer to one, and the entry of an exported function are never cut. A function that is not cut calls one that is through a loop that runs until that one has returned.
The first frame of such a call lies in a block that no other frame uses. In an exported function, a wait below the loop stops the thread (`suspend.where`). Below any other such loop nothing waits.

r[fiber.frame]
The frame of a function that is cut lies in the block of the fiber or thread that runs it, from its call until it returns, and doesn't move. It holds the address of its caller's
next piece, and each variable that is live after a waiting call or lent at one. An argument or a result of a waiting call that is passed by its address is a variable of the caller and is lent at the
call. Waiting changes nothing in a frame.

r[fiber.frame.grow]
A callee's frame starts after the part of the caller's frame that is still needed. If it doesn't fit in the block, a further block is taken for it. When the callee returns, the block is
given back or kept for a later call. A fiber or thread keeps at most one block that no frame uses, and a fiber none while it waits. Before a frame is written, it is known to fit, with room for the address that
a callee's frame starts with.

r[fiber.frame.write]
Where a variable is written, it shares no byte with another that is live after the write. The address of the caller's next piece is live until the function returns.

r[fiber.frame.lent]
A variable that may be lent at a call, waiting or not, shares no byte with any other that may be lent there or is live after the call. An argument and the result of one call are different variables. At a waiting call, all of these lie in the part of the frame that
the callee doesn't use.

r[fiber.frame.check]
The compiler checks the frame of every function that is cut against `fiber.frame`, `fiber.frame.write` and `fiber.frame.lent`, and checks the list of live and lent variables that it uses for this:
nothing but the parameters and the address of the caller's next piece is live at the entry; what is read is live before the read; what may be lent at a call is live before it; what is live after a step is live before it unless the
step writes all of it or begins its scope, after which its contents are undefined until they are written; and what is lent stays lent until the loan ends. No code is made from a frame that fails.

r[fiber.trace]
The program contains, for each piece, its function, its place in the source, and where the frame of its caller starts. The list of callers that an abort prints
goes through frames in a block as it does through frames on a stack.
