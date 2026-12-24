# Asm code

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0121; code that names machine instructions and registers
- **Rules:** `syntax.asm`, `asm.code`, `asm.arch`, `asm.reg.contents`, `asm.reg.read`, `asm.reg.join`, `asm.fn`, `asm.fn.needs`, `asm.mem.right`, `asm.cond`, `asm.flow`, `asm.exact`, `asm.instr`

## Question

How does a program say exactly which instructions run, and still prove what it does?
[RFC 0121](../design/rfcs/0121-asm-code.md) proposes asm blocks and `asm fn`s. In the discussion of
2026-12-22 to 2026-12-24 the owner chose these:

- instructions are emitted exactly as written, and as many as possible are offered;
- an instruction is an `asm fn`, and asm code calls nothing but `asm fn`s;
- `asm` is a keyword and needs no permission;
- each register has a type of its own, which says what it holds;
- the registers and flags that an instruction fixes are not written at a call;
- a register that has not been written cannot be read;
- a pointer in a register gives no right to memory.

Registers as fields of `cpu`, borrowed as places, is the form that the owner called the strongest so far.

These choices are open.

| # | Question | Options | Recommended |
|---|---|---|---|
| A1 | What is the type of a register whose contents change? | (a) the type of the last write, and an instruction may read the same bits as another number type; (b) an enum of what it may hold, with a proof at each read; (c) plain bits, with their meaning only in proofs | (a). With exact types only, 5% of the scanned x86-64 functions fit |
| A2 | How does asm code name instructions? | (a) those of the build's architecture are found without a `use`; (b) a `use` that lists each; there are no glob imports, so a block may need twenty names | (a) |
| A3 | What is the test of an `if` in asm code? | (a) a condition such as `below()`, which is one conditional jump; (b) an expression over flags, `cpu.carry`, from which the compiler picks a jump | (a), since most jumps read two or three flags |
| A4 | Does the language fix the jumps that `if` and `loop` become? | (a) yes, by a table; (b) no, only their number and order is promised | (a). Rewritten routines then match the shipped ones |
| A5 | Who may declare an instruction? | (a) `std::arch` only; (b) any package, with `trusted`, as for C functions | (a) at first, because an instruction's text could also hold a jump or a change of the stack pointer. The cost is waiting for `std`: with the 300 most used mnemonics, 29% of the scanned x86-64 functions still lack one |
| A6 | May an instruction read past the end of what it was lent, inside one aligned block? | (a) no; (b) yes, in an operand of its own form, with a proof that the bytes are in one aligned block with a byte that was lent, and the extra bytes unknown | (a) at first, and (b) as the first thing to add. 148 of 247 x86-64 string functions in the C library may do this. Those that know the length do it too, to handle a short or unaligned end without a loop over bytes, so with (a) such a routine needs one more branch or a masked load |
| A7 | What may proofs and asm code know of an address? | (a) asm code reads a pointer's address as a number, never the reverse, so arithmetic on a pointer gives a number; any contract may speak of the address of a borrow (`addr!`), and no place lies within 4096 bytes of either end of memory; (b) asm code has instructions of their own for pointers, and only it speaks of addresses | (a). It narrows the decision "no pointer-integer casts". Shipped code adds to and compares pointers all the time, 30% of the x86-64 functions need an aligned buffer from their caller, and loops step past the end of a buffer. A block that wants to give back a pointer into a slice gives the index |
| A8 | What is left out at first? | MMX and x87, scalable vectors (SVE), computed jumps, jumps into a loop, stack switches, system calls, CPU modes, atomics | as listed. Fiber switches and atomics are the ones to add next |
| A9 | How is a forward jump to a shared point written? | (a) a label on a plain block, `'done: { .. break 'done; .. }`, in asm code only; (b) the same in ordinary code too, as a change to RFC 0097, which leaves it out and says it can be added; (c) a labeled loop that runs once | (b), and the RFC is written for (a), which it needs. About 6% of the scanned functions need such a jump. With (c), facts reach the shared point only when a line in the loop repeats them |
| A10 | May a hole put `e` for `final!(d)` where the contract of a call says `final!(d) === e`? | (a) yes, for any function, as if the call had assigned `e`; (b) no, and the author writes a proof step after each `mov` that matters | (a), as a change to the rules of RFC 0104, in an RFC of its own. The contract gives the direction, so there is nothing to tell the hole, and it removes a fact and an unknown for every `mov`. Without it a product of two registers is not known to be the product of what was moved into them |

## Log

### 2026-12-24

Raised with the draft of RFC 0121. The first review, by three independent reviewers, corrected the reason given
for A6, added A9 and A10, and made arithmetic on a pointer give a number (A7). The second, by three others, led to labels on
blocks (A9), to facts about addresses in ordinary contracts and at the ends of memory (A7), and to
higher search limits. The third, by one more, looked at those changes and kept addresses out of logic fns.
