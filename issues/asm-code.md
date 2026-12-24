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
| A5 | Who may declare an instruction? | (a) `std::arch` only; (b) any package, with `trusted`, as for C functions | (a) at first. The missing ones can be added to `std` |
| A6 | May an instruction read past the end of what it was lent, inside one aligned block? | (a) no; (b) yes, with special instructions whose extra bytes are unknown numbers | (a) at first. 148 of 247 x86-64 string functions in the C library do this, mostly because they do not know the length, which a Proverb slice does |
| A7 | May asm code read a pointer's address as a number? | (a) yes, and never the reverse; (b) no, with instructions of their own for pointers | (a). Shipped code adds to and compares pointers all the time |
| A8 | What is left out at first? | MMX and x87, computed jumps, jumps into a loop, stack switches, system calls, CPU modes, atomics | as listed. Fiber switches and atomics are the ones to add next |

## Log

### 2026-12-24

Raised with the draft of RFC 0121.
