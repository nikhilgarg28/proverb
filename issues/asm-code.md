# Asm code

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0121; code that names machine instructions and registers
- **Rules:** `syntax.asm`, `asm.code`, `asm.arch`, `asm.reg.contents`, `asm.reg.read`, `asm.reg.join`, `asm.fn`, `asm.fn.needs`, `asm.mem.address`, `asm.mem.right`, `asm.cond`, `asm.flow`, `asm.exact`, `asm.instr`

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

Five choices are open. They are in order of how hard they are to change later. Six more follow from what
the owner has said, or are easy to change later, and hold unless he objects.

## To decide

A register is one of the CPU's few named slots, such as `rdi`. It holds 64 bits.

### A7. May proofs and contracts speak of a buffer's address?

Some fast instructions crash unless the address is a multiple of 16, 32 or 64. The caller has to know.

- **(a) Yes, as a number that only proofs see.**
  `fn fold(xs: &[u8]) needs(@(addr!(xs) % 32 === 0))`
- (b) No. Such a function tests the address at run time, or a type with a fixed alignment is the only
  way to pass such a buffer.

Recommended: (a). 30% of the scanned x86-64 functions need an aligned buffer and never test for it. It
narrows the decision "no pointer-integer casts": asm code can read a pointer's address as a number.
No number ever becomes a pointer, so an address still gives no right to memory. It costs two things.
The compiler has to pass a pointer wherever a signature speaks of an address, also where a copy would be
faster. And the proofs then rely on what every backend does with places: aligned, never at address 0
(today an empty slice is), and not within 4096 bytes of either end of memory, so that a loop may step
past the end of a buffer. A form for alignment alone was looked at, and needs the same rules.

### A1. When an instruction uses only a part of a number, must the code say so?

`cmp32` compares 32 bits, and `rdi` may hold 4294967297, whose low 32 bits are 1.

- **(a) Yes, unless a proof says that nothing is lost.** `cmp32(cpu.rdi.read<u32>(), 16)`
- (b) No, as in assembly. `cmp32(cpu.rdi, 16)` compares 1 with 16.

Recommended: (a), which is what `as` already does. About one in five of the x86-64 functions that
fit the design needs it, half of them once or twice. A change that loses nothing, such as reading a
`u32` as a `u64`, stays implicit. The type of a register is that of the last write. An enum of what it may
hold was looked at: it adds a proof to each read and says nothing new.

### A11. How is a memory address written?

- **(a) With methods.** `cpu.rdi.index(cpu.rcx, 8).at(16).mem(&xs[i])`
- (b) With operators. `mem(cpu.rdi + cpu.rcx * 8 + 16, &xs[i])`

In both, `&xs[i]` is the right to that element, and the proof is that the address is its address.

Recommended: (a). The CPU's sum wraps round at 2^64, and `+` in Proverb must not. (b) is shorter and
looks more like assembly. Every load and store has this form, so a later change would touch all asm code.

### A2. May asm code use instructions and registers without importing them?

- **(a) Yes.** `adc(..)` works, as `cpu` does.
- (b) No. Each file lists them: `use std::arch::x86_64::{adc, add, mov, ..};`

Recommended: (a). The twelve routines that a reviewer wrote use 10 to 30 of them each. It is an exception
to "no glob imports", whose reason was compile time, and this is one fixed table. The price is that a
reader has to know that `add` in asm code is the instruction, unless the program has an `asm fn` or a logic
fn of that name.

### A9. May ordinary code have a label on a plain block too?

`'done: { if bad { break 'done; } .. }` jumps forward to the end of the block. About 6% of the scanned
functions need it in asm code.

- **(a) Yes, one rule for all code.** RFC 0097 (loop labels, PR 443) then changes: it leaves this out today.
- (b) Only in asm code.

Recommended: (a). RFC 0097 leaves such labels out because nothing needed them, and says that they can
be added. In ordinary code they would be a convenience, since an early `return` from a small function
does the same. The reason for (a) is to have one rule and not two. This RFC is written for (b), so that
it does not wait for RFC 0097.

## Defaults

| # | Default | Why | Later |
|---|---|---|---|
| A3 | A test is one conditional jump, `if below() { .. }`, and not an expression over flags | It names one instruction, as everything in asm code does | Can be added |
| A4 | The language fixes which jumps `if` and `loop` become | Follows from "emitted exactly as written". `while` is two jumps a round, and a `loop` with its test at the end is one | Hard to change, so say so if you disagree |
| A5 | Only `std::arch` declares instructions | An instruction's text could hide a jump or a change of the stack. The cost is waiting for `std`: with the 300 most used, 29% of the scanned x86-64 functions still lack one | Any package could, once the compiler checks that the text is one harmless instruction |
| A6 | A load stays inside what it was lent, even where reading past the end cannot crash | A pointer gives no right to memory. By their names, 148 of 247 x86-64 string functions of glibc may read past the end, and those need another form | The first thing to add, as a load of its own form |
| A8 | Left out: MMX and x87, scalable vectors, computed jumps, jumps into a loop, stack switches, system calls, CPU modes, atomics | MMX and x87 are old and block 12% of the x86-64 functions, and computed jumps 5% (11% on aarch64), mostly in LuaJIT | Fiber switches and atomics next, by need |
| A10 | `_` keeps working as today where a register was copied from a variable | A routine that multiplies copies needs one more line of proof for each product. The first version of this page said that it could not be proved, which was wrong | Can be added for all functions at once |

## Log

### 2026-12-24

Raised with the draft of RFC 0121. The first review, by three independent reviewers, corrected the reason given
for A6, added A9 and A10, and made arithmetic on a pointer give a number (A7). The second, by three others, led to labels on
blocks (A9), to facts about addresses in ordinary contracts and at the ends of memory (A7), and to
higher search limits. The third, by one more, looked at those changes and kept addresses out of logic fns.

The fourth, by three more, tried random programs on a CPU, attacked the rules for addresses and
argued against each recommendation. It led to addresses as numbers that go with a name (A7), to `.read` where a
read drops bytes (A1, whose recommendation changed), to A11, and to A10 as it is now. The numbers for
A1 and the reason for A3 are corrected.

The fifth, by three more, repeated the random programs and found four serious problems at the edges:
an address in the type of a result, a tuple of places, the length of a right to memory, and
two rules that disagreed on a register that an instruction both reads and writes. All are fixed.

The sixth, by one more, found that the rules for registers, joins and loops hold, and four serious
problems in the facts about addresses. Two of them proved `False` without any asm code. The facts are
now about whole variables and borrows only, and a part's address is worked out from them. That
replaced three rules.

The seventh, by one more, found one serious problem in that rule: two slices that an accessor
lends as a tuple have no fixed distance. Each part of a tuple that is lent now has an address of its own.

The eighth, by one more, looked only at that fix and found nothing serious. Its two clarifications are in.
