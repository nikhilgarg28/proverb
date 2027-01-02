# What the build of asm code leaves open

- **Kind:** task
- **Status:** open
- **Blocks:** all examples of RFCs 0121 and 0130 giving the result they state
- **Rules:** `asm.reg.facts`, `asm.instr.params`, `asm.jump`, `asm.label`

## Goal

Blocks with general registers, labels and jumps run from source, with proofs, through every
backend. The 127 accepted examples in `litmus-packages/asm-code` state the intended behavior.
Some still need vectors, `flags` in source, label tables or more instructions. This issue tracks
gaps in the features that the compiler implements.

## Required behavior

1. **The form of an operand** (`asm.operand.form.contract`, the build of RFC 0169). `operand!` stands in
   the contracts of instructions and in asm code, and an operand without an encoding is an error there.
   - A const parameter as an operand has no form yet. It waits for RFC 0138.
   - `flags`, numbered registers of vectors and label operands have no form that a contract asks about.
   - Only a function's result keeps what a changed variable gave it, see 7.
2. **`by` and a read.** After `let () # (same) = mov(&mut rax, rcx);`,
   `prove!(rax === Set(rcx.get())) by same` is refused, and the same without `by same` is accepted.
   `by` compares the two propositions as written, and does not know that `rcx.get()` is what `rcx`
   was given. Example: `asm-code/instruction-names-its-fact.accept`.
3. **`Set(e)` before the register.** `prove!(Set(1) === rax)` is an error that says to write the
   register first. `asm.reg` says that `Set` alone is always the variant of a register's type.
4. **What an instruction that jumps writes.** `loop_` counts `rcx` down and may jump. A fact about
   `rcx` before it ends on both ways, which is right, and the message for one that is used at the
   label does not name `loop_` as what wrote it.
5. **Messages.** Where a register is not `Set`, RFC 0121 shows a message that names the jump that
   comes in without writing it. The compiler says only that it cannot prove that the register holds a
   value.
6. **The cost of an edit.** Cranelift has no assembler. A development build and `proverb test` let LLVM
   compile each different block as a small function, one object per source file, and call it. With one
   block in the file, an edit of it costs 1.7 ms for that; with 50 blocks, 11 ms, because the file's
   other blocks are compiled again. Caching each block by itself would end that. Checking is the larger
   part: 50 blocks of two instructions add about 0.5 s to a build that has nothing cached. A test that
   reaches a block is not run by the just-in-time path (`UnitCatalog`), but built and linked.
7. **Operands in memory** (`asm.operand.memory`, the build of RFC 0142). Instructions name variables and
   stack data of the function, and parts of them.
   - A C build needs a free register for the address of each place, because GCC writes a memory operand
     in the other assembler syntax than the lines have. A block that leaves too few is a `#error`.
   - Two places of a block that overlap, such as a pair and its field, are refused. No instruction takes
     an operand wide enough to get there from source.
   - After the block, all that an instruction proved goes if it names a variable in memory that the
     block changed, also what it proved of registers and flags alone. So after
     `let v = asm .. { mov_mem(&mut s, 9); mov(&mut rax, s); rax.get() }` it is not known that `v` is 9,
     which `asm.block.facts` promises. Where the block's value is the function's result, its `gives`
     are proved with all that is known at the block's end. What a label's `needs` say of such
     a variable stays, about the value it had there.
   - A part of a variable or an element of stack data can't be the first thing written, since the core
     does not follow an array by its elements.
   - A closure whose block has instructions that write the flags is refused with P0225.
8. **Memory behind a borrow** (`asm.mem.address`, `asm.mem.right`, the build of RFC 0149). A block takes
   `p.ptr()` as an input, and an instruction takes `rdi.index(rcx, 8).at(16).mem(&xs[i])`.
   - `x.ptr()` stands in contracts and proofs for a variable, a parameter that is lent, and the fields and
     elements of these. Refused with P0292 for now: a range, `xs[1..].ptr()`; a static; what a pattern
     finds in an enum; an element in a signature. A tuple of places lent for a parameter whose pointer the
     signature names is refused where it is called.
   - A contract that names `x.ptr()` has a hidden `needs` entry in the core, the pointer, with the place it
     is for (`core.place.ptr.param`). The caller passes the pointer it named for the place it lends.
   - The contract of a closure type can't name `x.ptr()`, since closure types have no contracts yet.
   - `is_aligned` reads the address through a function of `foundation::mem` whose body the compiler
     writes, `r := addr q`. `core.rval.addr` says that the compiler writes it for the inputs of a block
     only, and `asm.mem.address` asks for `is_aligned` on every target, where there may be no block.
   - `@aligned(xs.ptr(), 32)` is refused with P0300, as `@f(..)` is for any logic fn `f`. Written out,
     `@(aligned(xs.ptr(), 32))`, it works. Example: `asm-code/is-aligned.accept`.
   - A grant's memory is not built. That `p.addr()` of a `Ptr` `p` is above 0 is not stated yet, and
     neither is how it follows from `p.block_addr()`.
   - An operand holds an unsigned integer of the instruction's width, so a `usize` is a `u64` there. A
     `bool`, a `char` or eight bytes of a slice is refused with P0200. They wait for `transmute`
     (RFC 0111), whose conversions they would repeat.
   - A pointer in memory is loaded as its address, and `rax.ptr(snap!(p))` gives the pointer back
     (RFC 0158). An instruction that writes memory does not store one yet. The core takes any enum of
     nothing and one pointer where RFC 0158 names `Option<Ptr<T>>`; the type checker takes only that.
   - A block that names a variable and also reaches it by its address, or asks for its address in a
     contract, takes the variable itself and not a copy, in every backend. Each such variable needs a
     register that the block leaves alone. Whether two places may be one is decided by the variable, so
     two fields of one variable count as one.
9. **Parts of registers and addresses as inputs** (`asm.reg.read`, `core.asm.part`, `core.asm.addr`, the
   build of RFC 0153). `u32()`, `u16()`, `u8()` and `usize()` read a register where its value leaves a
   block, and as an input of an instruction; the first three also in logical code. `lea` takes an address.
   - Reads of a register as a signed number, a `bool` or a `char` are not built.
10. **Facts with a condition.** The search uses `p ==> r + 1 === n` where the goal is its conclusion. It
   does not use it as a step of an arithmetic proof unless `p` stands in scope as written, though it
   splits an `||` for that. This is so in all code. So a contract of an instruction says what happens
   where a number wraps by one equation, as `add` and `inc` do, or by an `||`, as `dec` and `loop_` do.
11. **A jump that does not reach** (`asm.exact`). `jrcxz`, `loop_`, `tbz` and the conditional jumps of
   ARM64 and RISC-V reach only so far. With 128 `nop` between `jrcxz` and its label, the assembler
   refuses the block, and the error is about the generated code. It has to point at the instruction in
   the source, which needs a map from the lines of a block to its statements.
12. **The table's tests.** What an emulator does wrong passes for what the CPU does: `ctzw` of RISC-V
   differs between versions 7.2 and 10.0 of QEMU. The run does not record which version it used.

13. **A fact about a register, used after the register is written** (`asm.reg.facts`). Proofs that the
   search found on the branch before it was joined with main need a step written out now. After
   `mul`, say `prove!(r8.get() + r9.get() * 18446744073709551616 === x * y);` on the registers before
   writing them to variables. The same shows without asm code on main: a proof by `linear` that needs
   two equalities rewritten first isn't found. A likely cause is the table of facts of RFC 0201
   replacing search steps, which is not confirmed.
   In `asm-code/alias-of-a-fixed-register.accept`, the product guarantee after `mul(rcx)` and
   `acc.get()` also gets P0312. The cause of that failure has yet to be isolated.
14. **Labels that ask for more than a proof** (`asm.label`). A `needs` entry of a label that is a
   permission or another value is refused with P0300, so
   `asm-code/label-passes-a-permission-on.accept` and `label-took-the-permission.reject` don't give the
   result they state.

## Verification

The examples named above give the result they state. An edit of one block in a file of 50 costs no more
to assemble than in a file of one.

## Notes for review

The contracts of the jumps on one flag state two implications, `taken ==> p` and `!taken ==> !p`,
where the RFC writes `taken === ..`. That is what a jump's two ways need, and `ja`, `jbe` and `loop_`
have the same form.

## Log

### 2026-12-25, the build of labels
Opened with the state above.

### 2026-12-25, development builds
The owner wants blocks to run in development builds before asm code counts as done. They do now, and in
`proverb test`.

### 2026-12-25, operands in memory
Variables and stack data of the function are operands, in every backend. What is missing is in 7.

### 2026-12-26, memory behind a borrow
Loads and stores through an address run in every backend. What is missing is in 8.

### 2026-12-26, parts of registers
A block gives the low part of a register. `zero` and `neg` are declared. What is missing is in 9.

### 2026-12-26, parts and addresses as inputs
`mov32(&mut rax, rcx.u32())` and `lea(&mut rax, rdi.index(rcx, 8).at(16))` run in every backend. What is
missing is in 9.

### 2026-12-26, names of registers
`let acc = &mut rax;` names a register, also after a jump and for an instruction that takes it by its
`needs`.

### 2026-12-26, a `usize` in memory
It is read and written as a `u64`. The owner decided that a `bool` and a `char` in memory wait for
`transmute`, and that a pointer in memory gets one rule, built with `.addr()` in logical code.

### 2026-12-26, the address of a pointer
The heap's pair is `block_addr()`, and `p.addr()` is the number in proofs.

### 2026-12-26, pointers in memory (RFC 0158)
`mov(&mut rax, rdi.mem(&p.next))` and `rax.ptr(snap!(p.next))` are built, for `Ptr<T>`. The core takes
any enum of nothing and one pointer, `Option<Ptr<T>>` among them, which source programs can load once
`Option` is `Copy` where its type is (RFC 0162). Storing a pointer from a register isn't built.

### 2026-12-26, addresses in contracts and proofs
`needs(@(aligned(xs.ptr(), 32)))` and `xs.is_aligned(32)` work, and proofs know the alignment of a place
that has bytes, and that a place written twice has one address, as `xs[i..]` in a test and in the call
after it. An equation of two `Ptr` variables that the program states does not give one of their
addresses yet. What else is missing is in 8.

### 2026-12-26, forms of operands (RFC 0169)
`operand!` and the conditions of the declared instructions are built. An operand that the CPU cannot
encode is an error that points at it and names the condition. A value that an instruction stores is now
known to arithmetic proofs.

### 2026-12-26, features of the CPU (`asm.arch.has`)
`popcnt` and `mulx` are declared, and ask for `@Has(Popcnt)` and `@Has(Bmi2)`. A call without the proof is an
error that names the feature. `has_popcnt()` isn't built: it keeps the CPU's answer in an atomic, which
`foundation` doesn't have yet. Where the program's target has the feature it is to be the constant `true`,
which code generation fills in, since `foundation` is checked once for every target (RFC 0171, proposed).

### 2026-12-26, the instruction table
`foundation/arch/x86_64.template` is a table of the integer instructions, and `cargo xtask std` writes the
285 declarations from it. `cargo xtask diff-instructions` runs each on this CPU with random operands and
numbers and compares the result with the contract (`trusted.instructions`). Not declared yet: what works
on the stack (`push`, `pop`), on a whole range of memory (`rep movs`), on memory at a bit offset, and
signed `mul`. The parity flag's value and that of the overflow flag, except after `cmp`, are not stated.
For each program the 250 new declarations cost about 7 ms in a check with a developer build of the
compiler. A build has only the module of its own architecture (`asm.arch`), so the other tables don't add
to it. The prebuilt standard library is one file for each architecture.

### 2026-12-26, the instruction table for aarch64
`foundation/arch/aarch64.template` gives 308 declarations. `cargo xtask diff-instructions` runs them in an
emulator, `qemu-aarch64`, which needs an ARM64 C library to link the program that it runs. Whole programs
with asm code for aarch64 build with the C backend; the other two backends only make x86-64 code. Not
declared yet: loads and stores that also change the address, the bitwise constants whose pattern repeats,
`rbit`, `rev16`, `rev32`, `ccmp`, and all vectors. `x18` is left out, since platforms reserve it, and
`x29` is refused as `rbp` is: Clang 18 crashes on a block that has it, at `-O0`.

### 2026-12-26, riscv64
`foundation/arch/riscv64.template` gives 113 declarations (RFC 0172), which `cargo xtask diff-instructions`
runs in `qemu-riscv64`. The emulator loads from any address, so it doesn't notice a missing `mem_aligned`, and it
has all three bit extensions, so it doesn't notice a missing `Has`. Not declared yet: `add_address`, jump
tables, `mulh` and the signed divisions, and what the RFC leaves out. `s0` is refused, as `rbp` and `x29`
are: Clang 18 loses what a block at `-O0` keeps in it. A jump whose label is out of its reach is an
invalid program for the backends (`verify.rs`), so the message names no place in the source.

### 2026-12-27, two values at once on aarch64
`ldp`, `stp` and `ldpsw` ask with `adjacent` that their second operand follows the first. The text has the
address of the first alone, so it is checked against the shorter reach of a pair, and the second against
one step more (`neighbours`). `swap` of two elements by `ldp` and `stp` runs, but a contract that says
that the elements are swapped is not proved, for two stores one after the other and for ordinary
assignments of elements too.

### 2026-12-27, a review of the build
A review of pull request 922 found five things that the rules refuse and the compiler took, and a wrong
jump that the table's tests let pass. They are fixed: calls inside arguments, fields and proofs of a
block; registers in structs, variables, type arguments and associated types; a second error in a block for
another CPU; and facts about a place written through an address. What is left of the review is in 11
and 12. `popcnt` and `cpop` now say which number they count, `count_finite` of `foundation::logical`,
where the contract used to give only its bounds.

### 2027-01-01, joined with main
The build was joined with main as of 2027-01-01. Some proofs in the compiler's tests of asm code now
state a step that the search found before (13).
