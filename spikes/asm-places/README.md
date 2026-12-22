# Spike: registers as places

## Question

If the CPU is a struct whose fields are registers, and `asm` code borrows those
fields with `&mut`, do the ordinary borrow and contract rules hold on real
machine code? And do they cover assembly that ships today?

## What was tried

A standalone Lake package on Lean 4.36.0 with no dependencies. It does not
import or change `lean/`.

| File | What it shows |
|---|---|
| `AsmPlaces/Machine.lean` | Any architecture. `sound`: if every jump proves the facts its label asks for, the linked code never faults, and if it finishes, its promise holds. `exact`: the machine code is the written instructions, one for one and in order. |
| `AsmPlaces/Borrow.lean` | `unchanged`: whatever a signature does not lend by `&mut` comes back as it was. `call_rule`, `inline_wp`, `inline_labels`: a caller may reason about an instruction, or an `asm fn` expanded in place, from its signature alone. |
| `AsmPlaces/Calls.lean` | `calls_sound`: functions checked one at a time can be linked. Real calls, returns, tail jumps, recursion and jumps through a code pointer all go where they should. |
| `AsmPlaces/Rename.lean` | `Emb.checked`: code checked with registers left open stays checked for any choice of real registers that keeps different ones different and leaves fixed ones alone. |
| `AsmPlaces/X86.lean`, `RiscV.lean`, `Mem.lean`, `Limbs.lean` | Small models of the two architectures. The four files above are used with both, unchanged. |
| `AsmPlaces/AddN.lean` | The whole of libgcrypt's `_gcry_mpih_add_n` for x86-64: a carry flag live across the loop, and the result may overwrite an input. |
| `AsmPlaces/AddMul.lean` | The whole of GMP's `__gmpn_addmul_1` for RISC-V, which has no flags. |
| `AsmPlaces/Examples.lean` | AVX2 code cannot be checked without the fact that the processor has AVX2. Two open registers mapped to one break a proved contract. A load inside one page does not fault if one of its bytes may be read, which `strlen` needs. |
| `check_bytes.py` | Assembles the code printed by Lean and compares it with the two libraries. |
| `cpu_cases.c`, `CheckCpu.lean` | Runs 15 of the modelled x86-64 instructions on a real processor and replays the results on the model. |
| `registers/` | The same rules on today's compiler (main at 56646dc0b), with ordinary functions standing in for instructions. Check each with `proverb check`; the name says whether it is accepted. |
| `closures/` | A library function that lends the `Cpu` to a closure, on the same compiler. Registers can't be returned or stored. `ordinary_function` and `second_cpu` are accepted today and show what the "asm code calls only `asm fn`s" rule must stop. `memory_fact` and `call_as_closure_fact` show what the caller can no longer prove. |
| `needs/` | Registers found through `needs`. Today's compiler rejects all four, because a register is not `Fungible` (P0266). The names say what happens with that one check turned off in `crates/types/src/lib.rs`. |

To check it:

```
lake build
lake env lean --run Print.lean > printed.txt
python3 check_bytes.py printed.txt mpih-add1-asm.o addmul_1.o   # from libgcrypt.a (amd64) and libgmp.a (riscv64)
gcc -O1 -mno-red-zone -o cpu_cases cpu_cases.c && ./cpu_cases > cases.txt
lake env lean --run CheckCpu.lean cases.txt
```

## Answer

Yes for the rules, with a few extensions for the last third of real code.

- Every theorem above is proved, with no `sorry` and only Lean's standard axioms.
- Both routines match the shipped libraries instruction by instruction, byte
  for byte (14 on x86-64, 18 on RISC-V), ignoring padding and where jumps are
  encoded relative to it.
- The x86-64 model agreed with the processor on 15,000 of 15,000 runs.
- An `asm` block should be a language form, not a library function that takes a
  closure: the caller of a closure learns only what it returns.
- Calls can find registers through `needs`, by type, if `needs` accepts types
  that have only one value at a time.
- Of 4,064 hand-written functions in shipping libraries (glibc, OpenSSL, GMP,
  LuaJIT, x264 and others), the core rules cover 64% on x86-64 and 66% on ARM. Four extensions take that to 98% and 99%.

## What it does not show

- Proofs say what happens if the code finishes. Termination is not proved.
- A saved context, as in a fiber switch, needs a fact that says a stored
  address is safe to jump to. `Calls.lean` covers code pointers to functions
  with known signatures, not this.
- The RISC-V model has not been compared with hardware, and neither have the
  vector instructions, loads and stores of the x86-64 one.
- Today's compiler cannot yet prove a contract over a class of registers
  (`fn swap<A: Gpr, ..>`), so `registers/` proves things about fixed ones.
- One thread only: no atomics, signals or interrupts.
- The scan looks at control flow and registers. It says nothing about how hard
  the proofs would be.
