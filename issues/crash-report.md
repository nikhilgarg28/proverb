# A crash report with a stack trace

- **Kind:** task
- **Status:** open
- **Blocks:** nothing. The record of `become` calls (PR 678) needs it to be printed
- **Rules:** `ops.abort`, `overview.aborts`

## Goal

A program that crashes says where. Today `abort!` prints `proverb: explicit abort` and exits with
code 134, and a stack overflow prints nothing and exits with code 139.

## Required behavior

- A crash report prints what happened and one line for each call on the stack, with its function,
  file and line. It covers `abort!`, a stack overflow, and a bad memory access, which foreign code
  can cause.
- The compiler writes a table from code addresses to functions, files and lines, calls that were
  inlined included. It holds no variables and no types.
- A build option says who reads the table:
  - By default the program does not. It prints the addresses, relative to where it was loaded, and
    which build it is. `proverb run` and `proverb test` turn them into names. For a program that ran
    elsewhere, `proverb trace` does it from the saved report and the table of that build.
  - With the option set, the code that reads the table and the table itself are part of the program,
    and it prints the names itself.
- The option changes nothing about what a program means, what is proved of it, or its speed while
  it does not crash.
- The handler allocates nothing and runs on a stack of its own, since the normal one may be full and
  memory may be damaged.

The two forms print the same report, apart from who turns addresses into names.

## Order

1. The handler and the addresses. The LLVM backend already keeps frame pointers.
2. The table, and `proverb run`, `proverb test` and `proverb trace`.
3. The build option that puts the reader into the program.

## To find out

- What the table costs in compile time. The bound is the target for an edit (10 ms at 30,000
  functions). A table that is written only when a report needs it may cost an edit nothing.
- What the other backends need, Cranelift and C.
- A program with threads: whether the report covers the thread that crashed or all.

## Evidence

Rust puts the reader into every program, so a trace works anywhere. In a hello world built with
optimization, about 175 of 250 KB of code are for traces. Compiling the crate `proverb-syntax` took
5.3 s of CPU time without debug information, 6.2 s with lines only, and about 9 s with all of it.
These are single measurements on a busy machine.

A small C program with such a handler caught a stack overflow and listed the calls.

## Out of scope

A debugger's view of variables and types, and the record of `become` calls.

## How it is verified

- For an abort, a stack overflow and a bad access in C code, a test compares the printed functions
  and lines, with and without the option, in development and release builds.
- A test that a program built without the option has no code that reads the table.
- The compile-time benchmark, before and after the table.

## Log

### 2026-12-25, thread "Design provable low-level code control"

The owner asked whether Proverb should have its own crash report, and why Rust reads the table in
the program. The owner's answer: "The right goal long term is for it to be build option - if that's
set, tracing code goes in the binary else it's outside." The owner is happy with the reading outside
the program as the first form.
