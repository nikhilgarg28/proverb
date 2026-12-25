# A record of recent `become` calls for stack traces

- **Kind:** task
- **Status:** later
- **Blocks:** nothing. Readable stack traces of state machines written with `become`
- **Rules:** `call.become`

## Goal

A tail call reuses the stack frame of the function that makes it, so a stack trace shows the current
function and the caller of the first one, and none between. A crash should also show how the program
came to the current function.

## Required behavior

- Each thread keeps the last 16 moves by `become` from one function to a different one. The next move
  overwrites the oldest. A function that goes on in itself adds nothing.
- Development builds keep the record. Release builds do not, unless a build flag asks for it.
- A crash report prints the record beside the function that was reached, oldest first, and says that
  older moves are not kept.
- The record is not part of what a program means. No proof and no program can read it.

It needs a crash report to print it. Proverb has none today: a debugger does not know the record.

## Evidence

A scanner with three states in C, where every byte is one tail call, compiled by LLVM 18 on a busy
machine:

| | Time per byte | Stack |
|---|---|---|
| Plain tail calls | 2.7 ns | fixed |
| A frame of 16 bytes kept for each call | 12.4 ns | 16 bytes more per call |
| Each call recorded | 3.1 ns | fixed |
| Only moves to another function recorded | 2.9 ns | fixed |

Kept frames are not an option: a stack of 8 MB is full after about 500,000 calls, and `become`
promises that the stack does not grow.

## Out of scope

The crash report itself, and source positions of inlined code, which need debug information.

## How it is verified

- A program with a million moves that then aborts prints the last 16 and runs in a small stack.
- A test that a release build without the flag has no code for the record.

## Log

### 2026-12-25, PR #678

The owner asked how stack traces look with `become` and whether a nearly empty frame could be kept.
The measurements above were made for the answer. The owner asked to file the record as an issue,
since it is not essential and can come at any time.
