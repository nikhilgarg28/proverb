# LLVM backend

This backend lowers verified runtime IR directly to LLVM IR and emits PIC
objects: ELF for Linux on x86-64 and 64-bit ARM, and Mach-O for macOS on
Apple silicon. It does not translate through C. It works with
the shared library of LLVM 23 or 19 and loads it lazily: `libLLVM-23.so` if it
is installed, else `libLLVM-19.so` (`libllvm19` on Debian/Ubuntu). On macOS it
looks for Homebrew's `llvm@23`, `llvm` and `llvm@19`.
`PROVERB_LLVM_LIBRARY` can select an absolute path instead. A Rust toolchain
ships LLVM 23 in its sysroot, as `lib/libLLVM.so.23.*` on Linux and
`lib/libLLVM.dylib` on macOS. What cargo runs on macOS, such as this
repository's tests, finds that one by itself if Homebrew has none.
Other backends and `check` do not load LLVM. The version is checked before
initializing the target. Rust builds need neither LLVM development headers
nor `llvm-config`; the small C API boundary is isolated in `src/llvm.rs`.

`emit` performs shared backend preparation; `emit_prepared` reuses it.
`emit_executable_prepared` additionally requires the sealed entry token from
checked core. Both compilation profiles accept the same concrete runtime IR,
including generic specialization and dictionary callbacks. Supported forms
match Cranelift: fixed integers, bool, unit, structs, tagged enums, arrays,
slices, borrowed arguments, function pointers, immutable statics and the five
explicit model memory bindings. Unknown trusted calls require an explicit
binding. Publication eligibility remains shared backend policy.

Development uses LLVM's `default<O0>` pass pipeline and no machine optimization;
release uses `default<O3>` and aggressive machine optimization. There is no
fast math, LTO, source debug information, unwind information, incremental
cache or cross compilation. The default CPU is the oldest that the
system runs on: x86-64's baseline, any 64-bit ARM on Linux, the M1 on macOS.
This makes output independent of the build machine's optional instructions.
`NativeOptions::cpu` (`--target-cpu`) selects a newer x86-64 level or the
build machine's own features.
Objects retain frame pointers. Core target assumptions must match the host.

Every function has LLVM's inline stack probes. A frame of 4 KiB or more touches
each of its pages in order on entry, so that a stack overflow always faults on
the guard page and never writes to the memory beyond it. A smaller frame has
no extra code.

Signed/unsigned overflow intrinsics preserve checked addition, subtraction
and multiplication at every supported width. Division/remainder use signed
or unsigned instructions; signed MIN / -1 is guarded. Shifts use `shl`,
`lshr` or `ashr` without no-overflow flags; bitwise operations retain operand
width. u32 counts are converted to the instruction width after core proves
they are below the operand width. Core also proves nonzero divisors. Assertions, explicit aborts and allocation failures print a
message and call libc `abort`, including at O3. Division retains a nonzero
guard before LLVM `udiv`; checked core already requires that fact. A value
of up to four words is copied by the words that a call would pass, all loaded
before any is stored, so a pointer is never cut in half. Larger copies use
`memmove`. Both allow overlapping storage. Temporaries are allocated
in the function entry, so loops do not accumulate stack allocations.
Zero-sized values consume no storage or ABI payload; effects still execute.

Lowering passes what core proved on to LLVM, and never searches for a proof:

- An operation or conversion proved in range carries `nuw`, `nsw` or `nneg`.
- A loaded `bool` is 0 or 1.
- A borrowed parameter is `noalias` and `dereferenceable`, and `readonly` for
  `&`. Core rejects a call where another argument overlaps a place borrowed by
  `&mut` (`core.check.call`), so this needs no analysis here. A parameter of a
  foreign function carries no such promise.
- A borrowed slice is passed as the address of its elements and its length, so
  the same promise is about the elements. Behind the address of the two, LLVM
  can't tell the elements of two slices apart. The function keeps the pair in a
  slot of its own: erasure never returns the address of the pair
  (`Cx::descriptor`). A foreign function takes the address of the pair.
- The length of a slice is a `usize`, and carries a `range`: no value has more
  than `isize::MAX` bytes (`mach.value.size`), so a slice has at most that many
  bytes of elements. Without it LLVM can't rule out that a counter beside the
  index overflows, and compares one element at a time in such a search.
  Elements without bytes have no such limit, so their length has no `range`.
- A parameter borrowed by `&mut` is also `writable`, except a slice. A value
  comes back to the place in any case (`values.modes.meaning`), so LLVM may
  write there where the body doesn't. A loop that counts through a borrow only
  for some elements then keeps the count in a register and uses SIMD.
- Every element of a borrowed slice parameter is `dereferenceable`, so that a
  search may load several elements before it knows that it needs them all.
  Only a function that runs a loop, or calls one that does, says so. Inlined
  into a loop, the statement would keep LLVM from vectorizing a search.
  This needs LLVM 23: LLVM 19 accepts only a constant size there.
  LLVM 23 uses it only where it cannot see how the slice was cut out of a
  larger one, so not for a search inlined into a call like `find(&xs[n..], x)`.
- A parameter that `needs` compares with a number, as in `0 < n && n <= 4096`,
  carries a `range`. Erasure reads the numbers off the signature
  (`Param::limits`), so other facts about a parameter are not passed on.
- An `absurd` statement is `unreachable`. A match checks its tag apart from
  choosing an arm, so that an impossible arm leaves no test behind. In a
  release build a match on an enum that only checked code can write trusts its
  tag and uses `unreachable` for the arm of no variant; a tag that names no
  variant still aborts for an `extern enum`, for an enum stored as a pointer
  or without a tag, and in every development build.

Object accesses do not use `inbounds`.

Native layouts are shared with Cranelift in `proverb-codegen::native_layout`.
Proverb functions call each other with LLVM's `swiftcc`, also through function
pointers. A value of up to four words (32 bytes) is passed and returned as its
words: a pointer where the word holds one in every variant that uses it, and
otherwise an integer. An array of numbers smaller than a word, if it is larger
than one, travels as 16-byte vectors. `native_layout::words` decides from the
type and its layout alone. A field that starts inside one word and ends in the
next has words of its own, so the backend accesses the shared word in pieces
that match them. Otherwise LLVM keeps the value in memory after inlining. Larger
values use addresses with callee copies and an explicit result destination.
A borrow is an address, and a borrowed slice also a length. Extern adapters
implement the integer class of the host's C ABI, which
[`c_call`](../codegen/src/c_call.rs) describes for this backend and Cranelift.
Eightbyte marshaling uses padded storage rather than out-of-bounds loads.
Only named exports have external linkage; ordinary functions and private
extern adapters are internal. The C backend renders the common public header.
Internal representations make no public ABI stability promise.

`[x; N]` is a loop that stores one element at a time. LLVM turns it into a
memset or vector stores, and unrolls a short one.

A release build lowers only the functions and statics that the executable's
entry and the named exports reach. Development lowers every function.
Text lowering runs in parallel per function with deterministic assembly order.
A single LLVM module permits optimization across private functions. Each
emission owns a separate context and target machine; only API pointers and
once-only target registration are shared. LLVM verifies the input module and
the resulting module before object generation, and each optimization pass
only in compilers built with debug assertions.
`Output` reports lowering, LLVM setup/verification, optimization and machine
code/object emission separately. `--emit llvm-ir` retains the verified module
after the selected optimization pipeline; like `--emit clif`, this still runs
object generation. C compilation is zero for this backend; executable linking
uses `CC` and is timed separately by the driver.

`cargo xtask diff-run --fuzz 200` compares sanitized optimized C, both Cranelift
profiles and LLVM O0/O3 with Lean. `--backend llvm` runs just the LLVM pair.
The testkit also executes the accepted Lean fixtures, rejects invalid inputs,
compares generic source in both compilation strategies, checks separate C
callers and shared-library symbols, exercises C aggregate register/stack
boundaries, and checks deterministic output across worker counts. Native
objects are not sanitizer-instrumented. These are differential regression
tests, not a proof of backend equivalence.

The same lowering handles 128-bit internal scalars using LLVM `i128`,
including the signed and unsigned overflow intrinsics. Linking may need
the system compiler runtime for wide division and remainder.
