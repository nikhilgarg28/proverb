# Trust model

What must be believed for a checked Proverb program to mean what its
contracts say. This page changes only with an accepted
[design record](README.md).

## Not trusted

The parser, name resolution, type checking, elaboration and proof search.
Whatever they produce is a core program with proof terms, and the core
checker and the kernel examine all of it. A mistake in them yields a
program that is rejected, or one that is safe and not what was meant.
One check of the type checker is the exception, `trusted.reference-check`
below. Name resolution, type checking and elaboration are each compared with a
second implementation in Lean, and the parser with property tests
([lean references](lean-references.md)), to find mistakes of the second
kind.

## Trusted components

| ID | Component | What it must get right | What would detect a violation | Discharged by |
|---|---|---|---|---|
| `trusted.core-checker` | The compiler's core checker | Accepting a core program only when the rules of chapter 13 do. A dev build checks a program while its holes are filled, each term found where it is used, so there it must also write each term where it was checked (`fill.rs`, [decision](decisions/dev-builds-check-a-function-once.md)) | Comparison with the Lean checker on the corpus, on random and mutated programs and on all small programs; the litmus examples that must be rejected. A release build, the build of std and the litmus tests check the program again with the terms written in | Tested. No proof exists that a program accepted under these rules is safe (`core.sound.statement`) |
| `trusted.kernel` | The independent Rust proof kernel | Accepting a proof term only if it proves its proposition | Verdicts compared with Lean on the same terms, claimed types and logical environment; every accepted term in the comparison checked again by Lean | Design accepted: [compiler](compiler.md#who-is-trusted). Implementation and comparison remain M5 work; correctness is not proved |
| `trusted.kernel.linear` (RFC 0147) | The kernel's check of arithmetic certificates (`logic.hole.linear.certificate`): about 230 lines that read a statement and add up comparisons | Computing `Lin.Holds` and `Lin.ok` of numerals as `lean/Proverb/LinearCertificate.lean` defines them. That a statement whose steps check is true needs no trust: Lean proves it of those definitions (`Lin.holds`) | `cargo xtask diff-proof` gives Lean and the kernel the same certificates, correct ones and ones damaged at random, and Lean checks again every proof that the kernel accepts | Tested |
| `trusted.core-format` | Reading and writing the core | That the program checked is the program compiled | Round trips; one schema for both sides | Tested |
| `trusted.reference-check` (RFC 0105) | The type checker's test of which functions build a reference | Refusing every function that runs, other than the three of `mod.std.trusted.checked`, that builds a `Ref` or a `RefMut` or changes a field of one. The core does not repeat it. Outside `std::lifetime` the fields are private, so it matters only for code of that module and its descendants | Tests that add such functions to `std::lifetime`; review of that module | Tested |
| `trusted.erasure` | Erasure | Removing permissions, proofs and logical values without changing what runs, and preserving checked foreign-entry classification and the type properties needed for backend publication checks | The compiled program against the model's interpreter | Not proved |
| `trusted.backend` | Code generation, the C compiler and the linker | Preserving the meaning of the erased core, giving every type the size and alignment of `mach.value.size`, which proofs compute, selecting executable entries from checked original signatures before erasure, and exposing only approved foreign entries and type layouts. With asm code (RFC 0121, accepted, not implemented), also placing a block's instructions and jumps unchanged with the registers they name, keeping the code around them correct for what they change, treating a pointer whose address asm code reads as one that may come back from it (`asm.exact`), and hiding from the optimizer where the number in a register came from when it becomes a pointer (`core.asm.ptr.code`) | Run results against the interpreter; sanitizers | Not proved |
| `trusted.model` | The Lean model | That it states the rules the specification intends | Review; the litmus examples | The specification is the authority; a disagreement is a defect in one of them |

## Trusted rules

Rules the checker assumes. Each is a function with a contract and no checked
body, but for *Project* and *Split* of `trusted.lifetimes`, whose bodies are
checked.

| ID | Rules | What they assert | What would detect a violation | Discharged by |
|---|---|---|---|---|
| `trusted.deeds` | Create, Split, Join, Update, Validate, One-or-two (`perm.rules`): the erased trusted functions of `std::perm::Deed` (`perm.struct`, `fn.erase`) | Each preserves the invariant on deeds | – | `Charter.step_inv`, `validate`, `validate_two`, `one_or_two` in `lean/Proverb/Ledger.lean` prove the existing nonempty-ledger formulation. The empty-validity law and unconditional invariant of [charter-empty](charter-empty.md) await [reconciliation](../issues/core-semantics-reconciliation.md) |
| `trusted.memory` | The memory primitives (`mem.trusted`) | Each, given the permission for the matching logical cell or region, preserves its holdings, physical storage agreement and provenance | Random programs run by the interpreter | Not proved for the primitives as declared. For one-cell Heap blocks of the machine model of [RFC 0082](rfcs/0082-machine-model.md), `init_triple`, `take_triple` and the exchanges `carve` and `uncarve` around allocation and free (`lean/Proverb/Machine/HeapOps.lean`), and `via_read`, `via_load` and `via_write` (`lean/Proverb/Machine/Place.lean`), prove that the corresponding steps keep the Heap's invariant. No proof connects them to the contracts of `mem.trusted`. Ranges, fractions, `Raw` and the revised zero-sized cell identities await reconciliation. Origin creation reuses Create; no new primitive is trusted |
| `trusted.lifetimes` | The eleven rules of the lifetime library (`life.rules`), trusted declarations of `std::lifetime` (`mod.std.trusted`). The core has no rule for them. *Project* and *Split* are `project_ref`, `project_mut` and `split_mut`, whose bodies are checked (`mod.std.trusted.checked`). That no other function builds a reference is `trusted.reference-check` | That a reference is usable exactly while its lifetime's deed exists, and that each run of *New*, or of a lending scope's `enter`, gives a lifetime distinct from every existing one; given that a hold lasts until its `release` and a scope's `exit` is passed a permission of the type its `enter` gave before it (`core.check.hold`, `core.check.enter.pinned`). For *Project* and *Split*, only that a place yielded for a loan of the whole stays valid, and apart from what the other part refers to, for as long as the whole does: until the lifetime ends, not only until that loan does. Shared reference creation and projection capture the model of the exact place, and a mutable lend's reference starts with the lent place's model (`life.shared-model`); a lend's `enter` gives that its reference's model is the lent value (`Scope::entered`). Read produces a place or copy with that model while the shared hold and capability are valid (`life.shared-model`). With threads (RFC 0134, accepted, not implemented), also that a loan has ended only after every thread that used it has | Litmus examples and random programs with lifetimes | Assumed |
| `trusted.statics` | `acquire` and `release` of a `static mut` (`static.mut`) | That the permission is given out at most once at a time. With threads (RFC 0134, accepted, not implemented), at most once in all threads together, and what one thread wrote is seen by the next that acquires it | Litmus examples | Assumed |
| `trusted.roots` (RFC 0003) | The grant at an entry (`fn.entry.roots`) | That the launcher or test harness creates one of each root an entry lists, and nothing else creates one | The examples of `fn.entry.roots` and `trust.import.roots.give` | Accepted, not implemented; assumed |
| `trusted.static-fact` | `StaticAt` for literals, placed constants and statics, and `debug` | That a value of a `Literal` type placed by the compiler lives for the whole run at its address, in the layout of its type and with the model the fact states, valid text included for `str`; that `debug` changes nothing a contract can see | – | Assumed |
| `trusted.claim-access` (RFC 0107) | `claim`, `holding`, `valid`, `borrow`, `borrow_mut`, `range_slice`, `range_slice_mut` and `offset` of `foundation::corp` (`corp.claim`, `ptr.borrow`, `mem.trusted`, `ptr.offset`) | That a claim to a state owns exactly the state's stake, whose invariant holds; that a borrow leads to the value the Corp's books put at the location; that when an exclusive one ends the claim's state is the one its caller stated for the value left there; that cells in a row, each of which the claim lets one borrow, are together a slice of at most `isize::MAX` bytes; and that an offset pointer stays in its block. The split, join and exchange of Holdings, and the two functions that move a value into and out of a cell, are outside this row | The examples of `corp.claim`, `ptr.borrow` and `ptr.offset` | Accepted, not implemented on main. The build proves the two borrows of one cell in the Lean machine model; that the compiled functions do what the model does is assumed, and so is the step from the cells of a row to a slice |
| `trusted.claim-steps` (RFC 0174) | `no_claim`, `end_claim`, `exchange_beside` and `holding_of` of `foundation::corp` (`corp.trait`, `corp.claim`) | That a claim to the empty stake changes no join of stakes, so making or giving up one keeps every Corp's books; that an exchange which keeps the books for the join of two claims leaves the lent one as it is; and that a lent claim to a state is a lent claim to the state's stake | The examples of `corp.trait` and `corp.claim` | The build proves the first three in the Lean machine model, for one thread. That a loan stays as it is while several threads use it is argued in the RFC and not proved |
| `trusted.foreign-objects` (RFC 0115, accepted, being built) | `std::ffi::Foreign`, the trusted functions of `std::ffi::CStr`, and a foreign struct declared `trusted` (`foreign.own`, `foreign.borrow.text`, `foreign.thread.object`) | That a `Foreign` is one pointer to an object which stays foreign code's, that the bytes of a `CStr` end at its first zero, and that an object of a type declared `trusted` may be used on any thread | The trust report lists each such declaration; tests from C on each backend |
| `trusted.instructions` (RFC 0121, accepted, not implemented) | The trusted declarations of `foundation::arch::<architecture>` (`asm.instr`) | Each instruction of `foundation::arch` does what its contract says on every CPU with the features it needs, changes nothing that its signature does not name and that another declared instruction reads, never faults under its `needs`, and its text assembles to that instruction | Contracts generated from vendors' formal models where these exist (Arm publishes one); each contract run against the CPU on random and edge inputs | Assumed |
| `trusted.addresses` (RFC 0121, accepted, not implemented) | What `asm.mem.address` states about every address | Every place, also one without bytes, has an address that is not 0, stays the same for as long as the variable or the loan lasts, and ends at least 4096 bytes before the end of the address space. One with bytes is aligned for its type and starts at address 4096 or later | Run-time checks in a test build; the target's memory map | Assumed |
| `trusted.cpu-features` (RFC 0121, accepted, not implemented) | The `has_f()` functions of `foundation::arch`, with the constant `true` they are where `cfg(target_feature)` holds (`asm.arch.has`) | `has_f()` answers for every CPU that the program may run on, and a target's features are there | Comparison with the operating system's own report | Assumed |
| `trusted.atomics` (RFC 0134, accepted, not implemented) | The functions of `foundation::atomic`, and plain accesses in a program with several threads (`mach.atomic`, `mach.thread`) | That the backend compiles each step to an instruction with its order, on every target; that LLVM, Cranelift and the C compilers keep C++20's meaning for the plain and atomic accesses they are given; and that no step sees a write that comes later, for which a backend puts a branch that the compiler can't remove, or move a store across, after each atomic read that is no acquire (RFC 0163, RFC 0168), and on x86-64, where the CPU keeps this order, an acquire fence for the compiler alone, which LLVM and the C compilers don't move a later store across (RFC 0174) | Tests that name the instruction of each order on each target; litmus tests of weak memory run many times on x86-64 and aarch64 | Assumed |
| `trusted.threads` (RFC 0134, accepted, not implemented) | `std::thread`, `ThreadLocal`, and an implementation of `Global` (`thread.start`, `thread.join`, `static.thread`, `static.shared.globals`) | That the operating system starts a thread once, that `join` returns after it ended, and that each thread gets a `Current` of its own; that a thread's storage is found by no other thread and its value is dropped once, when the thread ends; that a `Global`'s handle is all that reaches its storage and is the same each time, and that zero bytes are a good first state | Tests under many random schedules; the thread sanitizer | Assumed |
| `trusted.waiting` (RFC 0134 and RFC 0150, accepted, not implemented) | `std::task::wait_until_woken`, and the waits of std's locks, channels, timers and `join`, which don't list `&Deadlock` (`suspend.primitive`, `std.lock.order`, `std.sync.own`) | That the operating system's wait and wake do what they say; that a lock block waits only in an order of locks that has no circle; and that a process has fewer threads than half of what the count of an `Arc`, `Weak` or `Sender` can hold, so that a count tested after each step up never wraps | Tests under many random schedules; a model of the counts that runs every order of steps | The locks' own proofs are checked; these claims are assumed |
| `trusted.fibers` (RFC 0150, accepted, not implemented) | The switch between fibers, the layout of a fiber's memory, and `LocalMutex` (`fiber.memory`, `fiber.local`). RFC 0175, accepted, has no switch, but cuts functions that may wait and jumps into and out of a waiting fiber (`fiber.cut`, `fiber.frame`) | That a fiber goes on where it stopped, once for each time it is chosen and with its data as it was; with RFC 0175, that the pieces of a function do what the function does, that caller and callee agree on whether it is cut, that a callee hands on the address of its caller's frame, and that nothing writes in a frame but what `fiber.frame.lent` allows; that nobody else runs while the block of a `LocalMutex` holds the `Suspend` of its fiber | The model of the layout check, compared with the backend; std's tests in the simulator | Assumed |
| `trusted.drivers` (RFC 0151, accepted, not implemented) | std's own drivers (`rt.driver`, `rt.io`) | That the kernel is done with memory when it says so, and that each thing that was opened is closed once | The tests of `rt.io` with made-up systems; each driver compared with the others | Assumed |
| `trusted.todo` (RFC 0194, proposed, not implemented) | `std::ops::todo`, which `todo!()` calls (`ops.todo`) | That it never returns | A run that goes on past a `todo!()` | Review of the function; a driver test of the message and exit status |

## Assumptions

| ID | Assumption | Why it is needed | What would narrow it |
|---|---|---|---|
| `assumed.source-sites` (RFC 0011) | Each explicit proposition assumed in an admitted trusted body holds for every admitted instantiation and valuation satisfying the logical context and path facts at its site, including erased proofs | Its proof can be exported directly or used to establish an ordinary public contract | The site-level report, review of its stated reason and replacing it with a checked proof |
| `assumed.c-contracts` | Every imported C function does what its declared contract says, touches nothing else the program owns, and performs no operation of a root its `needs` block does not borrow (`trust.import.roots`, RFC 0003). RFC 0115 (accepted, being built) spells this out in `foreign.frame`, for borrows, objects, callbacks and threads. With RFC 0151 (accepted, not implemented) that includes `Host`, for one that goes to the operating system by itself (`trust.import.roots.direct`), and the results of the simulator rest on it | C code is not checked | Listing every such contract in a build's report; testing bindings against the library |
| `assumed.c-headers` | An import block agrees with its header | A wrong prototype or layout is undefined behaviour | The generated assertions of `trust.import.check` |
| `assumed.foreign-callers` (RFC 0003, and RFC 0115, accepted, being built) | Whoever calls an exported function, or a Proverb function through a pointer, from outside checked code holds what its `needs` block lists, and keeps the six promises of `foreign.caller`: about values, borrowed memory, objects, rights, threads and the process | Foreign code is not checked | The generated header and the trust report list the promises of each function; a proof in Lean that calls on several threads can't disturb each other |
| `assumed.target` | The selected target's integer/pointer widths, byte order, C types, alignment and calling convention are as the compiler believes | Numeric bounds, proofs, concrete-width lowering, layout and ABI must agree; cached artifacts retain these assumptions | Target-specific checks and assertions compiled against the target's headers |
| `assumed.logic` | Lean's type theory, with the axioms the logic uses, is consistent | Every proof rests on it | – |
| `assumed.classical` (RFC 0113, accepted, not implemented) | `classical(p) === true <==> p` for every proposition `p`, where `classical: Prop -> bool` is a constant with no body in the kernels' prelude | A proof or a definition may split on a proposition that has no decider (`logic.classical`) | Defining `classical` from `choose` (`logic.choice`), once that is built: the law then follows from the law of `choose` |

## Open questions about soundness

Recorded as [issues](../issues/README.md) of kind `soundness`.

## Type and numeric reconciliation obligations

[RFC 0005](rfcs/0005-type-and-numeric-decisions.md) adds no trusted rule or
proof shortcut. Tuple comparisons (library implementations for up to 12
components, [RFC 0064](rfcs/0064-tuple-comparison-arity.md)) and accessor
restoration are checked; address comparisons must retain the distinction between physical
addresses and erased cell identity, including zero-sized cells and reuse.
The existing backend obligation includes defined C address ordering and
finite-bit operations without undefined shifts or remainder. The target
assumption above applies before proofs and remains part of artifact/cache
identity. Logical signed division/remainder use explicit checked definitions
corresponding to Lean `Int.tdiv`/`Int.tmod`, not ambient notation or a new
axiom. Differential tests are evidence, not a preservation proof. These
obligations are not claimed discharged by the specification PR.

## Generic reconciliation obligations

RFC 0007 adds no trusted operation or axiom. Generic bodies, laws, logical
members and defaults are checked under declared evidence; indirect dispatch
must not let a law justify itself. Independent frontend/core coherence and
termination checks remain implementation obligations. Intrinsic metadata
validates the binding to an already authorized primitive and its contract;
it is not a global admission table for explicitly trusted assumptions.
Dictionary lowering and specialization are post-check transformations in
the existing trusted compiler/erasure preservation boundary; this record
does not claim them proved or production-rechecked. Both strategies must preserve
contracts, logical equalities, declaration identity and runtime layouts.
Proof erasure and agreement on differential tests do not prove preservation.
These obligations remain open in core-generics-reconciliation.md.
