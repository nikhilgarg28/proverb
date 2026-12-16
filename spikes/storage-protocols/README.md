# Storage protocols: Corps over a processor-only machine model

**Question.** Can Heap, arenas and other allocators be ordinary library code
(Corps) side by side, over a machine model that only describes what the
processor does, with transmute as powerful as Rust's `unsafe` conversions
but proved safe, and with no runtime cost beyond what the program asks for?

**Answer so far (Part 1, design test).** Yes on paper. The design holds
together with a small trusted surface. Writing it out found 12 gaps,
listed below. Most are language features the build would need anyway, and
two are real design questions. Part 2 (Lean proofs of the adequacy theorem,
the no-forging facts and representative Heap/Arena triples) waits for
review of this part.

These are spike files. They are written in the notation RFC 0080
(permissions as structs) will make real, and they do not compile on main.
Nothing outside this directory changes. It builds on Codex's spikes
(PR #258, `spikes/corp`, `spikes/companies`) and the design thread of
2026-12-16.

## The layers

| Layer | File | Knows | Trusted? |
|---|---|---|---|
| Machine model | [machine.prvb](machine.prvb) | blocks of `AbsByte`s, scalar load/store, copy/fill/move/forget, faults. No allocation, no rights | Its semantics (Lean) and each op's lowering (one TRUST row each) |
| Environment | [env.prvb](env.prvb) | how memory enters: malloc, mmap, devices; Core does statics, frames, argv | One TRUST row per extern declaration ("this call has this effect") |
| Corp rules | [corp.prvb](corp.prvb) | `trait Corp`, `Share`, `triple`, `exchange`, block tags, the adequacy theorem | Proved once in Lean; six erased Share operations |
| Layout | [layout.prvb](layout.prvb) | size, align, offsets, `encode`/`decode` per type; `IntoBytes`/`FromBytes`/`FromZeros`/`Unaligned` | Compiler-generated definitions; one claim "codegen matches them" |
| Heap | [heap.prvb](heap.prvb) | `Init`/`Uninit`/`Block`, ranges; thin over malloc | No: checked |
| Other Corps | [arena.prvb](arena.prvb), [arena_on_heap.prvb](arena_on_heap.prvb), [pages.prvb](pages.prvb), [stack_arena.prvb](stack_arena.prvb) | their own policies | No: checked |
| Transmute | [transmute.prvb](transmute.prvb), [idioms.prvb](idioms.prvb) | `cast`, `transmute`, `retype`, slice views, unaligned reads; a catalog of 12 Rust idioms | One value-level intrinsic's lowering |
| Threads, atomics | [atomics.prvb](atomics.prvb) | stage 1 (SC): atomic ops, the no-race law, a spin lock, Arc, `Here<t>` for thread affinity, `spawn`. No Send/Sync | Each atomic op's lowering (one TRUST row each) |
| OS bindings | [env_bindings.prvb](env_bindings.prvb) | the trusted layer under `std::sys`, by kind: fds, buffers, foreign memory, threads, errno, callbacks, variadics | One TRUST row per binding |
| Inline asm | [asm.prvb](asm.prvb) | L0 trusted contract stated as machine Ops; L1 per-ISA effect verifier; L2 proved (research) | L0: one row per block. L1: none for safety |
| Together | [together.prvb](together.prvb) | Heap, two arenas and Pages in one program | n/a |
| Costs | [costs.md](costs.md) | what every operation compiles to after erasure | n/a |

Read in that order. `corp.prvb` is the heart of it.

## Decisions this follows (Nikhil, 2026-12-16)

- Vocabulary: Corp, Stake, Share, Charter. A Corp holds Assets (blocks)
  and issues Shares.
- Expressivity over proof ease: each Corp supplies its own interpretation of
  its memory and proves `triple` for its operations (Codex's model), rather
  than everyone sharing one fixed points-to.
- Corp is a regular trait. The obligation is a precondition on the machine
  operations. There is no special kind of function.
- Blocks are tagged with the Corp they were born into, and many Corps may
  coexist.
- The machine model is the processor only. Allocation is environment:
  trusted extern declarations with effects, plus Core for frames and statics.
- Loads and stores are typed by scalar (one generic `load<S: Scalar>`).
  Byte sequences move only by copy/move/fill.
- Layout follows Rust: unspecified by default, exact under `repr`.
- Transmute mirrors Rust's unsafe conversions, each with a proof.
- Names: `Init<T, p, f>` / `Uninit<T, p>` used tentatively (the naming card is open).

## Findings

**Design questions (need a decision)**

- **Q1. Copying between two Corps' blocks (decided: two-Corp triple).** `triple::<C>` requires a
  step to touch only C's blocks, so `memcpy` from a Heap buffer into an
  arena cell has no proof. Options: (a) a two-Corp triple (`triple2::<C, D>`,
  each side's balance preserved); (b) only scalar load-then-store across
  Corps, plus `copy` within one Corp; (c) copy through a Frame temporary.
  Nikhil agreed to (a): `triple2` (corp.prvb) and `copy_across`
  (machine.prvb), proved from each Corp's own readable/writable-bytes
  lemmas so no Corp opens another's interpretation.
- **Q2. Handing a block to another Corp (C1.2).** Needed for stack
  allocators ([stack_arena.prvb](stack_arena.prvb)) and for a Heap built on
  Pages. Proposal: only a scoped hand-over, written as a std `Scope` impl
  so `using` does it (enter retags, exit retags back; `ops.using.key`
  guarantees every Share tagged with the key has come home). Not a
  free-standing `Retag`. A free-standing one needs the giver to prove nobody else holds
  Shares in the block and the receiver to accept a balance change it did
  not prove, which is harder to state.

- **Q3. Inline asm as items or blocks.** [asm.prvb](asm.prvb) uses `asm fn`
  items (always inlined), so an asm contract sits where an extern
  contract does. Alternative: Rust-style `asm!` blocks inside a body with
  the contract on the block. Recommendation: items.
- **Q4. Spelling thread affinity.** Thread-affine types carry the thread,
  `Rc<t, T>`, like a lifetime ([atomics.prvb](atomics.prvb) §5).
  Elide it (every fn implicitly generic over the thread it runs on, so
  `Rc<T>` means "this thread") or keep it explicit. Recommendation: elide,
  as lifetimes are.

**Language gaps (the build needs these anyway)**

| # | Gap | Where | Note |
|---|---|---|---|
| F1 | Logical `Map<K, V>` | Mem, View, Stakes | std has `Seq`, `Set` |
| F2 | Trait with a closed impl set | `Scalar` | or a Core-only lang trait |
| F3 | A Corp type as a term (`tag_of::<C>()`) | corp.prvb | alternative: `logic fn tag()` in the trait plus a Core uniqueness check |
| F4 | Whole-value `load_value`/`store_value<C, T>` for aggregates | heap.prvb | defined as the scalar sequence plus `forget` on padding. No new semantics, but compiler-generated |
| F5 | Logic closures as struct fields (`Post`) | corp.prvb | could pass two closures instead |
| F6 | `Ptr::addr` needs the block's base, which lives in `Mem` | machine.prvb | either Ptr's logical part carries the base, or logic can name the current memory |
| F7 | Effects that may fail (malloc → null) | env.prvb | an Op form with two outcomes |
| F8 | A field as a logical argument (`offset_of<T, F>`) | layout.prvb | |
| F9 | Structural marker derive (checked, not trusted) | layout.prvb | the same mechanism as `Phantom` (RFC 0080 D18) |
| F10 | Generic "decode the data, then attach the proof fields" | transmute.prvb | per-type constructors work meanwhile |
| F11 | Closures generic over a logical key (`for<t2: ThreadId> FnOnce(Here<t2>)`) | atomics.prvb `spawn` | same need as scoped `using` keys |
| F12 | `exec` as a relation (many outcomes: `read(2)`, Unknown bytes) | machine.prvb | `triple` quantifies over every outcome |
| F13 | `asm fn` items, operand/clobber syntax, the per-ISA effect verifier | asm.prvb | verifier starts with a small instruction table |

**What worked as hoped**

- Several Corps in one program needed no rule between them beyond tags
  ([together.prvb](together.prvb)).
- A Share's Stake is a map, so one Share covers any number of allocations.
  The "ghost collections" item (B7) dissolved.
- A Corp's authority (an arena's unissued tail) is just a Share in its own
  struct. Ghost-only Corps (lifetimes, lock ranks) need no extra mechanism.
- All 12 transmute idioms in the catalog have a checked form at the same
  run-time cost as Rust's. Pointer and right forging are impossible by
  definition of `decode`, not by extra rules.
- The trusted surface is small and enumerable: 8 machine ops (plus 5 atomic ones), 6 erased
  Share ops, `fresh_key`, the transmute intrinsic, the layout-codegen
  claim, and one row per extern declaration.

- No Send/Sync ([atomics.prvb](atomics.prvb)). Data races are ruled out
  by one Charter law (`separate`), so any Share may move to another
  thread. `!Sync` cases fail their own Triple. Thread affinity is one
  token, `Here<t>`, which holds the whole Share of the thread's `Local<t>`
  memory. A moved `Rc` is allowed but unusable until it comes back.
- Stage-1 `triple` needed no "stable under other threads" condition: it
  already quantifies over every outside holding.
- The OS layer reuses the same vocabulary. Only `WritesData`, `ReadsData`,
  `Reset`, `ThreadStart`, `ThreadJoin` were added, and fds became ghost
  tokens (`Open<fd>`), which also catch fd-reuse bugs.

**Not covered** (by design or for later): lifetime extension by transmute,
function ↔ data pointers, integer → pointer without a Share, weak-memory
orders (stage 2, per Codex's IMM spikes), `fork`, and partial `munmap`.

## Part 2 (Lean), once this shape is approved

1. The processor-only byte machine and block tags, reusing Codex's
   `Triple`/`Checks` from `spikes/corp`.
2. Adequacy with several Corps: no faults, each Corp stays balanced, and a
   step by C touches only C's blocks.
3. No forging: `decode` never yields a pointer from Data bytes, and never
   yields a Phantom value.
4. Heap's `read_ok`, `write_ok`, `alloc_ok`, `free_ok`, and Arena's `carve`,
   as representative Corp proofs.
5. Stage-1 threads: SC interleaving with two-step non-atomic accesses,
   the no-race theorem from `separate`, and the spin lock and Arc Triples.
