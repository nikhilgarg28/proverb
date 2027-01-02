# Changelog

What changed in the specification and why. The specification itself states
only the current rules; the history lives here.

## 2027-01-02

### Readable Rust output (RFC 0248, accepted)

Proverb previously emitted source only for C. A checked package can now
request a Cargo workspace with `proverb build --emit rust`. External
declarations name their language. Write `extern "C"` for the former
bare `extern`. A Rust entry can use Rust types and must protect proved
facts against safe callers. A test unwind can expose a partial update.
Memory safety still holds. See [chapter 248](spec/248-proposed-rust-output.md)
for the rules. The compiler work and spelling migration follow separately.

### One `Needs` with a lifetime (RFC 0245, accepted)

Traits such as `Iterator`, `Allocator` and `Drop` previously separated
`Needs` and `NeedsMut`. They now express both modes in a single type,
for example `type Needs<'a> = (&'a Heap, &'a mut Suspend);`. Calls
reborrow tuples of references and permission groups. The same permission
can still serve successive exclusive sides of a `Merged`. The
[chapter 245](spec/245-proposed-one-needs.md) migration follows RFC 0227.

## 2027-01-01

### Typed macros (RFC 0016, draft)

- Chapter 21 proposes checked templates, named function generators and
  opt-in derives. It records the rules for named scalar arguments,
  options records and data attributes. A declaring use may rely on an
  earlier derived implementation if its dependencies are acyclic.
- RFC 0244 governs blanket implementations independently of derives.

### Blanket implementations by header (RFC 0244, accepted)

An implementation may now use a bare type parameter as its receiver.
Previously only a derived trait could supply one implementation for
every type. Compare complete headers for overlap, ignoring bounds.
Plain trait bounds may only be on the implemented parameter. A
same-receiver step that needs the new allowance cannot be in a cycle.
Core checks the chosen implementation and its premises even at an
abstract receiver. `Lend` and `LendMut` now use blanket implementations.

### Logic methods on the runtime type come first (RFC 0246, accepted)

A plain or final dot receiver can now supply a snapshot when the selected
method requires one. Previously it always supplied the model and could
skip a trait method for the model's method. Ordinary arguments still
require explicit snapshots. Logic methods now spell out the receiver
unless `Self` is known to be logical. Inside a method taking
`self: ModelOf<Self>`, dot syntax searches the model alone. Qualify a
sibling call as `Self::other(self)`.

### Functions in constants, with `const fn` (RFC 0243, accepted)

- Constants and statics may call functions marked `const fn`, as in
  `static NEXT: Atomic<u64> = Atomic::new(0);`, and `[const { e }; N]` makes
  each element by itself (`const.fn`, `static.made`, `types.array.repeat.const`).
- The core accepts such a run only if the function stands on its own
  (`core.check.run`). That it returned what the compiler says is trusted
  (`trusted.evaluator`). Other constants stay literals that the core checks.
- It isn't built yet.

### Naming all variants consumes a payload-free linear enum (RFC 0239, accepted)

- A by-value match that names every variant in unguarded patterns consumes
  a payload-free `!Discard` enum before the selected arm body runs
  (`values.match.move`). Match on `&x` to keep x available.
- An irrefutable `let` naming the only variant consumes it too.

### Rust's `std` without a crate (RFC 0249, accepted, not built)

`std = true` in `[dependencies.rust]` lets a package use Rust's own library as `rust::std`, which was `rust::rust_std`, without listing
a Rust crate. A package that lists a crate has it as before.

### More Rust functions cross (RFC 0232, accepted)

- 128-bit integers, arrays of a fixed length and the type `!` cross from and to Rust (`rust.types.wide`, `rust.types.arrays`, `rust.never`).
- A struct with an array or a 128-bit integer is a handle, as before.

### Partial moves at branches and exits (RFC 0237, accepted)

- At a branch, loop exit or `try` exit, a path that still owns a field
  consumed on another path drops it before the merge. Remaining siblings
  stay available. Linear fields still require explicit use (`values.open.join`).
- Core checks the common shape at each exit. Entry and back edges retain
  the loop head rule (`core.check.join`, `core.check.loop`).

### Owned enum patterns (RFCs 0236 and 0238, accepted)

- After a successful pattern, named locals end newest first. Ignored enum
  fields then drop in declaration order, including nested fields (`values.drop`).
- A failed pattern can rule out variants when checking whether an enum
  still needs explicit use. A failed guard alone cannot rule out its variant.
  An explicitly linear enum still requires use (`ops.pat.linear`).

## 2026-12-31

### A value changes type with a proof (RFC 0187, accepted)

- `reinterpret(x, y)` turns `x` into the target value `y` when a proof says that the bytes of `x` represent `y` and that every permission and duty
  inside stays the same (`reprchange.image`, `reprchange.authority`). `view_as` and `view_mut_with` do it behind a borrow (`reprchange.shared`,
  `reprchange.write`).
- `coerce` and `transmute` keep their names and contracts. The library builds their proofs, and the core only checks them (`reprchange.derived`).

### Implementations' heads are compared as types are

- `impl Named for Tag<Snap<usize>>` and `impl Named for Tag<Snap<u64>>` are for one type where an address has 64 bits, since both snapshots are 64-bit
  numbers. The compiler compared the heads as they are written and accepted both, and with them a program that proved `1 === 2`. They overlap now (P0235),
  and so do `Snap<T>` and `Nat` (`gen.impl.coherence`).

### A type whose model isn't known no longer passes for `Nat`

- The core took `Nat` for a model type it didn't have: of an associated type of an associated type, of a tuple that holds a
  function, of a type nested more than 64 deep, and in the bounds of an opened trait value's types, which it read without the
  function's type parameters in scope. A core program written by hand could so use a law about one type for all numbers and
  prove `0 === 1`. No such program is known in Proverb source.
- `core.any.open` says where those bounds are read, and that a body's opened types have different names. `core.check.trait`
  says that nothing stands in for a model type that the core doesn't have.

### No associated type in an implementation's head, wherever it stands

- The type checker already refused `impl Named for Any<|S: Flag| -> (Ptr<S>, <u8 as Tr>::Out)>`. The core missed an associated type inside a trait value type
  or inside a type of the logic such as `Snap<..>`. With a second implementation for the type written out, one type had two implementations, and a core
  program written by hand proved `1 === 2`. An associated type of the type that the trait value hides, `S::Out`, may still stand there.

### Equal integers have equal snapshots (RFC 0225, accepted)

- `_` proves `snap!(a) === snap!(b)` where two integers, or two `char`s, are known to be equal as numbers (`types.logical.snapshot.int`,
  `logic.hole.fact`). For a type that declares its own model it still doesn't.

### Rust crates in a Proverb program (RFC 0228, accepted)

- A package lists Rust crates in a table `rust` of its dependencies, and names their items with `use rust::regex::Regex;` (`rust.package`,
  `rust.names`). Cargo chooses the versions once for the program, and `Proverb.lock` keeps them (`rust.resolve`).
- The compiler makes the bridge, and rustc checks the lifetimes that Proverb is told (`rust.references.checked`). Each release of Proverb uses one
  version of Rust (`rust.toolchain`).
- Each call into Rust needs `&Rust`, all roots but `Suspend`, unless the Rust function states what it needs (`rust.rights`, `rust.rights.stated`).
- A call into Rust may stop its thread without `&mut Suspend`, as an exception to `suspend.foreign` (`rust.waits`). Async functions need it (`rust.async`).
- Building a program may run build scripts and macros of its Rust crates.
- A Rust function is left out if its types imply something about lifetimes that no argument shows (`rust.references.checked`), or if Rust could keep a
  borrow of a value that is copied at the call (`rust.references.copied`). A value that isn't `Send` in Rust stays on its thread (`rust.threads.stay`).

### Laws may name a value's model and a const parameter (RFC 0220, accepted)

- The core's interface of a trait may take the model function of each type that its laws name, and the trait's const parameters
  (`core.check.trait`). So `Structural` can be declared, and a trait with `const N` can have laws, which hold for every `N`.
- An implementation whose model needs its own type's law is refused.

### Enums use the bounds in proof fields (RFC 0219, accepted)

- `Option<Nanos>` takes 4 bytes for `struct Nanos { nanos: u32, ok: @(nanos < 1_000_000_000) }`. The compiler reads which values the proof field
  rules out, from comparisons of an integer field with a constant (`layout.spare.read`). It doesn't search for proofs.
- The attribute `#[spare(..)]` of RFC 0212 goes, with `layout.spare.declare` and `layout.spare.param`.
- The kernel checks a proof for each comparison and works out the spare values itself (`core.check.spare`).
- A constant in such a bound may not depend on the size of an enum around the struct (`const.eval.order`, `core.check.const.order`).
- The layout of an enum such as `Option<NonZero<T>>` is not known while `T` isn't (`mach.value`).

### An array of one variant, for types that are not `Copy` (RFC 0222, accepted)

- `[None; N]` and `[Slot::Uninit; N]` are accepted for every element type and every length (`types.array.repeat`), also in a
  static. The core has a form of array value for a repeated variant without fields (`core.check.array.variant`).
- Proof search knows that each element of `[v; N]` is `v`, at an index and a length that are not known
  (`logic.index.list.repeated`).

## 2026-12-30

### A name in logic is its model (RFC 0218, accepted)

- In logical code a name is the model of its value in every position, and only `snap!` asks for the snapshot (`logic.capture.written`). The type that a
  parameter or a receiver expects no longer switches it (`logic.fn.signature`).
- A method call finds the model's logic methods too, so `v.len()` works on a `Vec` (`logic.method.lookup`).
- Where a type's snapshot method and its model's method share a name, `x.m()` now calls the model's.

### Partial values (RFC 0216, accepted)

- A `Slot<T>` is empty or holds a `T`, at the size of `T` (`partial.slot`). Making empty ones writes no byte.
- `#[derive(Partible)]` declares the partial form of a struct (`partial.derive`), and `finish` turns a full one into the
  struct without running code (`partial.finish`). Arrays, loans and boxes work the same way.
- A vector lends its unused capacity as slots (`partial.spare`).
- The trust model has a row for it, `trusted.slot-image`. The core has no new conversion rule.
### The kernel reads an element of a known list directly (RFC 0214, accepted)

- For an array or a slice that is written out, the kernel finds the element at a known index without walking the list
  (`logic.index.list.known`). It accepted the same proofs before, but took half a minute for one on each element of 1,024.
- The trust model has a row for it, `trusted.kernel.list`.

### A constant of a type parameter as a length (RFC 0213, accepted)

- A const argument in the core may be a constant that names a generic parameter, such as `C::BLOCK` in `[u8; C::BLOCK]`
  (`core.syntax.const.arg`). It becomes a value when its arguments are known (`core.check.const.value`).
- The core follows what a program names, and refuses a constant or a size that needs itself (`core.check.const.order`).
- That order now also follows the types that a trait value hides (`const.eval.order`).

### Spare values, small tags and the order of fields (RFC 0212, accepted)

- An enum without a `repr` stores no tag where its largest variant has values to spare (`layout.enum.spare`), so `Option<bool>` takes
  1 byte and `Option<NonZero<u32>>` takes 4. RFC 0112 allowed that for a single pointer only, and RFC 0111 said that an `Option` keeps its tag.
- A tag has 1 byte, and more only for more than 256 variants or where it costs nothing (`layout.enum`). It had 4.
- A struct can declare spare values with `#[spare(..)]`, and the compiler proves them (`layout.spare.declare`).
- Fields without a fixed layout stand in the order that takes least space, as in Rust (`layout.order`).

### Const parameters of any plain type in the core (RFC 0211, accepted)

- A const argument in the core is a finished value of the parameter's type, such as `true`, `'x'` or a text, or a const parameter
  (`core.syntax.const.arg`). Two are the same when they are equal part by part (`core.check.const.arg`).
- The type of a const parameter may not lead back to the declaration that has the parameter (`types.param.const`).

### Constants need no declaration in the core (RFC 0210, accepted)

- A constant with parameters is a logic fn and a function in the core, and so is a constant of a trait
  (`core.syntax.const.item`, `core.check.const.item`). RFC 0138 had a declaration for them.
- In generic code, an initializer may no longer name a constant by a path with an associated type of a type
  parameter in it, such as `C::Unsigned::BITS` (`const.impl.projected`). A constant could be defined by itself that way.
- An implementation may not need itself to meet a supertrait that has a run-time constant, as it may not for a supertrait with
  a law (`core.check.trait.acyclic`). A small Lean model proves that every constant then has a value.

### `Static<T>` in the core, and the order of `x += e` (RFC 0161, accepted)

- Every assignment runs its right side first, `x += e` too (`ops.assign.order`).
- The core forms a handle with `&static p` and reads it with `static_get` (`core.check.static-addr`), and a static
  may hold the address of another. No static may lead back to itself.

### Drop outer locals on try exits (RFC 0206, accepted)

- A reaching `try` exit drops a retained outer local when another exit
  consumed it and the ordinary join permits the drop (`ops.try.join`).

### Ignored fields in by-value let stay in the place (RFC 0207, accepted)

- In a by-value `let` from an owned place, `_` and `..` leave the covered
  fields in that place (`ops.pat.let-place`).

### Equal terms are the same to a hole (RFC 0201, accepted)

- Where the facts make two terms equal, `_` treats them as the same term everywhere: from `i === j` and `v[i] < 7`
  it proves `v[j] < 7` (`logic.hole.equal`). Definitions stay closed, and `forall` facts are left alone.

## 2026-12-29

### The permissions of threads and fibers need no import (RFC 0192, accepted)

- `Spawn`, `Suspend`, `Deadlock` and `Schedule` are used without an import, like `Abort`, `Heap` and `Globals`
  (`mod.prelude`).

### One boundary for every other language (RFC 0115, accepted, being built)

- Foreign declarations are written `import c "header.h" { .. }`, and `use` is for Proverb modules only (`mod.import`).
- Borrows, slices, `Box`, foreign objects (`Foreign<T>`), `&CStr`, `Option`, `Result` and callbacks cross in both
  directions, besides plain values. Exported functions may borrow or take the roots they need
  ([chapter 115](spec/115-proposed-foreign-boundary.md)).
- What a foreign caller and a foreign function promise is written out (`foreign.caller`, `foreign.frame`), and the trust
  report lists it. A foreign object stays on its thread unless its declaration claims otherwise.
- Ordinary code may call an `extern fn` pointer (`trust.abi.call`).

## 2026-12-27

### Four more steps for claims (RFC 0174, accepted)

- A claim to nothing can be made and given up, an exchange may use a claim that is only lent, and a lent claim to a state
  lends its stake (`corp.trait`, `corp.claim`, `env.birth`). Authors of types such as `Arc` need these.
- On x86-64, a fence for the compiler alone keeps a `Relaxed` read before later stores (`trusted.atomics`).

### Fixed layouts, `transmute` and `coerce` (RFC 0111, accepted, only `align` built)

- `#[repr(..)]` fixes where a type's bytes are (`layout.repr`). `IntoBytes`, `TryFromBytes` and `FromBytes` are derived,
  and say which bytes are a type's values (`bytes.class`).
- `transmute` and `view` read bytes as another type, by value or behind a borrow, and need a proof that they are one of
  its values. A hole usually finds it, with two new steps (`transmute.proof`).
- `coerce` gives a value another type and leaves it what it is: newtypes, regrouped arrays, and types found equal at run
  time (`coerce.match`).
- A type parameter named in a contract may be fixed by the expected type, and never by what the caller has in scope
  (`fn.contract.determined`) ([chapter 111](spec/111-proposed-fixed-layouts.md)).

## 2026-12-26

### `measure`, for recursion on lists and trees (RFC 0154, accepted, not on main yet)

- The number that the compiler gives each value of a struct or enum, so that a recursive logic fn can say
  why it ends, is `T::measure(x)` and `T::measure_by(x, ..)`, not `size` and `size_by`
  (`types.logical.size`, `types.snapshot.size`).
- A type's own member of that name wins. It was the error P0219.
- `measure_by` asks for a function only for a type parameter whose values the type holds, and an array
  counts as the list of its elements.

### Types that contain each other (RFC 0127, accepted, not on main yet)

- Structs, enums and unions may contain each other, and facts about their values work as for a type that
  contains itself (`types.group.snapshot`). Logical types may too (`types.group.logical`), which was the error P0239.
- Logic fns may call each other when each has `#[decreases(e)]` and each call has a smaller measure
  (`logic.fn.total.group`). It was the error P0326.
- `litmus/types-logical/recursive-mutual`, where `Even` and `Odd` hold each other, is accepted now.

### Which logic bodies proofs see (RFC 0063, accepted, being built)

- `open logic fn` lets callers rely on the function's body: proof search reads a call as the body, and `unfold!` opens
  it from anywhere (`logic.fn.open`, `logic.search.bodies`). In a trait, the trait decides it.
- `Index::in_bounds` is open, so `v[i]` is proved from what the container says its bound is, and a write to one index
  keeps the others in bounds (`ops.index.bound`).

### Asm code for RISC-V (RFC 0172, accepted)

- Asm code can be written for 64-bit RISC-V, `asm riscv64 [a0 = x] { .. }`, with the names of the calling convention.
  There are no flags, an address has no index, and loads and stores ask for alignment (`asm.arch`, `asm.reg`,
  `asm.mem.address`). An assembler that writes one line as two instructions is ruled out (`asm.exact`).

### How a waiting fiber keeps its memory (RFC 0175, accepted)

A function that may wait is cut into pieces, one after each call that may wait, and keeps what it still needs in the fiber's own block. A
waiting fiber then holds only that, and `std::fiber` can exist on every target. Nothing changes in the source language. Not built.

### Only a test proves a CPU feature (RFC 0171, accepted)

- `has_popcnt()` is the one way to learn that the CPU has `popcnt`. It is the constant `true` where the program is built
  only for CPUs that have it. Before, proofs knew the feature in such a build without a call (`asm.arch.has`).

### A memory cell records the exact type of its value (RFC 0166, accepted, not built)

- The record of a stored value also says which type it was stored with, logical arguments included (`mach.type`). This
  closes a soundness hole: a claim to a cell of one type could become one to a cell of another.
- A type with a value among its arguments that holds typed records, such as `Holding<HeapStake, Heap, x>`, can't be given
  to a type parameter of a function (`mach.type.arg`, P0336).
- The core compares a model that is an argument by the type it is the model of (`core.type.logical`).

### `Copy` for generic types (RFC 0162, accepted)

- A generic type that derives `Copy` is `Copy` where its fields are (`types.class.copy.param`), so an `Option<u32>`
  can be used twice ([chapter 162](spec/162-proposed-copy-for-generic-types.md)).

### Generic code works at `Heap` (RFC 0159, accepted)

- A definition is checked once and works for types that hold typed memory's records, such as `Heap`'s stakes
  (`logic.level`). Type parameters of types, and those bounded by `Logical`, take them (`logic.level.param`).
- Any other type parameter takes ordinary types, and P0336 says so ([chapter 5](spec/05-logic.md) and [chapter 13](spec/13-core.md)).

### Forms of operands in asm code (RFC 0169, accepted, not built)

- The contract of an instruction can refuse an operand that the CPU can't encode, such as a constant for `mul`. The core
  gets a form for `operand!(s)`, and contracts open such a condition with `unfold!` ([chapter 169](spec/169-proposed-asm-operand-forms.md)).

### Pointers in memory in asm code (RFC 0158, accepted, not built)

- The core gets a form for loading a pointer from memory, where the register gets its `addr()`, and for
  `rax.ptr(p)`, which takes a pointer out of a register ([chapter 158](spec/158-proposed-asm-pointers.md)).

### Threads and shared memory (RFC 0134, accepted, not built)

- `spawn` starts a thread with what its closure lists, and every thread is joined (`thread.start`, `thread.join`).
- `&x` means for all threads that `x` doesn't change (`types.borrow.still`). `Send` is on by default, and `Current<t>`
  is the right to what belongs to one thread.
- Atomics have all orders, and one that is too weak for its proof is an error (`mach.atomic.step`).
- `using m.lock() as mut x { .. }` can't deadlock with another lock block (`std.lock.block`, `std.lock.order`).
- Statics may be shared, and there are `ThreadLocal<T>` and `Lazy<T>`. A type can't own itself through a handle that is
  shared and open to change (`types.owner.circle`).
- A closure may name type parameters, as in `[n]<t> |x| ..` ([chapter 134](spec/134-proposed-threads.md)).

### Waiting, fibers and cancelling (RFC 0150, accepted, not built)

- A function that may wait lists `&mut Suspend`, the same one for threads and fibers (`perm.suspend`).
- Fibers, groups, pools, cancelling and a fair `select` are a library ([chapter 150](spec/150-proposed-waiting-and-fibers.md)).
- What enters or leaves a `using` block may need permissions (`ops.using.needs`).

### Runtimes, I/O and simulation (RFC 0151, accepted, not built)

- A runtime is a `Policy` and a `Driver`, and std has the rest (`rt.parts`).
- std gets files, sockets, time, processes and channels, with one `Read` and one `Write`. Printing lists `&mut Suspend`,
  and `debug!` never waits (`std.io.print`, `text.debug.late`).
- `sim::check` runs a test with made-up time, network and disk, and replays it from its seed
  ([chapter 151](spec/151-proposed-runtimes-and-io.md)).

### What is known after a loop (RFC 0155, accepted, built)

- After any construct, a fact is known if every path that arrives there has it (`logic.facts.exits`).
- So `!(a || b)` is known after `while a || b`, and in its `else` block, unless a `break` or the `else`
  loses it (`logic.facts.loop-exit`). Chapters 5 and 40 no longer disagree.

### `x & y` is at most each operand (RFC 0156, accepted, built)

- An unsigned `r = x & y` gives the one fact `r <= x && r <= y` (`ops.result-facts`), so `xs[h & 15]` is
  proved for an array of 16.

### `linear` counts only facts that can help (RFC 0165, accepted, not on main yet)

- A fact that holds for some value of an unknown, whatever the others say, no longer counts towards the
  limit of 64 facts (`logic.hole.linear.facts`). A function can mask one variable many times.

### Parts of registers and addresses as arguments (RFC 0153, accepted, not built)

- The core gets a form for `rcx.u32()` as an input of an instruction, and for the address that `lea` takes
  ([chapter 153](spec/153-proposed-asm-parts.md)). The text of an instruction names a part as `{d:32}`.

### Memory behind a borrow in asm code (RFC 0149, accepted, not built)

- `p.addr()` is the virtual address of a pointer, a `u64` (`mem.addr`). The pair of allocation and offset
  that had the name becomes `p.block_addr()`, of type `BlockAddr`.
- An instruction reads and writes memory behind a borrow, as in `rdi.at(8).mem(&n)`, with a proof that
  the address is that of the place ([chapter 149](spec/149-proposed-asm-borrowed-memory.md)).

### `drop` with a contract (RFC 0049, accepted, not built)

- `Drop` states what `drop` borrows and gives, as `Needs`, `NeedsMut` and `Gives`. So `Vec` and `Box` get a `drop` that
  takes their allocator, and a `drop` may wait (`values.drop.contract`, `mem.containers.drop`).
- `Iterator`, the closure traits and `Allocator` state what they borrow in the same two types (`gen.trait.perm.modes`).
- `Merged<A, B>` serves two parts that need the same permission with one of it (`perm.merged`).
- A `&mut` tuple of permissions is found part by part (`perm.tuple.parts`, which replaces `perm.tuple.mut`).

## 2026-12-25

### C allocators named by types (RFC 0143, accepted, not built)

- `AllocId::of<T>()` replaces `AllocId::named(k)`, so two packages can't name
  one allocator by accident.
- `Vec::push` and `Box::new` return a `Result`, over every allocator, and
  `or_abort()` ends the program instead. `try_push` and `try_new_in` go away.

### Following a type to its value (RFC 0148, accepted, not on main yet)

- `x.*` is the value that a `Box`, `Ref`, `RefMut`, `Vec` or `Static` leads to, and any type can
  implement `Deref` to do the same (`ops.deref`, `ops.deref.trait`). The prefix `*x` goes.
- `&x` lends `x` itself. A dot and an index follow one type by themselves, as in Zig
  (`ops.deref.explicit`, `ops.deref.dot`, `ops.deref.index`).

### Arenas over any allocator (RFC 0152, accepted, on main)

- `Arena<k, B>` takes its pages from any allocator `B`. Before, it needed a first page and took later ones
  from the global heap. It can start in a page of its caller's, has a fixed
  size over `NoPages`, and `reset` empties it for the next use (`mem.alloc.arena`).
- A receipt's `Issuer` says who takes memory back: a C allocator, or the ledger of one written in Proverb.
  It replaces an `AllocId` with a mark `direct` (`heap.bytes`, `mem.alloc.id`).
- The trusted rule for two borrowed shares is One-or-two: their stakes are equal or have a valid join.
  Validate-two, trusted before and in need of a proof that the stakes differ, follows from it (`perm.rules.validate-two.borrowed`).
- A logical member of an implementation may name an index that the implementation's type fixes
  (`core.check.trait`). Such a member was refused before.

### Constants (RFC 0138, accepted, partly on main)

- A `const` follows the same rules in a module, a function, an `impl` and a trait. A type and a contract may
  name one, and its value may use operators, `if`, `size_of`, fields and `len()`
  (`const.item`, `const.expr`, `const.trait`, `types.arg.const`).
- A text constant is `const NAME: Static<str> = "north";`, passed as `&NAME.*`.

### Named allocators (RFC 0139, accepted, not built)

- `Malloc`, the C library's allocator, replaces `System` and `Global`, and
  needs no import. No item names an allocator for the whole program.
- `Box`, `Vec` and `Arena` always name their allocator.
- A call or variable whose type nothing says is the error `P0334`.

### `by search` (RFC 0144, accepted, being built)

- `search` is in the prelude beside `check`, `compute` and `linear`, so
  `prove!(_) by search` replaces `prove!(_) by |g: Goal| g.search(names!())`
  (`logic.prove.strategy`).

### Equal structs have equal fields (RFC 0141, accepted, not on main yet)

- From `x === y` for two structs, `_` knows `x.f === y.f` for each field that the
  goal or a fact reads (`logic.hole.fact`). Before, that needed a written proof.

### Ignored values (RFC 0146, accepted, not built)

- A statement `e;` that gives anything but `()`, `!` or a proof is the error
  `P0289`. `let _ = e;` ignores a value on purpose.

### What `needs` and `gives` are

- Chapter 4 says that they are sugar for a longer parameter and result list, and
  that `Fungible` is the only extra requirement on an entry. No rule changes. The
  rules that differ are in `issues/contracts-differ-from-parameters.md`.
- RFC 0135 (accepted, being built) makes five of the rules that differ behave as they do
  for parameters and results: what a call gives leaves a block, an `if` and a `match`;
  `final!` is allowed in a result's type; a result list may hold places and values; a
  function with entries has a function pointer, whose type has the same `needs` and
  `gives`; and an entry has no condition. `main`
  keeps taking the root permissions only through `needs`.

### Tuples of places that carry proofs (RFC 0136, accepted, not built)

- A tuple of borrowed places may carry proofs about them, `(&xs, &i, h)`, as a
  tuple by value can ([chapter 136](spec/136-proposed-places-with-proofs.md)).

### Closures list everything they use (RFC 0123, accepted, not built)

- The list in front of a run-time closure names the permissions and facts that
  its body uses, as well as the values
  ([chapter 123](spec/123-proposed-closure-lists.md)). Before, a stored closure
  took its permissions from what the body needed.
- An entry may be a type: `[r, &Alive<k>, @(i < n)] |x| ..`. A permission listed
  as `&T` is held while the closure lives, like any borrow, and a fact is proved
  where the closure is written.

### `static mut` for every type (RFC 0128, accepted, being built)

- `COUNT.acquire()` returns an `Option<StaticCell<T>>`, one linear value that
  reads and writes the storage in place, and `COUNT.release(cell)` takes it back
  ([chapter 128](spec/128-proposed-static-mut.md)). Before, `acquire` put a
  permission in scope that no program could name.
- The name of a static is a `StaticMut<T>`, so a function can take any by `&`.
- A page is a `static mut` of type `MemBlock` that starts as `MemBlock::UNINIT`,
  and `into_raw` and `from_raw` exchange its cell for a `Fresh` and back.
- An initializer is a constant expression and calls no function (P0330).
- A union may declare `Literal` if every payload has it; RFC 0052 allowed none.
- A program with a static aligned to more than 4096, or one that hands out the
  bytes of an empty `MemBlock`, is not built.

### Asm code in the core (RFC 0140, accepted, not built)

- A `match` on a union by `&` or `&mut` tells what the union holds, as a `match` on an enum does
  ([chapter 140](spec/140-proposed-asm-core.md)). Before, the arm could use the payload and knew
  nothing about the union.
- The core writes an asm block as two statements, and its labels as a group of join points.

### Memory operands of asm code in the core (RFC 0142, accepted, not built)

- The core writes an instruction's operand in memory as a kind of argument of its own, for places in
  the function's own frame ([chapter 142](spec/142-proposed-asm-memory-operands.md)). Nothing changes
  in what a source program means.

### Labels in asm code (RFC 0130, accepted, not built)

- Asm code has its own rule for the token `'next` (`syntax.asm.label`). RFC 0121 took it
  from RFC 0097, which stays proposed.
- An entry of a label's `needs` may have a name, and may be an erased value that is not a
  proof, such as a permission. It moves on the way into the label (`asm.label.facts`).
- A label that nothing names is reported with a warning. Before, it was an error.

### A Corp says who owns each stored value (RFC 0118)

- `trait Corp` gets `owns` and three laws, and a store of a value that may not be
  lost asks that no other claim owns a part of the place (`corp.owns`). A program
  can then no longer lose such a value through a Corp it writes itself.
- A place that several claims own, like the inside of a lock, can't take such a
  value until a later RFC. std has no such type.

### Asm code (RFC 0121, accepted, not built)

- An `asm x86_64 { .. }` block runs exactly the instructions that it names, for
  x86-64 and aarch64 ([chapter 121](spec/121-proposed-asm-code.md)).
  Registers are places, each instruction is a function of `foundation::arch` with
  a trusted contract, and control flow is labels and jumps. The rest is proved.
- An `if` whose test is `cfg!(..)` leaves out the branch that is not selected, in
  all code (`cfg.helpers`). Before, both branches were checked.
- `cfg!` is an error in a signature or a contract (`cfg.placement`). Before, a
  contract could contain it.
- A contract may speak of the address of a parameter, `xs.ptr().addr()`
  (`asm.mem.address`).

### `let` takes a proof apart in any function (RFC 0131, accepted, being built)

- `let Within::Is @ (low, high) = h;` may stand in a function that produces a
  value, also one that runs, if the proposition has one arm without witnesses
  (`logic.prop.match.let`). Before, the code after it had to produce a proof.

### Small values travel in registers (RFC 0129, accepted, not built)

- Ordinary functions will pass and return values of up to four words in registers,
  and arrays of small numbers in vector registers.
  No rule changes: `trust.abi.foreign` leaves their convention to the
  implementation, and `extern fn` keeps the C convention.

### Any trait on the model of a struct or enum (RFC 0072, accepted, being built)

- `impl<T: Ordered> Before for ModelOf<Maybe<T>>` is allowed for every trait, with
  any type arguments, and such a model may also be a trait argument of the
  implementation (`core.check.impl.founded`, `gen.impl.coherence`,
  `mod.coherence.orphan`). Before, the compiler allowed it for five traits it
  knew by name.

## 2026-12-24

### A loop keeps what is known of the fields it does not write (RFC 0125, accepted, being built)

- A join point and a loop list the fields written, such as `p.x`, instead of
  the whole struct (`core.check.join`, `core.check.loop`, `elab.join`). What is
  known of `p.y` stays known after a loop that writes only `p.x`
  (`logic.version`). Before, the loop forgot it, and an `if` carried one fact
  for each field it had not written.

### `linear` considers up to 64 facts and 64 atoms (RFC 0122, accepted, being built)

- Before, the limit was 32 of each (`logic.hole.linear.facts`). A loop unrolled
  by hand, or a routine written instruction by instruction, passes it with about
  15 to 30 steps.

### A denied conclusion denies the premise (RFC 0119, accepted, being built)

- From `p ==> q` and `!q`, a hole knows `!p` (`logic.hole.fact`). It reads the
  negation of `||`, `&&`, `==>` and a comparison by form as well, so after
  `if outside(i, lo, hi) { return; }` it knows `i < hi`. Before, each such step had
  to be stated.

### Core checks implementation evidence instead of searching (RFC 0089, accepted, being built)

- Core used to select a trait implementation itself wherever a trait had to
  hold. Elaboration now writes the evidence, an implementation or a bound in
  scope, and Core checks it by substitution and equality
  (`core.check.evidence`, `elab.evidence`).
- Bounded types and associated types carry evidence, and an associated type
  normalizes only by it (`core.check.instance`, `core.ty.assoc`).
- The size of a logical type in an implementation's head counts every constant
  in its term (`core.check.impl.founded`).

### A claim to heap memory cannot be let go (RFC 0116, accepted, being built)

- `trait Corp` loses the law `books_drop`, that the books hold with a stake
  missing (`corp.trait`). With it, a program could exchange the claim to a full
  heap cell for a claim to nothing, and lose the value in the cell.
- The Heap's books account for all of its live memory, so no exchange gives up
  a value stored there.
- Retiring a block faults unless the records left in it are copyable
  (`mach.model`), and a declaration that takes a block back has to make sure of
  that (`env.birth`).
- A program can still lose a linear value through a Corp it writes itself:
  [issue](issues/a-corp-can-lose-a-linear-value.md).

### `rewrite` goes (RFC 0120, accepted, built)

- `rewrite t => u;` is no longer a statement. Equals are replaced where a proof asks for
  it, by a step of a strategy: `open`, `learn`, `substitute`, `simplify` or `search`
  (`logic.eq.replace`). A value takes another type by `t by h`.
- `logic.rewrite`, `logic.rewrite.by`, `logic.rewrite.compare` and
  `logic.rewrite.limits` are removed, and RFC 0086 is superseded.
- `rewrite` is a reserved word, and P0017 says what to write (`syntax.lex.rewrite`).
- `unfold!` stays, usable anywhere.

## 2026-12-23

### `decide!` works as in Lean (RFC 0113, accepted, not built)

- Before, `decide!` took comparisons of numbers and `bool`s and their
  connectives. It now takes every proposition with a decider: `===` at a type
  that derives `DecidableEq`, a logic fn marked `#[decidable]`, `match`,
  `matches!`, `if` and a `forall` over a bounded `Nat` (`logic.decide.forms`).
- A branch of `if decide!(P)` knows `P` or `!P` for each of them
  (`logic.decide.facts`).
- `classical!(P)` splits on a proposition that has no decider. It never
  computes, and rests on a new assumption, `assumed.classical`.

### Proofs are found by strategies (RFC 0101, accepted, being built)

- A proof strategy is a `logic fn` from `Goal` to `Option<Proof>`, and
  `prove!(P) by s` runs it (`logic.prove.strategy`). `std::proof` has the steps to
  compose, `names!(..)` gives them the definitions and lemmas they may use, and the
  kernel checks the proof that comes back.
- `compute` and `linear` are strategies and no longer named procedures, so a
  parameter or fn of that name hides them (`logic.prove.procedure` is removed).

### What `_` does by itself (RFC 0104, accepted, being built)

- `_` means `prove!(_) by check`. It takes only steps that need no input and that
  prove nothing twice (`logic.hole.principle`).
- It no longer proves a goal once in each case of a fact `p || q`, or of a fact that
  is an `if`. It uses such a fact where the other facts rule one side out
  (`logic.hole.ruled-out`). Otherwise write the two cases.
- It now proves `f(a) === f(b)` from `a === b`, `a === c` from `a === b` and
  `b === c`, and `p` from `decide!(p) === true`, and it reads an equation both ways
  (`logic.hole.goal`, `logic.hole.fact`).

### A range of the whole array has the array's contents (RFC 0106, accepted, being built)

- `a[..]`, `a[0..]` and `a[0..3]` on an array of 3 have the array's own
  element list in Core, so facts carry between them and `a`
  (`core.check.element`, `core.check.call.part`, `core.check.alias`). Before,
  Core described them by a different term, and `sort(&mut a[..])` followed by
  `binary_search(&a[..], &key)` was refused.
- A contract about `a[0..hi]` called with `hi` equal to the full length no
  longer matches the caller's `a[..]` by itself.

### References to parts (`life.project`, `life.project.exclusive`, `life.split`)

- `project_ref`, `project_mut` and `split_mut` turn a storable reference into
  one to a part, chosen by a value that implements `Part`, `PartMut` or
  `Split`. Slice elements, ranges and splits are ordinary checked code over
  them, and a program can write its own selectors.
- The three are the only functions that build a `Ref` or `RefMut` or change
  one in place. A trusted function may now have a body, checked like any
  other (`mod.std.trusted.checked`). The compiler no longer recognises
  projections by the shape of std's source.
- A shared part may be a static; an exclusive part always comes from the
  whole. Writing to a `static` is reported as P0228.

### Slice chapter for methods

- `spec/slice.md` states what holds for every slice method and where they
  differ from Rust. It no longer repeats about 100 signatures, which std's own
  source states and the compiler checks. `spec/array.md` drops the cursor
  functions that are gone.
- `spec/index.md` lists `splice_list`, the snapshots a released range leaves.

### A `using` block may use up its permission (RFC 0109, accepted, being built)

- The block may pass the permission `enter` gave it by value. It must hold
  one of the same type at every exit, whichever one it is
  (`ops.using.deed`, `core.check.enter.pinned`). Before, only `exit` could
  take it. A helper that takes the permission and gives it back is now
  accepted.

### Declared propositions, `Or` and `Exists` (RFC 0070, accepted, being built)

- A `prop` with arms, recursive ones included, is a declaration of the logic
  that proofs are built for and matched on (`core.decl.prop`). A lemma may
  recurse on a smaller proof (`logic.fn.total.prop`).
- `Arm @ (h1, .., hn)` proves or names each part of an arm's condition
  (`logic.prop.build.parts`, `logic.prop.match.parts`).
- `p || q` is the library proposition `Or(p, q)`, split by a match on
  `Or::Left @ a` and `Or::Right @ b` (`logic.prop.or`). `Or` and `Exists`
  join the names of `mod.prelude`.
- A proposition refers to itself only as a whole part of a condition,
  possibly under `forall` or on the right of `==>` (`logic.prop.decl.recursive`).

### References to parts (`life.project`, `life.project.exclusive`, `life.split`)

- `project_ref`, `project_mut` and `split_mut` turn a storable reference into
  one to a part, chosen by a value that implements `Part`, `PartMut` or
  `Split`. Slice elements, ranges and splits are ordinary checked code over
  them, and a program can write its own selectors.
- The three are the only functions that build a `Ref` or `RefMut` or change
  one in place. A trusted function may now have a body, checked like any
  other (`mod.std.trusted.checked`). The compiler no longer recognises
  projections by the shape of std's source.
- A shared part may be a static; an exclusive part always comes from the
  whole. Writing to a `static` is reported as P0228.

### Core does not end a value whose `drop` was skipped (RFC 0114, accepted)

- An open place whose type implements `Drop` does not end, by `end` or at a
  `return` (`core.check.end`, `core.check.return`, `core.check.drop-def`).
  `values.open.owned` already said so for source programs, and Core's rules
  left it out.
- A `return` accepts the same open locals as `end` (`core.check.return`).
  It asked for "moved-out or plain", which the model never did.

### The signatures of std's slices, arrays and references are in files of their own

- `std::slice`, `std::array` and `std::lifetime` are now module specs
  (RFC 0051). `api.prvb` has the types, signatures and contracts, and
  `body.prvb` the implementation. The names and contracts are the same.
- A trusted declaration of `std` can now stand in a spec without a body, as
  `mod.spec.items` says. All of `std::lifetime`'s are in its `api.prvb`. The
  compiler asked the implementation to write them.
- A logic member of an `impl` for `[T; N]` can be declared in a spec and
  written in the implementation. The compiler refused it with P0300.

### Slice operations are methods with Rust's names

- `std::slice` had 103 free functions. The ones Rust has are now methods on
  `[T]`, with Rust's argument order: `s.last()` takes no index,
  `s.binary_search(&k)` returns a `Result`, and callbacks go by value. Where
  Rust returns an `Option`, they take a proof and return the value itself.
  The other functions are gone. Indexing, `std::mem::replace` and a comparison
  with `s.len()` say the same.
- Element, split and bulk-write contracts promise snapshots, so a type whose
  model leaves out a field keeps that field too.
- A proof inside an accessor's entry that is known at once no longer rests on
  an entry known only when the access ends (`fn.accessor.yield`). The
  compiler rejected its own output for such a call.

### Named results are one dependent tuple (RFC 0077, accepted, being built)

- A function's named results are the parts of one dependent tuple in every
  function, logical parts included, and its body returns all of them
  (`fn.result.logical`, `fn.contract.return`). The exception for `std`'s
  keys is gone, so any type can implement `Scope` or `ScopeMut` with a key
  of its own.
- An implementation names its parameters, results and indices as it likes.
  None is taken for a name of the trait's member (`core.check.trait`), and a
  Core signature binds each name once (`core.syntax.functions`).

### Equal snapshots give equal models (RFC 0110, accepted, being built)

- From `snap!(a) === snap!(b)`, a hole knows `a === b` (`logic.hole.fact`).
  Before, it needed `rewrite snap!(a) => snap!(b);` or `congr`.

### Memory is reached through a claim (RFC 0107, accepted, being built)

- Before, a permission lent memory by implementing `Place` or `PlaceMut`
  (RFC 0082), stated with a join of stakes and a frame that the compiler
  computed from the type. Now it holds a `Claim`, a Corp's stake paired
  with a state, and `borrow` and `borrow_mut` lend through it
  (`corp.claim`, `ptr.borrow`, `ptr.offset`). `place.trait` and `ptr.via`
  are removed.
- A heap cell is read with `g.get(p)` and written with `g.get_mut(p)`, in
  place of `p.via(&g)` and `p.via_mut(&mut g)` (`heap.grant`).

### A field read straight off a value (RFC 0100, accepted, being built)

- `f()?.x` and `f().x` read a field of a value no local holds, as
  `let t = f()?; t.x` does (`values.place.fresh`). Before, no rule said what
  they mean and the compiler refused them.

### Chapters 3, 13 and 14 say when an assignment drops (RFC 0082)

- An assignment puts the new value in place and then drops the old one, for
  a local and a field as for an element. That was decided with RFC 0082
  (`mach.assign`) and is what the compiler does; `values.open.assign`,
  `core.check.assign`, `core.check.replace` and the elaboration table still
  said the old value is dropped first.
- The table now has the case of a place with a field moved out.

### Each type states what `?` proves of it (RFC 0098, accepted, being built)

- `std::ops::Try` declares `took(s, b)` and `made(b, r)` in place of `view`.
  `branch` gives `took(self, b)`; `from_output` and `from_residual` give
  `made` of what they build (`ops.try.trait`, `ops.try.laws`).
- After `let x = e?;` on an `Option`, `before === Some(x)` is known with no
  lemma, and `try_view` is not added (`ops.try.fact`, `ops.try.standard`).
- An error code or a type with two kinds of success can implement `Try`.
  Code generic over every `Try` type loses the law that wrapping a value and
  then applying `?` gives it back. A returned failure proves the function's
  guarantee from what the type states.

## 2026-12-22

### Scopes entered exclusively (RFC 0087, accepted, being built)

- `std::lifetime::ScopeMut` is a second scope trait whose `enter` and
  `exit` take `&mut self`. `LendingMut` implements it, not `Scope`, so one
  exclusive loan cannot be entered twice at once (`ops.using.exclusive`,
  `core.check.enter.exclusive`). A head of several places enters each by
  its own trait (`ops.using.head`). An entry uses the held place as an
  argument is used, so an earlier hold of it excludes the entry
  (`core.check.enter`).

## 2026-12-21

### Bounded indexing (`ops.index`)

`Index::index_value` now takes a proof of validity. Previously it required
a result even for invalid indices. `IndexMut` now specifies the selected
cell on entry and release and requires preservation of every other
valid element. One bound and one call suffice.

Runtime element brackets on arrays and slices now select the std
accessors, including for elements without `Discard`. The checked
projection keeps a loan on the selected cell. Returning two exclusive
element loans requires evidence that their indices differ.

### Accessor release proofs (RFC 0102)

An explicit proof closure at an accessor return can bind the future
snapshots left by the borrower. The slice library uses these proofs to
derive its read guarantees from the logical list operations. For raw
writes, pass the list proofs explicitly or use a checked accessor.

## 2026-12-20

### Explicit lending and iterator loop heads (RFC 0092)

- Write `using` around shared and exclusive loans. The proposed implicit
  receiver adjustment is withdrawn. Collection loops now require a
  written iterator or conversion. Existing iterator places can still be
  stepped in place (`ops.for.consume`, `ops.for.lend`, `ops.for.place`).

## 2026-12-19

### A rewrite takes its proof after `by` (RFC 0086, accepted, being built)

- `rewrite t => u by p;` replaces `rewrite t => u using p;`, so `by`
  always introduces a proof and `using` always enters a scope
  (`logic.rewrite`, `logic.rewrite.by`, `syntax.stmt`). The proof has the
  form of `e by p` (`ops.by`): a postfix proof, `_`, `compute` or
  `linear`. A `by` after the right side is the rewrite's, even when the
  right side ends in a `prove!`, a quantifier or a closure.
- `rewrite .. using p;` is a syntax error, P0017 (a spelling Proverb no longer has), whose fix-it writes `by`.
  There is no period in which both are accepted.

### Equivalence laws as checked members, and `ExactEquiv` (RFC 0084, accepted, not yet built)

- `PartialEquiv` gains `symm` and `trans`, and `Equiv` gains `refl`: logic
  members whose bodies the kernel checks, replacing the check of a
  relation's form and std's exemption from it (`gen.std.logical.laws`,
  `gen.std.logical.refl`).
- `std::logical::ExactEquiv: Equiv` states `a == b` gives `a === b`
  (`gen.std.exact-equiv`), with the helper `exact(h)`; std implements it for
  every exact std relation, never floats; derives write it
  (`gen.derive.exact-equiv`).
- Proof search reads these laws through six one-step rules
  (`logic.hole.laws`), and a catch-all arm knows the earlier arms missed
  (`logic.match.rest`).

### A sequential machine model, Corps, and the Heap (RFC 0082, accepted, being built)

- Memory is described by a machine model in a new `foundation` crate: layer 0
  is raw byte blocks, layer 1 is typed memory with ghost records, proved once
  in Proverb logic. A Corp owns blocks and proves each access against its own
  books; std's `Heap` is an ordinary Corp whose cell permission is
  `Grant<T, a, f>`, used only through `p.via(&g)` and `p.via_mut(&mut g)`.
- Every assignment installs the new value and then drops the old one
  (`mach.assign`).
- The permission struct `Deed` is named `Share`; the rules that name it are
  reworded, with their meaning unchanged.
- The range permission for `Vec` (Q4) stays open. Phase 1 builds in the
  order of the RFC's plan; until each step lands, the current chapters stay
  in force.

## 2026-12-18

### Binding the success proof of `?` (RFC 0002)

- A let names only the outermost operation's contract results.
  `let x # known = f()?;` binds the continuing proof from `Try::branch`.
  Bind `f()` separately to name its results too (`fn.contract.explicit`,
  `ops.try.fact`).

### Dependent tuples (RFC 0081, accepted, not yet built)

- A tuple type may name its components and let later components mention
  earlier ones, `(r: u32, @(a <= r))`, anywhere a type is written, under the
  rules for a struct's dependent fields (`types.tuple.dependent`). Types
  that differ only in names are the same; proof components leave the model;
  mentioning a `mut` local or `&mut` parameter is rejected (P0268).
- Grammar: a tuple type's components may be written `name: type`
  (`syntax.type.tuple.dependent`).

### Rules for the M1 owner decisions (RFC 0079, accepted)

- A logical `if` takes a `bool`; a proposition is decided with `decide!`
  (`logic.if`, `logic.decide`).
- A runtime type parameter appears in a logical signature as `ModelOf<T>`
  unless it is `Logical` (`logic.fn.model`).
- A statement control cannot reach is an error (`ops.reachable`).
- C type names are aliases in `std::ffi`; in an import block, `const` marks
  a pointer to a const value (`trust.import.types`).
- A borrowed pattern binding is read with ordinary place syntax.
- A rewrite's sides are evaluated like the goal before they are compared
  (`logic.rewrite.compare`).

## 2026-12-16

### Permissions as ordinary structs (RFC 0080, accepted, not yet built)

- Permissions stop being a language category: a permission is a `Phantom`
  struct with logical generic parameters for identity and logical fields
  for state, sealed by private fields, linear by `!Discard`. Core loses its
  permission context, steps, `take`/`put`, held entries, root types and the
  `abort` operand. The rules change as the build lands; until then the
  current chapters stay in force.
- `needs`/`gives` take any `Fungible` type, whose coexisting values are
  equal, whether or not it erases; entries become ordinary parameters and
  results and are erased by type.

## 2026-12-14

### Try blocks and a lawful Try trait (RFC 0002)

- `try { body }` is a local destination for `?`: its tail is wrapped with
  the carrier's `Try::from_output`, an early `?` builds it with
  `Try::from_residual`, and the carrier type comes from an annotation
  (`ops.try.block`, `ops.try.target`). Operand and destination must have
  the same residual type; nothing converts errors (`ops.try.residual`).
- `std::ops::Try` declares `Output`, `Residual`, a logical `view` from the
  carrier's model to the model of `Branch<Output, Residual>`, and
  `branch`/`from_output`/`from_residual`, each checked against `view`
  (`ops.try.trait`, `ops.try.laws`). Option breaks with `NoneResidual`,
  Result with `ResultResidual<E>` (`ops.try.standard`).
- A live linear value no longer forbids `?` outright: an exit must consume
  or transfer what the scopes it leaves still own (`ops.try.linear`,
  `ops.try.cleanup`, `ops.try.join`).

## 2026-12-13

### `using` blocks move into the chapters (RFC 0030)

- The rules of chapter 32 join the chapters: `ops.using.as` and
  `ops.using.head` chapter 6, `gen.scope.tuple` chapter 7 and
  `core.check.enter.tuple` chapter 13. `ops.using`, `ops.using.key`,
  `ops.using.deed`, `ops.using.order`, `perm.tuple`, `ops.for.lend`,
  `elab.hold` and `elab.table` take the revised text. Before, `using name = e;`
  lasted to the end of the enclosing block, `using name = e { body }` was a
  second form (`ops.using.block`), several scopes were a pair pattern
  (`ops.using.pattern`) and the key was named by that pattern. Chapter 32 is
  removed.
- In chapter 13, an associated type of a type parameter with logical
  parameters of its own (`Scope::Inside<k>`) is a family over its indices,
  each typed at its type's model, as the trait's interface takes it. Before,
  the text did not say how such a member is seen in logic.
- `Scope`'s associated permission type is `Held<k>`, renamed from `Deed<k>`
  now that RFC 0080's build renamed `Deed` to `Share` (owner, 2026-12-19).

### Arguments choose among the implementations of one trait (RFC 0073)

- When every same-named candidate of a call is a member of one trait at
  different trait arguments, the call is that trait's member, with the
  trait's arguments found from the call's: `u16::truncate(3u8)` is
  `<u16 as Truncate<u8>>::truncate(3u8)`. Before, the call was ambiguous
  (P0219). Members of different traits still clash; an unsuffixed literal
  argument stays `i32` (`mod.method.clash`, `gen.member.qualified`).

### Accepted after their build landed (RFCs 0059, 0065, 0067, 0071)

The owner accepted these four RFCs on 2026-12-13. Their builds were already
on main through the landing steps.

- RFC 0059: `Any` and `Closed` are declared in `std::any` and
  `std::marker` and are in the prelude (`mod.prelude`, `mod.std.builtin`).
- RFC 0065: logical twins of native types. `core.check.bound` and
  `core.check.reserved` move to chapter 13 after `core.syntax.decls`,
  `logic.hole.length` to chapter 5 after `logic.hole.fact`, and
  `logic.index.list` after `logic.hole.store`; chapter 65 is removed.
- RFC 0067: `replace(&mut p, o)` writes a place that holds a value.
  `core.check.replace` moves to chapter 13 after `core.check.len`; chapter
  67 is removed.
- RFC 0071: an entry's kind follows its type once known (`core.entry.held`).

### Decisions recorded during the subset build ([RFC 0074](design/rfcs/0074-subset-build-decisions.md))

- The owner accepted a record of the rule changes made during the subset
  build: `types.class.copy`, `types.slice`, `core.check.len`,
  `values.match.move`, `values.open.join`, `core.check.join`,
  `core.check.drop-def`, `core.check.accessor-def`, `core.check.select`,
  `core.check.trait`, `core.ctx`, `core.syntax.decls` and
  `core.syntax.terms`. Each row cites the decision behind it. New with
  the acceptance: Core `select` reads a union's variant by value.

### `unreachable` in logical code (RFC 0055)

- `logic.unreachable.logic` is no longer provisional: in logical code,
  `unreachable(p)` is the empty match on `p` at the expected type, and its
  argument may be a hole that the facts in scope fill with a proof of
  `False`. The owner accepted the RFC on 2026-12-13.

## 2026-12-12

### `Some`, the static trait value type (RFC 0066)

- `gen.some.*` (new, chapter 23): `Some<|S: B| -> Body>` hides a type
  where a function's parameter, result or `let` type says so. A result
  hides one type per function and generic arguments; a parameter is an
  anonymous type parameter; a `let` has its own opaque type. Hiding is
  implicit, there is no constructor, and a `Some` has no run-time
  representation. A compile-time-only function hides a type per call,
  and in it the opaque type of a `let` or call does not leave its block.
  The type checker enforces opacity; the core sees hidden types.
- `syntax.any.type` and `mod.prelude` (revised): `Some` is declared in
  `std::any`, is in the prelude, and takes the binder form.
- The owner accepted the RFC on PR #196.

### Numerals as values of bounded integer types ([RFC 0068](design/rfcs/0068-bounded-integer-numerals.md))

- An unsuffixed numeral, or its negation, is a value of a bounded integer
  type (the snapshot of a fixed-width integer, such as `Nat32` for `u32`)
  where one is expected and the value is in range; out of range is an
  error, as for a run-time literal. Other arithmetic stays a mathematical
  integer, and bounded integer types gain no operators
  (`types.logical.snapshot.int`).
- Proof search knows that a bounded value equals such a numeral exactly
  when its mathematical value does.

### Tuple comparisons in the library (RFC 0064)

- The standard library implements `PartialEq`, `Eq`, `PartialOrd` and `Ord`
  for `()` and for tuples of 1 to 12 components, with the model relations
  they require; nothing is generated at build time. Longer tuples have no
  comparisons. Amends RFC 0005 T1-T2 (`gen.std.tuple-impl`,
  `gen.std.equality`, `gen.std.ordering`).
## 2026-12-10

### How trait values are written ([RFC 0057](design/rfcs/0057-trait-value-syntax.md))

- The type is written with an arrow, `Any<|S: B| -> Body>`. Its argument
  has the form of a closure's type with a result; the closure type's
  production takes bounds between the bars, and name resolution reads
  the entries as hidden types under `Any` (`syntax.any.type`).
- A pattern introduces names for hidden types with `::<..>`, after `Any`
  and after an alias: `Any::<S>(b)`, `Node<a>::<S>(b)`
  (`syntax.any.pattern`). In an expression `::<` stays an error.
- `gen.any.construct`: `Any<|S: Show| -> Box<S>>(e)` is the constructor
  with its type written.
- The 96 decided trait value examples are respelled with the arrow; no
  verdict changes.
- The owner accepted the RFC on PR #176.

### Trait values in the core (RFC 0022)

- New chapter 25: `core.any.type` (binders by position, one bound per trait,
  bounds in trait declaration order, equality is plain equality),
  `core.any.construct`, `core.any.witness` (open names and `Closed` checked
  wherever a bound is), `core.any.open` (one block-scoped open of a place),
  `core.any.close` (`pack`), `core.any.exit` (including a borrow into the
  payload returned through an accessor), `core.any.held` (logical trait
  values always held in `L`), `core.any.kernel` (one opaque kernel type) and
  `core.any.dyn` (the core's run time carries witnesses; tables are
  erasure's).
- Chapter 13: trait value forms in `core.syntax.*`; `core.check.take` and
  `core.check.put` treat a logical trait value type as a permission type;
  `core.dyn.state` gains witness cells and type bindings in frames;
  `core.dyn.erasure` and `core.dyn.steps` gain the new forms.
- `gen.any.type`: a binder's bound names each trait at most once. Before:
  repeats with different arguments were allowed.
- `core.any.held` and `core.any.kernel`, after acceptance and by the
  owner's decision: the snapshot of a logical trait value has the unit
  type, as a permission's does. Before: the opaque kernel type of its trait
  value type. Found while building the Lean model: the opaque constant
  would have to abstract terms, which needs their types.
- `core.any.open`, after acceptance and by the owner's decision: the
  statement writes the type of the place it opens, `open p: U as <S..> { s }`,
  and is rejected when `U` is not the place's type. Before: `open p as
  <S..> { s }`. Found while building the Lean model: with the type written,
  the opened names and their bounds are known before the body is checked.

### Trait values amended (RFC 0053)

- `gen.any.compile`: a trait value carries the addresses of its witnesses'
  member tables and each destructure is compiled once. Before: one copy of
  each destructure per witness list, which needed the whole program.
- `gen.any.layout`: the body holds no bound type name inline, by the
  finite-types relation. `gen.any.layout.marker` and the derive
  `LayoutIndependent` are removed. Before: a holder declared the marker.
- The class `Prebuilt` is renamed `Closed` and `gen.any.prebuilt` becomes
  `gen.any.closed`. Open names are defined by exclusion: every type, const
  and logical variable except a `Closed` parameter and a logical result
  declared `Closed`. `Closed` may bound const and logical parameters and
  logical results, and not a trait method's own parameters.
- `gen.any.keys`: a trait value type mentions every open logical name its
  witnesses mention. Before: only `using` keys counted, so a generic
  function's lifetime parameter, a closure's parameter or a trait's `Self`
  could hide a key.
- `gen.any.construct`: a destructured type is hidden again only under
  traits of the bound it was destructured with and their supertraits.
- `gen.any.held`: a logical trait value hides what a trait value may hide.
- The owner accepted the RFC on PR #166.

### Language changes for compile time (RFC 0050)

- Remove glob imports. `mod.use.glob` now rejects every `*` in a use tree,
  for a module's contents, an enum's variants, a brace-list entry and a
  re-export. Before, a final `*` imported the accessible contents of a
  module or the variants of an enum, with shadowing by named bindings,
  ambiguity reported at a use and a fixpoint for cycles.
  `mod.names.collision`, `mod.names.lookup` and `mod.vis.local` lose the
  sentences that deferred to the glob rule.
- `mod.use.forms` states that an enum's variants are imported by name and
  that trait associated items and other type members are not imported.
  Before, only the glob rule said either.
- `cfg.placement`: nothing inside a declaration is gated except an impl
  member and the contents of a body. Before, `cfg` could gate a parameter,
  a field, a variant and a trait member. A field of a struct literal and
  of a pattern can still be gated.
- The compiler is to warn about unused imports, unused parameters, `needs`
  entries and local names, and a binding pattern name that is also a
  variant of the matched enum. These are the first warnings about source
  code and add no rule.
- The owner accepted the RFC on PR #163. Nothing is implemented yet.

### `unfold!` names a body ([RFC 0046](design/rfcs/0046-unfold-term.md))

- `unfold!(f(args))` is a logical term for one layer of `f`'s body, under
  RFC 0008's unchanged access rules (`logic.unfold.application`); it no
  longer is a proof of an equation.
- The equation `f(args) === unfold!(f(args))` is proved by a hole
  (`logic.unfold.scope`); a fact opens or folds where the expected type
  writes `unfold!` (`logic.unfold.open`).
- A signature may write `unfold!`, expanded at its declaration, so callers
  see the body; restated contracts use it instead of copied bodies
  (`logic.unfold.signature`, `gen.trait.contract.restate`).

## 2026-12-09

### `std::class` is `std::marker`

- The module that declares `Copy`, `Discard`, `Drop` and `Logical` is
  renamed `std::marker` (owner's decision, 2026-12-09), the name Rust uses
  for its marker traits. `mod.std.builtin` and the prelude table of
  `mod.prelude` say so; nothing else changes.

### Facts of left operands, and their names ([RFC 0042](design/rfcs/0042-operand-facts.md))

- In a chain of `&&`, `||` or `==>`, each operand is checked knowing the
  operands before it: true for `&&` and `==>`, false for `||`
  (`logic.facts.flow`, now covering `==>`).
- `(h: c)` names an operand other than the last: `h` proves `c` (`!c`
  for `||`) in the later operands of its chain and nowhere else. A
  guarded branch gets the whole condition's proof through `if g: c`,
  and names a part with `prove!` (`logic.facts.flow.named`).

### Range loops through `Range<T>` ([RFC 0041](design/rfcs/0041-range-loops.md))

- The built-in `for i in a..b` (`ops.for`) is retired: `a..b` builds
  std's `Range<T>` (`ops.range`), and `for` steps it like any iterator.
- `Iterator` gains `within(origin, now)` and two laws; a loop knows
  `within(start, it)` at every step, so a range loop's body knows
  `a <= i && i < b` (`gen.std.iter.within`).
- An implementation may restate a member's signature with its own logic
  members written out; a call that selects it sees the restatement
  (`gen.trait.contract.restate`). RFC 0008's opening rules are unchanged.

### What a loop's exits prove ([RFC 0040](design/rfcs/0040-loop-exits.md))

- `while h: c` names the condition: `@C` in the body, `@!C` in the loop's
  `else` block; a loop's names are never in scope after it
  (`ops.loop.named`).
- `while`, `while let`, `for` and `loop` take a `gives` of proofs and
  permissions, proved at every exit; a loop binds them like a call
  (`let r # (e) = loop ..;`), `break v # (p)` passes them, and an `else`
  block after a `while` or `for` body runs at the condition-false exit,
  giving the loop's value and entries (`ops.loop.gives`).
- `for x # (st) in &mut it` iterates a named iterator in place, so kept
  bindings can state facts about the loop's position; `st` names each
  step's `next` proof (`ops.for.place`). There is no loop-invariant
  construct: kept bindings serve.

### `matches!`, and named arms of any shape ([RFC 0039](design/rfcs/0039-logical-matches.md))

- `matches!(e, p)` and `matches!(e, p if c)`: a proposition in logic, a
  `bool` at run time (`logic.matches`, `ops.matches`). As a condition the
  run-time form makes the proposition known.
- A proof of `matches!` is used through its meaning, a logical `match`:
  excluded arms close with `unreachable(_)`, the selected arm knows its
  guard (`logic.matches.use`). Arms of a match on a run-time place see
  their facts refined (`logic.match.refine`); a hole takes a goal at `v`
  for a known `x === v` with `v` closed or constructor-headed
  (`logic.hole`).
- Named arms may hold `_`, `..`, `@`, ranges and alternatives, proving a
  `matches!` with each name tied; a fully named arm proves `s === p`
  (was `s == p`) (`ops.match.named`). Every arm knows its proposition
  (`ops.match.facts`).

### Trait interfaces over model types (`core.check.trait`)

- A trait's logical members see each type by its model: an
  implementation's witness has the interface at the model types of its
  receiver, arguments and associated types, so `impl Add for u32` states
  `add_ok` over `Nat`. Structs and enums name their model inductive.
- A type parameter brings a model type variable and a model function
  besides its snapshot type, which instantiation replaces by the argument's
  model type and model, so a member contract over `ModelOf<Self>` holds at
  `u32` as a statement about `Nat`.
- An implementation's function matches its member's contract up to
  conversion, so it may restate the contract with logic fns unfolded
  (`gen.trait.contract.restate`, RFC 0041).

### Termination of implementations by their form ([RFC 0044](design/rfcs/0044-impl-termination.md))

- An implementation's bounds, and the projections in its associated type
  definitions, must be below its head: a smaller receiver, or a receiver
  no larger and a smaller whole goal (`core.check.impl.founded`,
  `core.check.impl.founded.assoc`). No projection appears in a bound or
  head, and a bound fixes an associated type only to types built from the
  head's parameters.
- The traits a trait requires, through supertraits and `where` clauses,
  form no cycle (`core.check.trait.acyclic`).
- A derived implementation is bounded `P: Tr` for each parameter its
  fields mention (`gen.derive.impl`); a type's structural model is
  indexed by its own parameters.
- The size-change analysis is gone: trait resolution needs no
  termination check beyond these forms.

### Core forms for abort, absurd and proved-primitive obligations ([RFC 0038](design/rfcs/0038-core-abort-absurd-prim-bounds.md))

- `abort &k` borrows the root permission `Abort`; `absurd t` ends a path
  with a proof of `False` (`unreachable(p)`, a loop no `break` leaves).
- A proved primitive's proof parameter must have the obligation of
  `ops.by.prop`, which the core computes from the operation and operand
  types (`core.check.prim`).

### Where the root permissions are declared

- `mod.std.builtin` now names the module of `perm.root`'s root
  permissions: `Abort`, `Heap` and `Globals` are declared by rule in
  `std::perm`, beside `Deed`, and `mod.prelude` lists them, as RFC 0003's
  accepted examples use them with no import. `perm.root` said they are
  declared by the specification but named no module.

### Copy in the core (owner decision)

- Define *Copy* in chapter 13: primitives, pointers, function pointers,
  tuples and arrays of Copy types, a type parameter bounded `Copy`, and a
  struct or enum declared `Copy` whose fields are Copy at its arguments.
  Before, the core treated only primitives and pointers as Copy, so a
  `T: Copy` value could be neither moved nor returned.
- A type parameter bounded `Copy` is plain. A Copy type has no cleanup:
  declaring a type `Copy` together with `!Discard` or `Drop`, or a
  parameter `Copy` together with `?Discard`, is an error.
  `types.class.copy` states the same for source types.

### Moves on some paths only (owner decisions)

- `values.match.move`: a by-value `match` on a value that is not plain
  moves it in every arm once one arm does; an arm drops the payload it does
  not bind when the arm ends (K2 of RFC 0034's issue, decided 2026-12-09).
- `values.open.join`: an owned local that is not plain, moved on some paths
  and whole on others, is dropped at the end of each path that has it
  whole, instead of being rejected. There are still no run-time drop flags;
  a value is dropped at the end of the branch rather than of the scope.

### The surface grammar (RFC 0028)

- Chapter 30 states the grammar: words and marks, declarations, types,
  patterns, statements and expressions, each production naming its rule.
- The attributes are a closed set: `derive`, `cfg`, `cfg_attr`, `test`,
  `path`, `decreases` and `attr`. `#[ignore]` is `#[test(ignore)]`, and
  `#[model(derive(..))]` is `#[derive(Model(derive(..)))]`, since a derive
  may take arguments (`gen.derive.args`). An unknown attribute is an error.
- `@true` and `@false` are proof types; ranges do not chain; an `else`
  branch knows the negation of its condition (`logic.facts.flow`).
- The owner accepted the RFC on PR #140 (2026-12-09).

### Comparison chains (RFC 0035)

- Comparisons chain in one direction: `0 <= i < n` is `0 <= i && i < n`,
  `a == b == c` is `a == b && b == c`. A chain holds `<`, `<=` and `==`,
  or `>`, `>=` and `==` (`===` as `==`); `!=` and `!==` never chain, and
  a mixed direction is an error.
- Each operand is evaluated at most once, left to right, stopping at the
  first false link; a middle place is borrowed until its second link.
- The owner accepted the RFC on PR #141 (2026-12-09).

### Patterns and matching (RFC 0029)

- Chapter 31 states the patterns (or, ranges, slices, `n @ pattern`,
  constants), the order arms are tried, exhaustiveness, what each arm
  knows, `if let` with let chains, `let .. else` and `while let`.
- Named branches: `if h: c` gives `h` a proof of `c` in its branch and of
  `!c` in later branches; `h: pat =>` proves the scrutinee equals the
  pattern.
- The owner accepted the RFC on PR #136 (2026-12-09).
## 2026-12-09

### Consuming arms of a by-value `case` (RFC 0034)

- A by-value Core `case` arm written with a binder list moves the
  scrutinee, even an empty one (`V() =>`); `V =>` leaves it. A moving arm
  takes the payload's permissions into `L`.
- Elaboration drops a non-plain enum with a `case` whose every arm has a
  binder list. A one-path move in a source `match` stays rejected
  (`values.open.join`).
- The owner accepted the RFC on PR #139 (2026-12-09).
## 2026-12-09

### Proof slots on proved operations ([RFC 0036](design/rfcs/0036-proof-slots.md))

- Accepted, not yet in force: every Core primitive operation that has an
  obligation (integer arithmetic, negation, shifts, division, narrowing
  `as`, array and slice indexing and ranges) and `prove!` can be given its
  proof explicitly with `e by p`. Without `by` the obligation is found in
  scope, as before. `by` ends an expression; anything after it is P0021.
  `by` where nothing is owed, or on a library member, is P0323; a proof
  whose operands are calls is P0324.

## 2026-12-08

### Charter, asset, deed and stake; `perm` records (RFC 0017)

- Rename the permission algebra: `Resource` is `Charter`, `Loc<R>` is
  `Asset<C>`, `Token<R>(loc, v)` is `Deed<C>(asset, stake)`, and a
  contribution is a stake. The token rules are the deed rules. A resource
  step is a permission step. `Scope::Token<k>` and `Assurance::Token` are
  `Scope::Deed<k>` and `Assurance::Deed`.
- Rename rule identifiers: `perm.resource`, `perm.resource.empty`,
  `perm.loc`, `perm.token`, `logic.kept.token`, `ops.using.token`,
  `mem.tokens` and `core.check.enter.token` become `perm.charter`,
  `perm.charter.empty`, `perm.asset`, `perm.deed`, `logic.kept.deed`,
  `ops.using.deed`, `mem.deeds` and `core.check.enter.pinned`.
- Add `perm.record`: a record with indices is declared
  `perm Name(indices) { fields }` and is always `Logical`. It was written
  `#[derive(Logical)] struct Name(indices) { fields }`, which is now
  rejected.
- The owner accepted the RFC on 2026-12-13.

### Contracts, fungibility and capabilities ([RFC 0003](design/rfcs/0003-fungible-contracts.md))

- Accepted, not yet in force: every `needs` and `gives` entry is
  `Fungible`, and its type is determined by what a call writes, never by
  what is in scope; `#` passes a permission explicitly.
- Root permissions `Abort`, `Heap` and `Globals` exist only because an
  entry (`main` or a generated test entry) was granted them. `abort` and
  `assert` need `&Abort`, allocation needs the allocator's `Needs`
  (`Heap` for `System`), and acquiring a `static mut` needs `&Globals`. A
  trusted import names the root of each effect and may not give a root it
  does not take.
- No built-in operation tests at run time: arithmetic, narrowing `as` and
  signed `MIN / -1` are proved; a test is written with `assert` or an
  `Asserted` assurance. The checked column of `ops.split` is withdrawn.
- One container family: `VecIn<a, T>` becomes `Vec<a, T>`, there is no
  `Vec<T>` bound to `System`, and no container implements `Drop`.
- The decided examples change as the F23 audit in
  `issues/assurance-arithmetic.md` lists, when the build lands.

## 2026-12-07

### Trait values (RFC 0012)

- Add trait value types `Any<|S: B| Body>`, built by the type itself as a
  tuple struct's constructor and taken apart by an irrefutable pattern.
  Hidden types are fresh and scoped; bodies are `LayoutIndependent` in them;
  witnesses are exact destructured types or `Prebuilt`; keys a hidden value
  may depend on stay in the type; a trait value's `Held` is a logical trait
  value so arenas can release them.
- Revise `gen.no-dyn` and `core.syntax.none` accordingly.
- The owner accepted the RFC on PR #104. `Some`, tuple structs, type-equality
  tests and frame-local dictionaries remain separate work.
## 2026-12-09

### `using` blocks (RFC 0030)

- A `using` scope always has a body: `using [<k>] HEAD [as PAT] { BODY }`.
  Several scopes are one tuple head, `using (a, b) as (x, y) { .. }`; a
  tuple of scopes is a scope (`gen.scope.tuple`), checked in Core by
  `core.check.enter.tuple`, and a tuple of permissions is a permission.
- The key is named by a binder before the head, `using<k>`. The keyword
  stays `using`, reserved; `with` is an ordinary name.
- The owner accepted the RFC on PR #134 (2026-12-09).
## 2026-12-09

### Recursive and nested logical types ([RFC 0031](design/rfcs/0031-recursive-logical-types.md))

- Accepted, not yet in force: a logical struct or enum may mention itself,
  directly or nested through another logical type's parameter (a `Tree`
  with `Seq<Tree>` children). Every logical type becomes an inductive
  declaration of the kernel, with positivity checked and nested
  occurrences turned into auxiliary mutual types. Logic fns over nested
  types recurse by a measure (`size_by`); permissions, runtime fields and
  recursive `perm` records stay out.
## 2026-12-10

### Recorded dependencies for item caches (RFC 0056)

- No rule changes. Per-item caches (module signatures, typed bodies,
  lowered bodies, proof results, Core memos) are filed by path identity
  and reused only when the item's text and the declarations it consulted
  are unchanged, gated by `--verify-incremental` and a randomized edit
  test.

## 2026-12-10

### Static data (RFC 0052)

- Add the class `Literal`, the trait `Structural` and the type
  `Static<T>`, one vocabulary for data in the compiled program. `Literal`
  is the class of types whose values can be written out in full by the
  compiler; `static` items need it, and `static mut` items keep `Discard`.
  `Structural` is a trait over `Eq` with one law: equal models give
  identical snapshots. `Static<T>` is a copyable handle to a `T` in the
  program, formed from a constant expression where the type is expected,
  read with `get`; a handle to text or a slice gives its address with `as_ptr`.
- Rename the proposition `Static` to `StaticAt`, now typed, and the
  string-literal trait `Literal` to `FromStatic`, whose method takes a
  `Static<str>`. Before, `Static(a, v)` spoke only of bytes and
  `from_static` took an address and a length with the facts.
- `&` is a mode and never part of a stored type. A stored reference is a
  `Static<T>` or a `Ref`.
- One trusted fact widens: `trusted.static-fact` is now about a value of
  any `Literal` type at its address. Before, it was about literal bytes.
- The owner accepted the RFC on PR #165. Nothing is implemented yet.
## 2026-12-09

### Shifts by their mathematical meaning (RFC 0033)

- `x << n` means `x * 2^n` and `x >> n` means `floor(x / 2^n)` for every
  amount. `<<` is checked, or proved where facts show it fits, like `+`
  and `*`; `>>` never fails. Wrapping stays explicit (`wrapping_shl`).
- `<<` and `>>` take an amount of any unsigned integer type; the shift
  methods keep `u32`. `checked_shr` and `overflowing_shr` stay.
- The owner accepted the RFC on PR #137 (2026-12-09) for implementation on
  PR #132.

## 2026-12-05

### Local proof assumptions (proposed RFC 0011)

- Specify how a checked trusted body can construct an erased proof with
  `assume!(P)` or `assume!(_)`, and how the compiler identifies each
  assumption for the consuming build's trust report.

### Shared reference models (RFC 0010)

- Define the logical model of a shared reference as the model of its
  referent when the reference was made. Reads with the matching capability
  expose that model through their checked contract. The model erases.

## 2026-12-03

### Code organization, packages, configuration and testing (RFC 0006)

- Adopt explicit modules and descendant privacy, with crate identities and
  module signatures for separate compilation.
- Add registry-free package identities, workspace manifests, crate dependency
  scopes, platform request composition and proof-aware public exposure.
- Select cfg before semantic checking and define checked built-ins, test
  discovery and process-isolated execution.
- The owner accepted the RFC on PR #57 for implementation on PR #72.
  Portable package and build-task protocols remain separate decisions.

### 128-bit runtime integers (RFC 0009)

- Add `i128` and `u128` with the existing fixed-width literal, arithmetic,
  bitwise, and proof rules.

### Explicit logical equations (RFC 0008, proposed)

- Generalize explicit body access to inherent and trait implementations sharing
  a canonical receiver constructor in the defining module or its descendants;
  free helpers use module ancestry without the receiver restriction.
- Make `unfold!(call)` a built-in expression returning an ordinary checked `===`
  proof for one instantiated body layer. Replace the proposed scoped opening
  statement; equation production alone has no comparison effect. Existing
  equality lemmas and `rewrite ... using` provide folding and substitution.
- Retain opaque defaults, separate source visibility, exact captures, checked
  dependencies and erasure. No new trust or general macro mechanism is added.
  The owner authorized implementation in #59 assuming #65 will be accepted.

## 2026-12-02

### Generic core decisions (RFC 0007)

- Reconcile PR #44 with G1-G11 and G7a: checked contracts, laws, logical
  members and defaults, development dictionaries and release specialization.
- Require exact trait/implementation source signatures; retain declared
  contracts on concrete calls. Remove the draft's contract-adapter policy.
- Specify declared Copy/Discard evidence, independent structural coherence
  ignoring logical indices, full associated identity and Rust-style qualifiers.
- Retain index equalities before erasure, one-pointer function addresses and
  validated intrinsic bindings. Add no new trust or runtime ownership tracking.
- Require finite generic instantiation and terminating combined bound/type
  normalization. G8 uses size-change analysis, admitting receiver descent
  with compensating growth elsewhere; unknown projection sizes require a
  justified bound or rejection. The draft's fixed-argument rejection is withdrawn.
- Const generics and derive generation remain later build follow-ups. New
  litmus is paper coverage; this design change does not implement generics.

- Correct the default-body example to require a static proof, and select
  each trait application in a separately bounded helper in the associated-output
  mismatch example. Their rejection outcomes and error codes are unchanged.

### Rust's spellings ([RFC 0004](design/rfcs/0004-rust-spellings.md))

- `interface` becomes `trait`; `import` becomes `use`, the C import
  included, with `import` and `export` reserved; a class is written in
  `#[derive(..)]`, and the compiler derives `Copy`, `Logical` and
  `!Discard`. The words are Rust's because the constructs are.
- Twenty-seven rule ids that carried the old words are renamed, among them
  `gen.interface` to `gen.trait`, `mod.import` to `mod.use` and
  `types.class.syntax` to `types.class.derive`. An RFC may rename ids
  until the first alpha.
- The specification, the standard library, the examples and the litmus
  programs are rewritten, and the parser reports each old spelling with
  the new one.
- An implementation of `Copy`, `Discard` or `Logical` is an error
  (P0223); a declaration has one derive list.

### Type, expression and numeric decisions (RFC 0005)

- Specify conditional aggregate, Boolean and runtime-address comparisons,
  with checked generated tuple implementations and no fixed arity cap.
- Require explicit struct fields and explicit discarding of non-unit
  statement results; preserve linear obligations and lexical pattern borrows.
- Specify one parent hold and complete checked restoration for multiple
  accessor places, including dependent invariants and nested holds.
- Use selected-target usize/isize widths consistently in snapshots, proofs,
  caches and concrete-width emitted code without merging source types.
- Align logical and runtime signed division with truncation toward zero;
  use separate Euclidean normalization for signed wrapping. Require proof
  excluding runtime MIN%-1, even for constant operands.
- Reject bare unsigned negation; omit saturating shifts; define count-based
  retained shifts, total zero counts, signed truncate, rotations and bytes.
- Preserve the existing cast/arithmetic baseline pending RFC 0003's separate
  assurance change. No new trusted rule or implementation is introduced.

## 2026-12-01

### Name binding ([design/name-binding.md](design/name-binding.md))

- Resolve type and value names separately with nearest-binding lookup
  and no retry after a type error. Modules share the type namespace;
  named-field struct construction uses it without reserving a value name.
- Make module/import collisions visibility-aware, while rejecting
  redundant imports even when they name identical declarations.
- Check every dependency of exposed signatures and contracts, including
  logical functions and visible fields. Ordinary methods are private by
  default; interface members inherit visibility without member modifiers.
- Restrict ordinary user-type implementations to the defining package
  without granting private-field access.
- Reject static patterns and missing constructor payloads. State scope
  for block declarations, locals, generic/value parameters and contracts,
  and require unique names within binding groups.
- Add direct declaration imports and per-entry aliases. Selective imports
  introduce only selected names and bind all visible target namespaces.
- Require declared package source names independent of checkout directory
  names. Manifest encoding and broader packaging work remain separate.

### Core semantics ([design/core-semantics.md](design/core-semantics.md))

- State ownership soundness for permission-free linear values. Opening a
  struct no longer permits plain or absent fields to hide an enclosing
  `!Discard` obligation; explicit destructuring consumes that obligation.
  Runtime moves still read without invalidating storage.
- Define permission-bearing construction through open fields and `pack`,
  defer dependent field compatibility to packing, and require every whole
  value to have all active components initialized.
- Permit an owned, unborrowed plain local to merge as unavailable after a
  conditional move. Previously every whole/moved-out mismatch was an error.
- Give core integer literals their resolved width and signedness, and
  require independent range validation after source type checking.
- Specify size zero and alignment one for empty runtime payloads.
  Replace address-only cell identity with erased origins and slots;
  retyping transfers authority between views and zero-sized regions get
  fresh origins through Create. No runtime identity machinery is added.
- Adopt the revised holds and scopes of `core-contents`, retaining old
  facts at old versions and semantic lifetime freshness on each entry.

### Foreign-entry checking and publication

- Preserve the existing nullable C pointer representation of `Option<Ptr<T>>`
  when narrowing the general C-layout guarantee to extern types.
- Limit `core.check.foreign` to function entry obligations. Previously it
  also required core validation of unused extern types, published aliases
  and export names; these publication checks belong to the backend.
- Reject elided `needs(..)` and `gives(..)` on defined extern functions.
  Previously the entry rule did not explicitly address contract elisions.

### What the core knows ([design/core-contents.md](design/core-contents.md))

- The core knows no lifetime, reference or lending. The lifetime rules are
  trusted declarations of `std::lifetime`, checked from their signatures.
  Before, the core chapter said nothing about lifetimes, while the model of
  the core had a lending statement, a reference type and reads and writes
  through references. (`core.syntax.none`, `life.rules`, `life.lend`)
- Aliases, accessor calls and `using` are holds: `hold x = M p` to
  `release x`, checked by the core along each path. `enter` calls a
  scope's `enter`, and the token it gives is pinned to the hold until it is
  passed to `exit`; a helper may borrow it and nothing else takes it by
  value. That each entry makes a new lifetime is the promise of the
  trusted rule *New*, not of the core's names. Before, an accessor call held its arguments to the end
  of the enclosing statement or alias block, the core left the overlap
  rules of an alias to elaboration, and there was no core rule for
  `using`. (`core.shape`, `core.check.hold`, `core.check.accessor`,
  `core.check.alias`, `core.check.release`, `core.check.hold.exit`,
  `core.check.accessor.pass`, `core.check.enter`, `core.check.enter.token`,
  `elab.hold`, `elab.accessor-extent`)
- A hold is not released while a hold made from it is in force.
  (`core.check.release`)
- `assert` has a checked body in `std` and no form in the core.
  (`ops.assert`, `core.syntax.none`)
- Function pointer types, the address of a function and a call through a
  pointer are in the core. Before, the core had none.
  (`core.syntax.types`, `core.syntax.places`, `core.check.fn-address`,
  `core.check.call-pointer`)
- Interfaces are declarations in the core, and a call through a bound is
  checked against the interface. Dictionaries and specialization are
  chosen after checking. Before, elaboration turned an interface into a
  struct of function values and a bound into a dictionary parameter.
  (`core.syntax.decls`, `core.check.interface`, `elab.table`, `elab.dict`)
- `[T]`, `str` and `char` are core types. Element and range places carry
  the proof that they are in bounds, and an element is never moved out; an
  element is assigned by `replace`. `&mut` of a part of a whole place
  updates the whole's content, and opens the struct only where a sibling
  field's type mentions the field the path goes through, at any level of
  the path; overlapping parts of one call need a proof that they are
  apart. Before, the core had only `p[o]` on arrays, no
  proof of bounds, and the rule that arguments do not overlap unless both
  are `&`. (`core.ctx.unsized`, `core.check.element`, `core.check.len`,
  `core.check.call.part`, `core.check.apart`, `values.element.move`,
  `elab.element`)
- Statics are place roots of the core and `static mut` storage has an
  address constant and trusted `acquire` and `release`. Before, the core
  had no statics. (`core.check.static`, `core.check.static-mut`,
  `core.dyn.static`)
- A function of `std` may be a trusted declaration; outside `std` only an
  imported C function states something unchecked. Before, the C import was
  said to be the only such place, though the memory primitives were
  already trusted. (`mod.std.trusted`, `trust.no-assume`)

## 2026-11-30

### Empty resource validity

- Every `Resource` implementation proves `valid(empty())` as a fifth law.
  The token invariant includes locations with no tokens. Previously the
  specification asserted that invariant without an empty-validity law,
  while the Lean model restricted it to locations with tokens. Empty
  ownership does not mean uninitialized storage. Model, compiler and
  example updates are tracked for the core section's implementation pass.
  (`perm.resource.empty`, `perm.invariant`)

### Proof-kernel implementation

- The reference compiler will implement its proof kernel independently in
  Rust and compare it with Lean's kernel on the same terms, claimed types
  and logical environment. Before, the compiler record left the kernel
  implementation open. This settles the architecture for M5; it changes
  no language rule and adds no trusted axiom. Implementation and
  comparison are still to come.

### Operator precedence

- Operators bind and group as a table in chapter 6 says: Rust's order,
  with `===` and `!==` among the comparisons, and `==>`, grouping to the
  right, and `<==>` below `||`. Comparisons do not chain, and neither do
  ranges. Before, the specification gave no precedence; the parser's
  table was the only statement of it. (`ops.precedence`,
  `ops.precedence.chain`)

### Conservative defined extern functions

- Every defined `extern fn`, including private callbacks, now has a
  conservative interface: no generic or logical inputs, no nonempty
  `needs`, no borrowing modes or resource transfers, and only admitted
  C value types. Pure `gives` propositions and logical reasoning inside
  the body remain allowed. Before, foreign callers were bound by erased
  contracts only by convention. (`trust.abi`, `trust.abi.definition`,
  `trust.abi.values`, `trust.abi.callback`)
- Only unrestricted `pub extern fn` publishes a foreign name;
  `pub(mod)` and `pub(pkg)` do not. Export headers expose the layouts of
  the value types they mention; `pub struct` alone is source visibility.
  (`trust.abi.export`)
- No runtime validation is synthesized. The programmer writes explicit
  boundary functions. Core checking retains and validates the entry
  classification before erasure. (`trust.abi.checks`, `core.check.foreign`)

- `extern` can annotate any type declaration; unsupported representations
  are rejected. Defined extern interfaces require recursively qualified
  extern types. `pub extern` types publish standalone header declarations;
  aliases publish typedefs. Before, there was no explicit type opt-in.
  (`trust.abi.type`, `trust.abi.type.export`)
- Ordinary user-defined types and functions no longer promise a C ABI.
  Previously all structs, unions and arrays promised C layout and layout
  queries were described entirely by C's rules. Extern representations
  retain their C guarantee. (`types.struct`, `types.array`, `mem.layout`,
  `trust.layout`)

### Literals, bits and locals, as Rust has them

- A number without a suffix that nothing in its function fixes is an
  `i32`, or an `f64` if it is a float. Before, the type of an unsuffixed
  number was not said. (`types.primitive`)
- `&`, `|` and `^` are defined on `bool`, evaluating both operands. Before,
  they were defined on integers only. (`ops.int.bits`)
- A shift amount is a `u32`, whatever the type shifted. Before, its type
  was not said. Rust takes any integer type; the methods `checked_shl`,
  `wrapping_shl` and their like take a `u32`, and so does the operator
  here. (`ops.int.bits`)
- `let x;` declares a local with no value, assigned before it is read and
  once unless `mut`. Before, the form was not in the specification, though
  a litmus program used it. (`values.local`)

### The standard library

- The standard library is the package `std`, and the prelude is a table of
  its names. Before, `mod.prelude` said a fixed set of names needed no
  import and did not say which. The memory primitives, the equality lemmas
  and the lifetime library are not in it. (`mod.prelude`, `mod.std`)
- The primitive types, `Ptr`, `size_of`, `align_of`, the classes and the
  logic's own types are declared by rule in modules of `std`, and only `std::prim` gives a primitive type
  methods of its own. Before, nothing declared them, and an `impl` block
  with no interface could be written for any type in any module.
  (`mod.std.builtin`)
- A function of `std` may have its body still to be written, as `{ .. }`;
  a program that reaches one cannot be built. (`mod.std.pending`)

## 2026-11-29

### Modules

- A new chapter: a module is a directory, a package a tree of modules, and
  there are four visibilities with the file as the default. Before, "a
  module is one file" and fields were private to it, with no more said.
  (chapter 16)
- An item depends only on the declarations of what it uses; a package has
  a signature made from declarations alone. `transparent` logic fns are
  removed. (`mod.check`, `mod.declaration.complete`, `mod.signature`,
  `logic.fn.opaque`)
- The C backend is the reference implementation's, not the language's.
  Import blocks are complete in themselves and checked against the header;
  exports produce a header. (`compile.c`, `trust.import.check`,
  `trust.import.struct`, `trust.abi.export`)
- Imports and the rule for which methods need one. (`mod.import`,
  `mod.method.own`, `mod.method.outside`)

### Integers, bits and bytes

- Arithmetic that does not abort, bit operators and methods, the
  non-aborting conversions, byte-array conversions of integers, and
  float-to-bits conversions. Before, only checked arithmetic and proved
  shifts were specified. (`ops.int.variants`, `ops.int.bits`,
  `ops.int.convert`, `ops.int.bytes`, `ops.float.bits`)

### Corrections after review

- Every type has a model: its structural model unless it implements
  `Model`. Before, a type had a model only if it declared one, and a
  generic container's contracts were ill-formed for an element type without
  one. `#[derive(Model)]` now only states the default.
  (`types.logical.model.structural`, `logic.capture`, `gen.derive.model`)
- A mutable accessor states what the yielded place first holds, and that
  fact is usable when the place is received. Before, `at_mut`, `cell_mut`
  and `range_at_mut` stated only the final value, so a caller could not
  prove what `v[0] += 1` does. (`fn.accessor.yield`, `mem.trusted`)

- A closure written without `move` cannot consume a capture. Before, it
  could capture a value by move, and a function that called it twice ran
  the consuming body twice. (`fn.closure.no-consume`)
- A borrowed shape is used through projections into the original place, and
  there is no mutable shape. Before, a shape by `&` or `&mut` was said to
  be an accessor over the same memory, which the layouts do not allow.
  (`gen.derive.shape.borrowed`, `gen.derive.shape.no-mut`)
- `find` says that the character occurs at the position returned and
  nowhere earlier, and that `None` means nowhere. `decode_at` relates the
  character to the bytes. Before, both contracts admitted wrong results.
  (`text.search`, `text.decode`)

### Statics

- `static` declares an immutable global with an address, and `static mut`
  storage guarded by the memory permission, obtained with `acquire` and
  returned with `release`. Before, there was no global state.
  (`static.item`, `static.mut`)

### Function pointers

- `fn(..) -> R` is a type: the address of a function, with no contract.
  (`fn.pointer`)
- A C-ABI function is declared `extern fn`, and `extern fn(..) -> R` is the
  type of its address. Before, a function "may be exported" with no syntax.
  (`trust.abi`, `fn.pointer.extern`)

### Lifetimes

- The rule Shorten is removed. It took a proof that one lifetime outlives
  another, and no rule produced one. Several places are lent under one
  lifetime instead. (`life.one-lifetime`, `life.lend.several`)

### Iteration

- `for` runs over any `Iterator`, or over a `Consume` type by its
  `into_iter`. `for x in &p` and `for x in &mut p` lend `p` for the loop.
  Before, `for` was defined for integer ranges only. (`ops.for.iter`,
  `ops.for.consume`, `ops.for.lend`, `gen.std.iter`)
- `.` looks through `Deref`. Before, there was no automatic dereference.
  (`ops.deref.dot`)
- A method's receiver may have a type that dereferences to `Self`.
  (`fn.method.receiver`)
- The permission a method needs is an associated type of its interface, and
  a `move` closure's is read off its body. Before, it was a type parameter,
  `Iterator<P = ()>`. (`gen.interface.perm`, `fn.closure.move.needs`)
- Permission types form tuples. (`perm.tuple`, `perm.lookup.normalize`)
- An interface method may have a default body. (`gen.interface.default`)

### Scopes

- `using name = e;` and `using name = e { .. }` enter a `Scope` and leave
  it on every way out of the block. (`ops.using`)
- An associated type may take logical parameters. Before, it took none.
  (`gen.assoc`)
- The lifetime library gains `Lend` and `LendMut`, and a twelfth trusted
  rule, so a lifetime can be opened over ordinary code as well as over a
  closure. (`life.lend`)

### Owning closures

- `move |x| body` is a closure that owns its captures, is a value, and
  implements a one-method interface. Before, every closure was second-class
  and none could be stored. (`fn.closure.move`)

### Text

- A new chapter: `str`, `char`, boundaries and slicing, literals, the
  `Static` fact, and formatting with `f".."` literals and `debug`.
  (chapter 15)
- A function may pass on a closure it was given. (`fn.closure.forward`)
- A constant or a literal may be the root of an accessor's result.
  (`fn.accessor.origin`)

### Models, equality and derivation

- Naming a runtime place in logical code means its model, with no fallback
  to the snapshot. Before, a type with no model was read as its snapshot.
  (`logic.capture`, `types.logical.model`)
- Snapshot types are closed, and the functions of bounded integers are
  listed. (`types.logical.snapshot.closed`, `types.logical.snapshot.int`)
- `==` in logical code is the type's equivalence, distinct from `===`.
  (`logic.eq.equiv`, `gen.std.logical`)
- The standard interfaces state contracts against the model's relations.
  Before, each paired a logic member with a runtime member on the runtime
  type. (`gen.std`)
- Derivation is by structural representation, with `#[derive]` and
  `#[model(derive(..))]`. (`gen.derive`)
- An interface may build on others and bound their associated types, and a
  bound may name several interfaces. (`gen.interface.super`,
  `gen.interface.assoc-bound`)

### Constants

- `const` items. (`const.item`)

### Third review corrections

- A stored value's permissions have a home: the initialized cell. Before,
  the core named two homes, the logical context and a whole place, and
  could not say where a vector's buffer token is once the vector is moved
  into the heap. (`core.ctx.own`, `core.ctx.own.cell`, `mem.cell.owns`)
- A match on a proof produces a proof, and a witness does not leave it as
  a value. Before, matching bound a witness as a logical value, so two
  proofs of one proposition built from different witnesses could be told
  apart, which proves a falsehood. A witness needed as a value is a
  logical result. Choice is a library function. (`logic.prop.match.proof`,
  `logic.prop.witness`, `logic.choice`)
- A `prop` arm is written `Arm(witnesses) => { condition }`, and a proof is
  built with `Name::Arm(witnesses) @ proof`. (`logic.prop.decl`,
  `logic.prop.build`)
- An alias fixes the indices of its place at the binding. (`values.alias`,
  `core.check.alias`)
- Returning a `&mut` alias from an accessor passes the access to the
  caller instead of ending it. (`core.check.accessor.pass`)
- The memory permissions and primitives accept element types that are not
  `Discard`. Before, `take`, `init` and `move_range` had unmarked
  parameters, so a vector of linear elements could not be justified.
  (`mem.class.param`)
- `Raw` is declared `!Discard`.
- A destructor is checked as taking `self` by value, so it may leave
  fields moved out. Before, the core's return rule for `&mut` parameters
  rejected what the surface allows. (`core.check.drop-def`)

### Naming a place

- `let x = &p;` and `let x = &mut p;` bind an alias of a place that lasts
  to the end of the enclosing block. Before, a place could be used only in
  the expression that wrote it, so an accessor's result could not be named
  and nothing could be proved about it after the call. (`values.alias`,
  `core.check.alias`)
- `Option::get` in the arena example has its natural contract again.

### Equality and the arena proofs

- Equalities are used through four library lemmas, and a `match` on a
  logical variable refines the goal and the facts in scope. Before, the
  specification gave no way to use a proved equality. (`logic.eq.use`,
  `logic.match.refine`)
- `rewrite t => u;` makes the checker compare modulo an equality or an
  equivalence to the end of the block; its proof follows `using`.
  `prove(P)` is an expression, and `by` after it gives the proof or names
  a procedure. (`logic.prove`, `logic.rewrite`)
- The arena has a model, a map from live keys to values, and `insert`,
  `get` and `remove` state their results against it. Its proofs are
  written out except associativity of the resource.
  (`examples/arena.prvb`)
- `drop` in the core is defined for `Discard` types only, and a type
  parameter is never plain. (`core.ctx.drop`)
- The `aligned_alloc` declaration is the C17 one; a C17 library is
  required. (`mem.alloc.sys`)

### Discard

- The `linear` keyword is replaced by a class. `Discard` is held by every
  type unless it is declared `!Discard`. (`types.class.discard`)
- Linearity is no longer inferred from fields: a type with a linear field
  declares `!Discard` or implements `Drop`. (`types.class.discard.fields`)
- A type parameter is `Discard` unless marked `?Discard`. Before, nothing
  said whether generic code could drop a value of a type parameter, and the
  vector's `deinit` discarded elements of any type. `deinit` now requires
  an empty vector, and `clear` exists only for `Discard` elements.
  (`types.param.discard`, `mem.containers`)

- The memory permissions are `!Discard` for every element type. Before,
  `PointsTo` and `Range` were linear unless the element type was `Copy`.
  `vacate` is the explicit step for cells of `Copy` values. (`mem.class`,
  `mem.vacate`)

### Second review corrections

- The core says where a permission is: in the logical context or in a whole
  place. `take` and `put` move one between the two, and `unpack` and `pack`
  divide and gather a struct's holdings. Before, an opened field's content
  was a projection of a snapshot, which grants nothing, so the core could
  not account for a function using a token stored in a struct.
  (`core.ctx.own`, `core.check.take`, `core.check.put`, `core.ghost.homes`)
- The `needs` arguments of a call are no longer all sent to the kernel:
  proofs are, permissions are checked as in a step. (`core.check.call`)
- `Held<T>` of a declared-linear type is linear even when it holds nothing.
  Before, `held(ticket)` could discard a linear value with no permission in
  it. (`types.logical.held`)
- `aligned_alloc` is imported with C's own result, a nullable pointer, and
  its permissions are indexed by that result. `Raw` is built in Proverb.
  Before, the import returned a three-field struct that C does not return.
  (`mem.alloc.sys`, `mem.model`)
- The arena's resource has one representation for every combination, so the
  unit law holds. Before, joining the authoritative part with the empty
  piece gave a different constructor. (`examples/arena.prvb`)
- Validate-two is a sixth trusted token rule, for two borrowed tokens whose
  values differ. Before, the arena's helper joined two borrowed tokens,
  which is unsound if both borrows are of one token.
  (`perm.rules.validate-two.borrowed`)
- The arena's free list has a no-duplicates invariant. Without it `insert`
  could not prove that the index it took is no longer free.

### Capture

- Capture by model is confirmed as the rule. The alternative, capture by
  snapshot with explicit views, was set aside: a contract such as `Clone`'s
  must hold across values whose representations differ.

### Allocators

- **The block token names its allocator.** `Block(a, n)` became
  `Block(by, a, n)`, a library permission over an authoritative map held by
  the allocator. This replaces the earlier patch that made `free` refuse an
  empty block: authority to free is now an entry in one allocator's map.
  (`mem.alloc.*`)
- **Memory has a byte-level view.** Addresses count bytes, `size_of` and
  `align_of` are constants, and two trusted steps convert between
  uninitialized bytes and uninitialized cells. (`mem.layout`, `mem.retype`)
- **Allocation goes through an `Allocator<by>` interface.** The typed
  primitives `alloc`, `alloc_array`, `free` and `free_array` are gone; the
  trusted base is C's `aligned_alloc` and `free`. (`mem.alloc.interface`,
  `mem.alloc.sys`)
- **Containers take their allocator per call and are linear.** The vector
  example is now `VecIn<a, T>`. (`mem.containers`)
- **Everyday containers are wrappers.** `Vec<T>` wraps `VecIn<SYS, T>`,
  takes no allocator, aborts on failure and implements `Drop`.
  (`mem.containers.sys`)
- **A structure in an arena can be released without a walk.** `Held<T>` is
  the permissions a value holds, `held(x)` obtains it, the trusted step
  `abandon` gives up a cell's value without reading it, and a type opts in
  by implementing `Dissolve`. (`types.logical.held`, `mem.abandon`,
  `mem.containers.release`)
- **Interfaces may take a logical parameter.** (`gen.interface.logical`)
- `UninitCells<T>(a, s)` describes a set of cells that is not an interval.

### Corrections after an external review of the first draft

- **Terms and resource steps are distinct.** The five token rules were
  described as logic functions, and logic functions as pure. A pure
  `create(v)` would denote the same location on every call. A logic fn with
  a permission in its signature is now a resource step: an erased action,
  not a term, whose logical results are fresh names. The core has a `step`
  statement and a checking rule for it, beside the kernel's judgement for
  terms. (`logic.fn.kinds`, `perm.rules`, `core.check.step`)
- **A snapshot describes a permission and does not contain it.** Nothing
  said so, and `snap(v).init` could be read as a second, spendable token.
  (`types.logical.snapshot.perm`, `logic.capture.perm`)
- **Witnesses are logical results.** The rule that a witness is obtained by
  matching on a proof is not available in the logic: a witness inside an
  existential can only be used to prove another proposition. A witness the
  caller needs as a value is returned as a logical result with its proof in
  `gives`. (`fn.contract.only`, `fn.result.logical`)
- **An empty block is not authority to free.** `Block(a, 0)` could be made
  at any address and satisfied `free`'s contract with `n = 0`, so a copy of
  a live allocation's base pointer was enough to free it. `free` now needs
  `n > 0`, and an empty block is discarded, not freed.
  (`mem.block.authority`, `mem.trusted`, `mem.free-array`)
- **An accessor's result must come from its caller.** No rule rejected an
  accessor that returned one of its own locals. (`fn.accessor.origin`,
  `core.check.accessor-def`)
- **The negated loop condition is known only on the condition-false exit.**
  "After a loop, the negation of its condition is known" made
  `while true { break; }` prove `False`. In the core a loop now has an exit
  signature and `break` passes arguments to it. (`logic.facts.loop-exit`,
  `core.check.loop`)
- **By-value parameters are owned locals, and "plain" respects `linear` and
  `Drop`.** The core's return rule exempted parameters, and its definition
  of plain admitted a linear struct of plain fields, so the core could not
  reject a function that drops a linear parameter. (`core.ctx.content`,
  `core.check.return`)
- **`Clone` preserves the model, not the snapshot.** A deep clone has a
  different buffer address. (`gen.std`)
- **Every imported C function is trusted.** The rule that a function with no
  contract is safe to call when its parameters need no permission was
  wrong: a function with no pointer parameters can free storage an earlier
  call handed out. A declaration now also asserts a frame, and library
  state is modelled with a permission. (`trust.import.all-trusted`,
  `trust.import.state`)
- **The arena example is complete.** It now states the authoritative-set
  algebra, with exclusive fragments, and defines `insert` and `remove`.

### Earlier the same day

- The source file extension is `.prvb`.
- The language is named Proverb.
- The borrow modes are spelled `&` and `&mut`, in Rust's positions. They
  were `ref` and `mut` written before the parameter name.
- The contract blocks are named `needs` and `gives`.
- The core calculus and the elaboration into it were added (chapters 13
  and 14).
- First draft of chapters 1 to 12, the examples and the litmus corpus.
