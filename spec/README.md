# The Proverb specification

The specification states the language as rules. Questions that are not
settled, and rules that are provisional, are tracked in `issues/` at the
top of the repository. New proposals follow the [RFC process](../design/rfcs/README.md).
A new rule listed by a draft/proposed RFC is proposed, not implemented or
accepted, even when its text is staged here for review. Proposed sections
are marked prominently. `cargo xtask context` shows RFC provenance and
status. Existing rules retain their authority and existing open issues.

Every new rule and later change to an existing rule is listed in the
responsible RFC's Rules table with boundary examples. Acceptance is an
explicit owner decision. The frozen legacy inventory records rules that
predate numbered RFCs without changing their status.

## Reading order

| Chapter | Subject |
|---|---|
| [01-overview](01-overview.md) | Goals, sorts of things, notation |
| [02-types](02-types.md) | Runtime and logical types, classes of types |
| [03-values-and-places](03-values-and-places.md) | Ownership, modes, places, open and whole, drop |
| [04-functions](04-functions.md) | Functions, contracts, accessors, closures |
| [05-logic](05-logic.md) | The logical layer |
| [06-operations](06-operations.md) | Proved and checked operations, control flow, loops |
| [07-generics](07-generics.md) | Traits, laws, implementations |
| [08-permissions](08-permissions.md) | Charters, assets, shares, the share rules |
| [09-memory](09-memory.md) | Memory shares and primitives, unions |
| [10-lifetimes](10-lifetimes.md) | The lifetime library and its trusted rules |
| [11-trust-and-c](11-trust-and-c.md) | Trusted declarations, C interop, compilation |
| [12-deferred](12-deferred.md) | What the first version leaves out |
| [13-core](13-core.md) | The core calculus: syntax, checking, run-time semantics, soundness |
| [14-elaboration](14-elaboration.md) | The translation from the surface language to the core |
| [15-text](15-text.md) | Strings, characters, literals, formatting |
| [16-modules](16-modules.md) | Modules, packages, visibility |
| [17-packages](17-packages.md) | Manifests, registry-free packages and crate dependency visibility (RFC 0006) |
| [17-generic-declarations](17-generic-declarations.md) | Accepted generic checking and compilation boundaries (RFC 0007) |
| [22-logical-unfolding](22-logical-unfolding.md) | Proposed explicit proof-body access and implementation contexts (RFC 0008); `unfold!` as a term for a body (RFC 0046, accepted, not built) |
| [36-proposed-comparison-chains](36-proposed-comparison-chains.md) | Comparison chains such as `0 <= i < n` (RFC 0035, accepted, not built) |
| [39-proposed-logical-matches](39-proposed-logical-matches.md) | `matches!(e, p)` in logic, and named arms with `_`, `..`, ranges or alternatives (RFC 0039, accepted, not built) |
| [40-proposed-loop-exits](40-proposed-loop-exits.md) | Named loop conditions, a loop's `gives` and `else`, and named iterators in place (RFC 0040, accepted, not built) |
| [42-proposed-operand-facts](42-proposed-operand-facts.md) | Facts of left operands of `&&`, `||` and `==>`, and naming them with `(h: c)` (RFC 0042, accepted) |
| [44-proposed-impl-termination](44-proposed-impl-termination.md) | Termination of implementations by their form, no size-change analysis (RFC 0044, accepted, not built) |
| [41-proposed-range-loops](41-proposed-range-loops.md) | `a..b` as std's `Range<T>`, the built-in range loop retired, what an iterator keeps across steps, and implementations that restate contracts (RFC 0041, accepted, not built) |
| [60-proposed-floats](60-proposed-floats.md) | Proposed floats: literals, IEEE model, operations, conversions, core primitives (RFC 0060, accepted, not built) |
| [18-try-blocks](18-try-blocks.md) | Local propagation and the lawful Try protocol (RFC 0002, its laws from RFC 0098) |
| [18-proposed-fungible-contracts](18-proposed-fungible-contracts.md) | Accepted by RFC 0003, not yet implemented: contract determination, fungible permissions, root permissions and proved arithmetic |
| [19-configuration-and-tests](19-configuration-and-tests.md) | Target layout, cfg and testing (RFC 0006) |
| [20-builtin-forms](20-builtin-forms.md) | Reserved bang syntax and assertion wrappers (RFC 0006) |
| [23-trait-values](23-trait-values.md) | Trait values: `Any`, its constructor and destructuring (RFC 0012, RFC 0053) |
| [25-core-trait-values](25-core-trait-values.md) | Trait values in the core calculus (RFC 0022) |
| [30-proposed-surface-grammar](30-proposed-surface-grammar.md) | The surface grammar, words to declarations (RFC 0028, accepted, partly built) |
| [31-proposed-patterns-and-matching](31-proposed-patterns-and-matching.md) | Patterns, exhaustiveness, facts per arm, `if let`, `let .. else`, `while let`, named branches (RFC 0029, accepted, not built) |
| [57-proposed-trait-value-syntax](57-proposed-trait-value-syntax.md) | How trait values are written: the binder form as a type argument, names in the `Any` pattern (RFC 0057, accepted, not built) |
| [63-proposed-search-visible-bodies](63-proposed-search-visible-bodies.md) | `open logic fn`, which logic bodies proof search sees, and what proves `v[i]` in bounds (RFC 0063, accepted, being built) |
| [70-proposed-inductive-propositions](70-proposed-inductive-propositions.md) | Declared propositions: arms and their parts, recursion on a proof, `Or`, the core's declaration (RFC 0070, accepted, being built) |
| [80-proposed-permissions-as-structs](80-proposed-permissions-as-structs.md) | Permissions as ordinary structs: sealing, transport by equality, `Phantom`, erased functions, `Remains<T>` (RFC 0080, accepted, not built) |
| [81-proposed-dependent-tuples](81-proposed-dependent-tuples.md) | Tuple types whose components mention earlier ones: values that carry their own proof (RFC 0081, accepted, not built) |
| [82-proposed-machine-model](82-proposed-machine-model.md) | A sequential machine model, Corps, `Place` and `Ptr::via`, the Heap's `Grant` (RFC 0082, proposed) |
| [166-proposed-exact-types](166-proposed-exact-types.md) | What a memory cell says about the type of its value, and which types can be stored (RFC 0166, accepted, not built) |
| [111-proposed-fixed-layouts](111-proposed-fixed-layouts.md) | `repr`, the bytes of a value, `transmute`, views and `coerce` (RFC 0111, accepted, built) |
| [90-proposed-allocators](90-proposed-allocators.md) | Allocators feed the Heap: `Fresh` blocks, `adopt`, the Heap's `Bytes` (RFC 0090, accepted, not built) |
| [84-proposed-exact-equivalence](84-proposed-exact-equivalence.md) | The equivalence laws as checked members, `ExactEquiv`, and how proof search uses them (RFC 0084, accepted, not built) |
| [88-proposed-proof-argument-inference](88-proposed-proof-argument-inference.md) | Logic-call parameters found from proof arguments' propositions (RFC 0088, proposed) |
| [89-proposed-impl-evidence](89-proposed-impl-evidence.md) | Elaboration writes the evidence for every trait requirement and Core only checks it (RFC 0089, accepted, being built) |
| [33-proposed-recursive-logical-types](33-proposed-recursive-logical-types.md) | Accepted by RFC 0031, not yet implemented: recursive and nested logical types |
| [35-proposed-consuming-arms](35-proposed-consuming-arms.md) | Consuming arms of a by-value `case` (RFC 0034, accepted, not built) |
| [37-proposed-proof-slots](37-proposed-proof-slots.md) | Accepted by RFC 0036, not yet implemented: proof slots on proved operations, `e by p` |
| [91-proposed-direct-captures](91-proposed-direct-captures.md) | Explicit runtime capture lists and environments (RFC 0091, draft revision of RFC 0024) |
| [92-proposed-receiver-lending](92-proposed-receiver-lending.md) | Explicit lending and iterator loop heads (RFC 0092) |
| [93-proposed-iterator-combinators](93-proposed-iterator-combinators.md) | Adapters and consumers in std::iter (RFC 0093, draft) |
| [97-proposed-loop-labels](97-proposed-loop-labels.md) | Labels on loops and blocks, `break` and `continue` of an outer loop (RFC 0097, proposed) |
| [99-proposed-projected-bounds](99-proposed-projected-bounds.md) | Bounds on associated types in implementations (RFC 0099, proposed) |
| [101-proposed-proof-strategies](101-proposed-proof-strategies.md) | Proof strategies as logic fns, and `names!` (RFC 0101, accepted, being built) |
| [104-proposed-proof-holes](104-proposed-proof-holes.md) | What a proof hole may do by itself (RFC 0104, accepted, being built) |
| [108-proposed-recursive-types-in-proofs](108-proposed-recursive-types-in-proofs.md) | Snapshots of runtime types that contain themselves (RFC 0108, accepted, not built) |
| [113-proposed-deciding-propositions](113-proposed-deciding-propositions.md) | Deciders for `decide!`, `DecidableEq`, `#[decidable]` and `classical!` (RFC 0113, accepted, not built) |
| [123-proposed-closure-lists](123-proposed-closure-lists.md) | Closures list everything they use, by name or by type (RFC 0123, accepted, not built) |
| [127-proposed-types-in-groups](127-proposed-types-in-groups.md) | Types that contain each other, and logic fns that call each other (RFC 0127, accepted, not built) |
| [120-proposed-without-rewrite](120-proposed-without-rewrite.md) | The language without `rewrite` (RFC 0120, accepted, built) |
| [121-proposed-asm-code](121-proposed-asm-code.md) | Asm blocks: registers as unions, instructions as functions with contracts, labels (RFCs 0121, 0130, 0171 and 0172, accepted, not built) |
| [49-proposed-drop-contracts](49-proposed-drop-contracts.md) | What `drop` borrows and gives, `Merged` for two parts that need one permission, and the `drop` of `Vec` and `Box` (RFC 0049, accepted, built but for some drops) |
| [128-proposed-static-mut](128-proposed-static-mut.md) | `static mut` for every type: `StaticMut`, `StaticCell`, `MemBlock::UNINIT`, a `MemBlock`'s bytes (RFC 0128, accepted, being built) |
| [135-proposed-contracts-as-parameters](135-proposed-contracts-as-parameters.md) | `needs` and `gives` behave as parameters and results: blocks, `final!`, mixed results, function pointers (RFC 0135, accepted, being built) |
| [132-proposed-loop-writes](132-proposed-loop-writes.md) | Which writes make a loop forget a fact (RFC 0132, accepted, built) |
| [146-proposed-ignored-values](146-proposed-ignored-values.md) | A statement may not ignore a value (RFC 0146, accepted, not built) |
| [140-proposed-asm-core](140-proposed-asm-core.md) | How the core writes asm blocks, labels and a union read in place (RFC 0140, accepted, not built) |
| [142-proposed-asm-memory-operands](142-proposed-asm-memory-operands.md) | How the core writes a variable or stack data as an operand of an instruction (RFC 0142, accepted, not built) |
| [149-proposed-asm-borrowed-memory](149-proposed-asm-borrowed-memory.md) | Addresses, and memory behind a borrow as an operand of an instruction (RFC 0149, accepted, not built) |
| [153-proposed-asm-parts](153-proposed-asm-parts.md) | Parts of registers, and addresses as numbers, as arguments of instructions (RFC 0153, accepted, not built) |
| [158-proposed-asm-pointers](158-proposed-asm-pointers.md) | Loading a pointer from memory, and taking one out of a register, in asm code (RFC 0158, accepted, not built) |
| [162-proposed-copy-for-generic-types](162-proposed-copy-for-generic-types.md) | A generic type is `Copy` where its fields are, `Option` and `Result` included (RFC 0162, accepted) |
| [169-proposed-asm-operand-forms](169-proposed-asm-operand-forms.md) | How the core writes the form of an instruction's operand (RFC 0169, accepted, not built) |
| [134-proposed-threads](134-proposed-threads.md) | Threads, atomics, locks, shared statics, `Send`, and types that can't own themselves (RFC 0134, accepted, not built) |
| [150-proposed-waiting-and-fibers](150-proposed-waiting-and-fibers.md) | Waiting, fibers, groups, cancelling and `select` (RFC 0150, accepted, not built) |
| [151-proposed-runtimes-and-io](151-proposed-runtimes-and-io.md) | Runtimes of one's own, std's I/O, and simulation (RFC 0151, accepted, not built) |
| [115-proposed-foreign-boundary](115-proposed-foreign-boundary.md) | What may pass between Proverb and code in another language, `import c`, and what is trusted (RFC 0115, accepted, being built) |
| [175-proposed-memory-of-a-waiting-fiber](175-proposed-memory-of-a-waiting-fiber.md) | How a function that may wait is compiled, and what a waiting fiber keeps (RFC 0175, accepted, not built) |
| [136-proposed-places-with-proofs](136-proposed-places-with-proofs.md) | Tuples of places that carry proofs (RFC 0136, accepted, not built) |
| [138-proposed-constants](138-proposed-constants.md) | Constants in modules, functions, implementations and traits, and as text (RFC 0138, accepted, being built; its rules for the core changed by RFCs 0210, 0211 and 0213, accepted) |
| [139-proposed-named-allocators](139-proposed-named-allocators.md) | Allocators named by their types, with no global one (RFC 0139, accepted, not built) |
| [143-proposed-allocator-origins](143-proposed-allocator-origins.md) | C allocators named by types, and allocation that always returns a `Result` (RFC 0143, accepted, not built) |
| [148-proposed-deref](148-proposed-deref.md) | Following a type to its value: `Deref` and `x.*` (RFC 0148, accepted, being built) |
| [187-proposed-proof-directed-reinterpretation](187-proposed-proof-directed-reinterpretation.md) | Changing a value's type with a proof that its bytes represent the target (RFC 0187, accepted, built but for the shapes that the RFC leaves for later) |
| [212-proposed-spare-values](212-proposed-spare-values.md) | Enums without a tag, small tags and the order of fields, as Rust has them (RFC 0212, accepted, not built) |
| [216-proposed-partial-values](216-proposed-partial-values.md) | Slots, partial structs and arrays, and turning a full one into the value (RFC 0216, accepted, not implemented) |
| [215-proposed-kept-values](215-proposed-kept-values.md) | A value that a scope keeps from its start to its end (RFC 0215, accepted, not built) |
| [214-proposed-elements-of-known-lists](214-proposed-elements-of-known-lists.md) | How the kernel reads an element of a list that is written out (RFC 0214, accepted, being built) |
| [222-proposed-repeated-variants](222-proposed-repeated-variants.md) | Arrays of one variant without fields, for types that are not `Copy` (RFC 0222, accepted, being built) |
| [217-proposed-cells](217-proposed-cells.md) | Cells, values that change behind `&`, and the types stored in place on top of them (RFC 0217, accepted, not built) |
| [227-proposed-references](227-proposed-references.md) | One kind of reference, with lifetimes as in Rust, and where borrows end (RFC 0227, accepted, being built) |
| [229-proposed-deref-as-in-rust](229-proposed-deref-as-in-rust.md) | Following a type to its value as Rust does: `*x`, and `&b` at an argument (RFC 0229, accepted, being built) |
| [243-proposed-const-fn](243-proposed-const-fn.md) | Functions that constants and statics may call, and arrays whose elements are each made (RFC 0243, accepted, being built) |
| [228-proposed-rust-crates](228-proposed-rust-crates.md) | Rust crates in a Proverb program (RFC 0228, accepted, being built) |
| [232-proposed-more-rust-functions](232-proposed-more-rust-functions.md) | 128-bit integers, arrays and `!` for Rust functions (RFC 0232, accepted) |
| [234-proposed-generic-rust](234-proposed-generic-rust.md) | Generic Rust functions and types (RFC 0234, accepted) |
| [244-proposed-blanket-impls](244-proposed-blanket-impls.md) | Blanket implementations by header (RFC 0244, accepted) |
| [248-proposed-rust-output](248-proposed-rust-output.md) | Readable Rust output, external entries and safety for Rust callers (RFC 0248, accepted) |
| [249-proposed-rust-std](249-proposed-rust-std.md) | Rust's `std` without a crate (RFC 0249, accepted, not built) |
| [256-proposed-unroll](256-proposed-unroll.md) | The proof strategy `unroll`, for each number in a known range (RFC 0256, accepted, not built) |

## Conventions

**Rules.** A rule has an identifier and one paragraph:

> r[values.modes.unmarked]
> An unmarked parameter takes its argument by value.

Identifiers are stable. Text may be revised; an identifier is never reused
for a different rule.

**Examples.** Code blocks are Proverb unless marked. A block may end with a
verdict comment: `// accept` or `// reject: rule.id`. The `litmus/` directory
holds the same kind of program as separate files.

**What is trusted.** The specification identifies the core
rules (which a kernel checks against), the trusted rule sets of chapters 8
to 10 (each a short list, stated in full), and trusted C declarations and explicit assumptions admitted in
checked trusted bodies (chapter 11). Everything else is derived and checked.

## Structure of the definition

The surface language of these chapters is defined by elaboration into a
small core calculus. Only the core, the trusted rule sets, trusted C declarations and
admitted source assumptions are trusted. A model of the core as an executable interpreter
is the reference against which the litmus corpus is run.
