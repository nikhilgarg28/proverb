# Build RFC 0003: contracts, fungibility and capabilities

- **Kind:** task
- **Status:** open
- **Blocks:** acceptance of RFC 0003, which the owner means to decide once the implementation is trusted
- **Rules:** `perm.fungible`, `perm.fungible.builtin`, `fn.contract.fungible`, `fn.contract.determined`, `fn.contract.determined.gives`, `fn.contract.find`, `fn.contract.find.choice`, `perm.root`, `fn.entry.roots`, `ops.abort.authority`, `ops.no-test`, `ops.as.value`, `ops.assurance`, `mem.alloc.heap`, `static.mut.globals`, `trust.import.roots`

## Goal

The Lean model, the core checker, the type checker, elaboration and the
standard library implement the rules of
[RFC 0003](../design/rfcs/0003-fungible-contracts.md), in slices that each
leave every suite passing.

The RFC is `draft`. The owner asked for the build to start before it is
accepted, in pull requests that are merged after it. Until then every pull
request under this task says that it implements rules that do not yet
bind.

## Baseline

This build depends on the [reconciled design](https://github.com/nikhilgarg28/proverb/pull/46)
and the [primitive token foundation](https://github.com/nikhilgarg28/proverb/pull/106).
Generic Core, the two generic compilation profiles, fixed-width integer
lowering and the `linear` proof procedure are available. Typed primitive
tokens already carry exact resource witnesses, locations and contributions
through ordinary calls, erased resource steps, named and unnamed
contract outputs and control-flow edges. Scope lookup on the foundation
requires one matching primitive permission.

User-written `Fungible` evidence, associated permission entries, sparse
contract arguments and bindings, and precise mutable contract places
remain build work. A concrete law probe currently needs elaboration
support for a `Logical` supertrait, shared logical formals and permission
snapshots. Roots, generic scope dispatch and arithmetic migration depend
on this general contract path.

## Slices

1. Use the approved candidate order for exact primitive token contracts.
   Reserve explicitly used places first. Make omitted choices in
   declaration order and let each choice constrain the following ones.
   Retain source ownership and check the explicit result in Core.
2. Add checked `Fungible` evidence and general permission entries, with
   snapshot equality for concrete and abstract uses. Check associated
   bounds and keep nonfungible values on the ordinary argument and
   result paths. Implement complete positional and sparse named
   contract lists, written-argument type determination, actual unit
   slots and borrowing an actual mutable tuple place.
3. Connect the runtime and erased paths to the lifetime lifecycle and
   coordinate the generic scope build. Scope hooks use the same
   contract rules. Pinned scope tokens remain separate from authority
   borrowed for a hook call.
4. Grant the executable's listed `Abort`, `Heap` and `Globals` roots.
   Check the existing C entry boundary, the authority for abort and
   global acquisition, and allocator needs. Defer `Host` and designated
   foreign entries.
5. Complete F23 and the arithmetic evidence migration. Check an
   assurance call in both generic profiles before moving bare
   arithmetic and casts to the proved path. Record changes to decided
   examples for the owner before changing them.

## Validation

Each slice needs an accepted source client, rejected variants and an
independent Lean check of the relevant behavior. Validate execution in
the affected backends and profiles, mutate a check so its rejection can
fail, and report any omitted cases. Compare affected measured stages
against the preceding implementation on the same machine. The build
branch is checked against the design dependency while the RFC remains
separate.

The December 2 experiment below predates the generic compiler and
`linear` and measures only the earlier checked-arithmetic transition.

| Suite | Before | With the bound needed |
|---|---|---|
| `litmus-core`, accepted fixtures | 81 accepted | 16 rejected |
| `litmus/` through the front end, programs that reach the core | 42 accepted by the core | 8 rejected |

## Log

### 2026-12-02, opened

Opened at the owner's request to start the build in a pull request
separate from the RFC's. The state of the compiler and the measurement
above were taken first, since they decide the order. The Lean toolchain
could not be installed in the session that opened this: the host that
`elan` downloads from was refused by that session's network policy, so no
Lean was run there. Continuous integration runs it.

### 2026-12-07, current compiler baseline

The build now starts from the reconciled RFC and the primitive token
implementation. The old entry-grant prototype and search prerequisite
are superseded. F23 remains open.

### 2026-12-07, ordered primitive contract lookup

Primitive arguments and returns on the RFC build branch now select the
newest eligible unnamed token, or the newest eligible named token if
there is no unnamed match. Written ordinary arguments are reserved
before omitted entries are chosen. The search respects input modes and
previous choices and does not retry. Types are instantiated by the
existing checked primitive signatures before selection.

The source regression consumes the latest named token, prefers an older
unnamed token to a later named one, and preserves a token passed
explicitly by shared borrow. A shared choice may make a later owned
requirement fail. A fully explicit permission list can resolve that
case. The independent Lean reference checks these ordering and
reservation cases. Removing its unnamed preference falsifies a case.

The source checks at both target widths. Lean checks and executes the
actual emitted Core at both widths. C, Cranelift and LLVM dev and release
return 42 on the 64-bit host. The focused Rust contract tests, Clippy,
the Lean reference and repository checks passed. Seven matched
elaboration workloads changed by at most 0.018% in instructions
against `9e188754`. The new passing fixture uses 1.08 billion
instructions. The baseline reports two diagnostics for that source.
