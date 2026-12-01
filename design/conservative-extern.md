# Conservative foreign entries

- **Status:** accepted

## Problem

An erased function requiring a proof of `b != 0` has the same machine
arguments as division without that proof. An unchecked caller cannot be
assumed to satisfy the lost requirement. Borrow modes and linear runtime
values carry obligations even when their types have no logical fields.

## Decision

Every defined `extern fn` has a conservative, structurally checked
signature. No proof search or runtime assertion makes an ineligible
signature eligible. Logical computation inside its body is unaffected.
The programmer writes a boundary function with admissible inputs, performs
any explicit validation there, and calls a richer internal function.

The first value subset admits C-compatible runtime arithmetic scalars and
explicitly `extern`, nonempty `Copy` and `Discard` structs recursively
made from them. Unit is
permitted only as the result, corresponding to C `void`. Empty layouts,
pointers, borrows, enums and resource-bearing values wait for explicitly
designed boundary representations. Pure postconditions remain checked
facts; they are erased rather than demanded of foreign callers.

| Decision | Selected rule |
|---|---|
| Entry qualification | Every defined extern, even private or unused |
| Named publication | Only unrestricted `pub extern fn` |
| Restricted visibility | Ordinary file/module/package lookup; no public C symbol |
| Private callbacks | Same entry qualification; callable through a passed address |
| Input obligations | No logical inputs, nested logical fields, generics, or nonempty needs |
| Implicit obligations | No borrowed, linear or otherwise non-admitted ABI values |
| Results | Admitted runtime values or unit; pure gives facts only |
| Runtime checks | Only those explicitly written by the programmer |
| Imported C | Existing explicit trust and framing obligations remain |
| Type qualification | `extern` may annotate any type declaration; unsupported representations are errors |
| Type publication | `pub extern` publishes a standalone declaration; headers also include required private dependencies |
| Aliases | Transparent qualification; an extern alias validates its target and a public one publishes a typedef |
| Ordinary layout and calling convention | Implementation-defined except explicitly specified primitive representations, including nullable pointers; extern types/functions promise the C ABI |

## Alternatives

Convention-based exports have no validation cost but admit calls that do
not satisfy checked code's assumptions. Synthesized validators require
executable decision procedures and can add substantial work. Runtime
handles can support ownership protocols, but require state and a separate
invariant. These remain possible future extensions; none is implicit in
this rule.

## Compilation

Eligibility is established while logical fields and contracts still exist.
The core checker validates function entry obligations against complete types.
Erasure preserves entry classification and the type properties the backend
needs to validate representation requests before publication. Export names,
standalone type publication, alias targets and unused extern types are
backend concerns; they do not enlarge the core checker. Each backend
enforces the final symbol boundary.
A C backend compiles generated implementation files separately from foreign
source and exposes only the approved interface. Editing or including the
implementation into unchecked code is outside this build contract.

Source visibility, C calling convention and foreign symbol publication are
separate. No analysis of whether a function's address currently escapes is
needed. A `pub` ordinary function can still be used by checked Proverb
packages without becoming an unchecked foreign entry.

## Rules

| Rule | Meaning |
|---|---|
| `trust.abi` | Defined extern functions satisfy the entry rules |
| `trust.abi.definition` | Logical and resource requirements do not enter from C |
| `trust.abi.values` | A conservative structural value subset |
| `trust.abi.type` | Explicit opt-in and recursive type qualification |
| `trust.abi.type.export` | Standalone type publication and required dependencies |
| `trust.abi.checks` | No automatically inserted runtime validation |
| `trust.abi.callback` | Private callbacks meet the same requirements |
| `trust.abi.export` | Only pub extern publishes a name; headers expose required layouts |
| `core.check.foreign` | Core checks and preserves the boundary before erasure |
