# Runtime backend preparation and executable commands

- **Kind:** task
- **Status:** open
- **Blocks:** development builds without C compilation
- **Rules:** `compile.c`, `compile.overflow`, `core.dyn.erasure`, `trust.abi.export`

## Goal

Verify the erased runtime IR, share backend preparation, add a Cranelift
prototype, and compare its executions with generated C and Lean. Add
`build`, `check` and `run` commands with separate backend and artifact
choices. Record erasure, shared preparation, each code generator, C
compilation and linking costs rather than conflating them.

The work targets the currently merged core fragment. Revisions specific
to issues #27/#28 are deferred while another contributor implements them.
No new automatic runtime contract checks are introduced.

## Verification

Run every accepted core fixture and generated executable programs through
C and the native backend against Lean outcomes. Test rejection before
erasure, malformed IR, checked overflow, pointer/reference operations,
foreign aggregate ABI and symbol visibility. Mutation tests must show that
verification and differential tests detect intentionally weakened checks.
CLI tests cover process statuses, unsupported entry signatures, artifact
selection, failed tools and timing reports. Native code is not described
as sanitizer-instrumented merely because a C harness is sanitized.

## Log

### 2026-12-01, owner request and entry decision

The owner requested autonomous implementation of shared backend preparation,
Cranelift, differential testing, profiling and executable CLI commands, with
multiple PRs as needed. Core revisions #27/#28 remain separate work. The
owner selected: “Allow `main() -> ()` and `main() -> u32`; unit exits
successfully, u32 supplies the process exit status.” Both alternatives
specified no arguments or caller-supplied proof or permission obligations.
The accepted [launcher record](../design/executable-entry.md) states this
convention separately from compiler implementation.
