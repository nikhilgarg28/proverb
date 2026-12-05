# First enforcing executor for host tasks

- **Kind:** decision
- **Status:** later
- **Blocks:** executing host tasks and compiling their generated targets

## Question

Which executable ABI should the first enforcing host-task runner support?
The approved [native build input format](native-build-inputs.md) specifies
the task's declared inputs and tool requirement. It also requires the
executor to enforce those declarations, including clocks and randomness.

The Linux C toolchain container is suitable for running pinned GCC. An
ordinary native process in that container can still observe time and
entropy, and the container does not enforce a task's declared file access
or subprocess policy. The compiler's current executable entry also has no
checked interface for reading declared task data and writing generated files.

Start with a checked Proverb host binary compiled for a pinned WebAssembly
toolchain. Give its task entry explicit access to arguments, declared file
and environment values, and a bounded output area. The embedder implements
that interface and rejects missing capabilities, so the same boundary
covers file names, subprocesses, network, clock and randomness. Decide how
the host binary requests that interface, which runtime and SDK are pinned,
and how generated outputs are passed back. Generated source is checked as
ordinary Proverb code.

The alternative is a native Linux tool plus a sandbox that can enforce
the same input boundary. It would permit reuse of the C toolchain for the
generator, at the cost of implementing and auditing a stronger native
executor and establishing the task I/O API separately.

## Log

### 2026-12-04, PR #72

The workspace pin and declarative task metadata have an approved format.
The build keeps generated roots unavailable until a runner can enforce
its declared inputs. A successful Docker GCC build does not establish the
enforcement necessary for arbitrary host tools.

### 2026-12-04, PR #72 scope update

The owner deferred automatic host tasks and their executor. The task-specific
Lean model, manifest declarations and generated-root metadata are parked in
the [prototype commit](https://github.com/nikhilgarg28/proverb/commit/f6dcb1fd79c3f0cfa42437e45f187aeeddbe48e4)
and its parent. A future implementation can revisit the interface against a
concrete generator. Ordinary builds can consume checked-in generated source
in the meantime.
