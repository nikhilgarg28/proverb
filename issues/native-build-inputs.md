# Portable inputs for native builds and host tasks

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner approval on PR #72's implementation thread

## Question

Which declarations should expose pinned build inputs and enforced tasks to
packages? [RFC 0006](https://github.com/nikhilgarg28/proverb/pull/57) settles the
source and build context boundaries. It leaves the toolchain and task
protocols open in the
[package formats decision](https://github.com/nikhilgarg28/proverb/blob/codex/code-organization-rfc/issues/package-formats.md).

The Linux C check on PR #72 pins a toolchain image by its Linux/amd64 manifest
digest. It pins the Proverb executable by content and compares bytes from two
offline builds at different paths using the same source lock.

| Input | Proposed first format |
| --- | --- |
| Toolchain | The workspace owns a versioned `Proverb.toolchain.toml`. Each record identifies one target and backend, the SHA-256 of the Proverb executable, and the immutable image digest of the C toolchain and sysroot. Select one record explicitly for the initial Linux C implementation. Keep package source records in `Proverb.lock`. |
| Host task | Declare a named `[build.tasks.NAME]` entry. Name its executable as a host binary target with a declared package requirement. Register its host requirements in metadata resolution before execution. Supply ordered arguments, package-relative file inputs, environment variable names and relative output paths. |
| Generated source | A target can select `path = { task = "schema", output = "lib.prvb" }`. The output is admitted only from that task's validated output directory. Proverb checks it through the ordinary source pipeline. |
| Task execution | Run the checked host tool in an isolated execution environment with read-only mounts for declared inputs and a staging directory for declared outputs. Disable networking. Enforce declared file, environment, subprocess, clock and randomness inputs. An explicit source epoch configures cooperating tools. Direct clock access requires a separate enforcement mechanism. Reject execution when enforcement is unavailable. Include the tool, environment, selected context and input content in the cache key. Publish only the validated output set. |
| Native providers | Declare provider identities and requirements on contributing crates. Resolve one provider for each identity in the selected artifact's link closure. The toolchain record pins the platform inputs. Exact native library metadata and additional target contexts can follow the Linux C slice. |

One alternative is to encode all build inputs in `Proverb.lock`. A separate
record lets the same source graph be reused across toolchains and gives image
pins their own update lifecycle. Another is an executable build script with
advisory rerun hints. That leaves the dependency graph and the cache key
dependent on arbitrary execution.

An acceptance case for host tasks should generate one Proverb crate root.
An unrelated source edit must reuse the generated output. Changing the tool,
an input file or a declared environment value must rerun the task. A generator
that tries to read an undeclared file, access the network, or publish an
undeclared output must fail. The compiler must still reject an invalid
generated crate.

## Log

### 2026-12-04, PR #72 follow-up

Proposed the next package-facing formats after selecting the Linux C
reproducibility slice. The fixture does not need a new manifest schema.

### 2026-12-04, PR #72 follow-up

The owner approved the workspace toolchain file and task declarations,
including explicit host tools, inputs and outputs and generated target
references. The initial toolchain target is Linux x86-64 with the C backend.

### 2026-12-04, PR #72 scope update

The owner kept the pinned Linux C toolchain and deferred automatic host tasks
and their generated-source declarations. The
[executor decision](host-task-execution.md) records the parked prototype.
