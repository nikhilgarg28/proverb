# Retire the directory-derived source mode

- **Kind:** decision
- **Status:** open
- **Blocks:** retirement of the loose loader and generated std copies
- **Rules:** `pkg.root`

## Question

Adopt [RFC 0095](../design/rfcs/0095-explicit-source-inputs.md) to
remove the flag and directory-derived modules together? Keeping a second
loader for tests would continue to hide differences in name resolution.

## Log

### 2026-12-21

The owner requested retirement of both and separate migration PRs.
Preserve single-file packages and Core JSON. Track the design review
here until the owner records acceptance.
