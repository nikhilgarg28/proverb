# Prove conversion reflexivity for the real Core kernel

- **Kind:** task
- **Status:** open
- **Blocks:** instantiating the shared model's generic agreement theorem with the real Core kernel
- **Rules:** `core.check.return`

## Goal

Prove the shared agreement law for represented source types: a type
converts to itself in its logic context. The executable kernel's
`convTyIn` is currently partial, so Lean cannot reduce its body in such a
proof. The fragment logic has a separate proof of the law. This
obligation concerns the real kernel and needs a kernel argument.

## Log

### 2026-12-29, PR #1004

[The milestone 3 checkpoint](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8202619214)
keeps this obligation open and requires represented conversion
reflexivity as an explicit logic hypothesis in the generic theorem.
