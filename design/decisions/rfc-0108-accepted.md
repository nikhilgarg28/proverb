# RFC 0108 accepted: proofs see inside types that contain themselves, and every struct, enum and union gets a named type in the logic

- **Aliases:** —
- **Date (UTC):** 2026-12-25 02:35Z
- **Rules or area:** `types.snapshot.recursive`, `types.snapshot.recursive.held`, `types.snapshot.recursive.proof`, `types.snapshot.size`, `core.check.snapshot.inductive`, `core.check.snapshot.ptr`, `core.decl.inductive`, `types.logical.model.structural`, `core.syntax.terms`
- **Source:** project thread "Fix Core's model blow-up on nested types" (on "Let proofs look inside lists and trees that hold themselves through Box?", after a walk through the options: "so your proposal is for each Snap<..> to have an actual compiler generated logical type that refer to each other? If so that sounds reasonable yes")
- **Serves:** P1
- **Recorded in:** RFC 0108 (PR #497), spec chapter 108, issues/recursive-types-in-proofs.md
- **Audit:** —
