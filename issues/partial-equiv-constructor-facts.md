# Model equivalence in the constructor facts example

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner decision 8 on 2026-12-15 for PR #242
- **Blocks:** acceptance of `litmus/logic-hole/constructor-facts.accept.prvb`
- **Rules:** `gen.std`, `gen.std.logical`, `logic.eq.equiv`, `logic.hole.fact`

## Question

Should the local enum `Opt<T>` in the constructor facts example declare
a model derive or supply a handwritten relation? The program implements
`PartialEq` and compares the models in a guarantee. Neither the model
nor the implementation supplies `PartialEquiv`. The example expects
acceptance, while the standard trait requires that relation.

A handwritten relation can match the constructors and compare payloads.
A model derive expresses the same intent once the compiler generates the
implementation. Inferring a relation solely from a runtime comparison
would change the rule for structural models.

## Log

### 2026-12-13, implementing logical equality

The type checker reports P0225. The example and its decided outcome are
unchanged. The separate structural-written-eq example already requests
the derive and needs compiler support for generating that implementation.

### 2026-12-13, model derives

The compiler now generates the requested model relation in
`structural-written-eq`. Its separate `Structural` bound remains unresolved.
The local `Opt` example still requests no model relation.

### 2026-12-14, PR #242

The driver test `chapter13_decided_examples_with_current_model_and_move_rules`
checks P0225 on the original program and successful checking after adding
only `#[model(derive(PartialEquiv))]` to a temporary copy of the enum.
This is the smallest tested change to restore the example's intended
coverage. The decision on editing the fixture remains open.

### 2026-12-15, checking the handwritten implementation header

There is a second, independent mismatch. The declaration `Opt<T>` requires
Discard and the implementation admits `T: ?Discard`. Even the argument
`other: &Self` therefore names a type that need not be well formed.
Align these bounds as part of any authorized fixture migration. Supplying
model equivalence alone cannot make this signature valid.

### 2026-12-15, PR #242, owner review of the migration

Require explicit model equivalence. Add the model derive to the example
and align the implementation bound with the declaration.
See [decision 8](m1-owner-decisions.md).
