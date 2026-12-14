# Model equivalence in the constructor facts example

- **Kind:** decision
- **Status:** open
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
