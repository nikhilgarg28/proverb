# Exposing a job's result contract at join

- **Kind:** decision
- **Status:** open
- **Blocks:** The first-slice ThreadJob shape and result evidence
- **Rules:** `fn.closure.move.interface`, `fn.closure.move.needs`, `gen.assoc`, `logic.fn.opaque`

## Question

How should join expose facts relating an owned job's entry to its result,
including jobs supplied as move closures?

## Options

1. A named ThreadJob with Out, post, and run. Concrete jobs can implement it,
   but post is opaque to clients without exported lemmas and the current
   closure rule cannot synthesize its extra logic member.
2. A logically parameterized Out<entry: Snap<Self>> carrying proofs as
   fields. Associated logical parameters are allowed; dependent closure
   result inference and storage/result packaging still need validation.
3. A minimal one-method job interface initially, with an explicit named
   wrapper carrying result proofs when needed. Less automatic, narrower
   admission surface. Recommended first-slice direction.

## First-slice shape and examples

Recommend option 3: type Out: ?Discard and fn run(self) -> Out. This is the
existing one-method move-closure shape, not a new closure-adapter feature.
No post or Worker member is required. Dependent result components are
already described by fn.closure.result; examples must check logical capture
of entry facts, named proof-carrying results, and use from another module.

Recommend try_spawn returning the original job on startup failure and an
infallible join with a partial-correctness contract. Join may block forever;
unique ownership excludes double/invalid collection. A recoverable join
returning its handle is an optional platform/API choice, not a requirement.
Runtime-owned bookkeeping is the smaller surface; caller-allocated storage
is an alternative whose cleanup must use its matching allocator. Both need
actual result retention, exactly-once transfer, and publication contracts.

Fibers are not admitted in spec/ or std, so no fiber gating or Worker is a
prerequisite. The later of the fiber/thread proposals handles their
interaction. ThreadRuntime and thread entry grant no implicit roots.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.

### 2026-12-01, storage and owner-lifetime review

Added the worker-lifetime condition to the job-contract acceptance cases.

### 2026-12-02, scope and library simplification review

Separated base native-thread jobs, optional local-scheduler entries, and the
later movable-fiber extension. Kept explicit fiber registration gating as
an admission requirement instead of equating absence of Worker with safety.

### 2026-12-02, first-slice review

Adopted the one-method interface as a recommendation, with proof-carrying
results and existing closure rules. Removed mandatory Worker/post, join
failure, and fiber gating; recorded join/storage policies as API choices.
No owner decision is recorded.
