# `put` into a field checks a type that is not yet fixed

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C6 decision in the core-semantics review on 2026-12-01
- **Rules:** `core.check.put`

## Question

`put` into a field checks a type that is not yet fixed.
`core.check.put` requires the permission's type to equal the place's type.
For a field, that type mentions sibling fields, which may be unset or may
change before `pack`, and `pack` checks the equality again. The model
checks a field only at `pack`, and a local of permission type at `put`.
The rule should say which is meant.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 2).

## Decision

Check a permission field's compatibility with its sibling-dependent
declared type at `pack`, when the struct is complete. A `put` into a
standalone permission local still checks its type immediately.

For a field, `put` still requires an empty destination and transfers
ownership exactly once. While the struct is open, retain the stored
permission's actual type and do not assume the struct's dependent
invariant. A whole-struct use requires packing successfully, so temporary
inconsistency cannot escape as a well-formed whole value. This permits
staged construction and updates without imposing an artificial order on
the initialization of dependent fields. All these checks are static.

The specification, model, checkers and tests will be reconciled at the
end of the section in
[core-semantics-reconciliation](core-semantics-reconciliation.md).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, owner, core-semantics review (C6)

The owner accepted deferring dependent permission-field compatibility to
`pack`, with immediate checking for standalone permission locals and
actual-type tracking while a struct is open. Record only now;
implementation and validation remain deferred to the section's end.
