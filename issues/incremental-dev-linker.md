# Incremental native development linking

- **Kind:** decision
- **Status:** open
- **Blocks:** per-target default enablement

## Question

When should each supported native development target enable automatic incremental linking by default? RFC 0012 recommends keeping the system default until native differential verification, independent relocation checks and edit-to-test measurements cover the target. Compare warm, clean and system paths on the same objects, including unsupported native inputs in the denominator. The implementation and verification experiment can proceed before that decision.

## Log

### 2026-12-06, RFC 0012

Recorded the authorized development architecture, verification milestones and evidence required for rollout.
