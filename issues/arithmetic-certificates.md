# The kernel checks arithmetic certificates

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-26, accepting RFC 0147 ([kernel-checks-arithmetic-certificates](../design/decisions/kernel-checks-arithmetic-certificates.md))
- **Blocks:** the build that makes `linear` write certificates
- **Rules:** `logic.hole.linear.certificate`

## Question

Should the kernel add up comparisons itself, from a certificate that `linear`
writes, as [RFC 0147](../design/rfcs/0147-arithmetic-certificates.md) says?

## Options

1. Yes, with a Lean proof of the rule and a comparison of both kernels (chosen).
2. Keep today's proofs. Nothing new is trusted, and arithmetic stays most of the
   time of a check.

## Log

### 2026-12-25, project thread "Redesign the term store for speed"

The owner chose option 1 on a decision card.

### 2026-12-26, the same thread

The owner accepted the text of RFC 0147 on a decision card, with about 230
trusted lines and the limit of 1,024 terms.
