# A Corp's books account for every claim

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-24, choosing to remove the law (RFC 0116, PR #573)
- **Blocks:** the build that removes `books_drop` from `trait Corp`
- **Rules:** `corp.trait`

## Question

Accept [RFC 0116](../design/rfcs/0116-books-account-for-every-claim.md): the
law `books_drop` goes from RFC 0082's `trait Corp`, and the Heap's books say
that all of its live memory is claimed.

## Decisions

| | Question | Answer |
|---|---|---|
| B1 | Remove `books_drop`, so that no proof can lose what a heap cell holds, or keep it and allow such leaks | Remove it. Owner, 2026-12-24 00:47Z |

## Log

### 2026-12-23, project thread "Build arenas in std"
Found while the Heap's claims were changed to one per byte. A program of about
60 lines exchanges the claim to a full cell for a claim to nothing. The
question went to the owner on a decision card.

### 2026-12-24, project thread "Build arenas in std"
The owner chose to remove it. An adversarial review of the RFC then found that
the removal closes the leak for the Heap only: a program can still lose a
linear value through a Corp it writes itself. That is
[an issue of its own](a-corp-can-lose-a-linear-value.md).
