# A Corp's books account for every claim

- **Kind:** decision
- **Status:** open
- **Blocks:** the build that removes `books_drop` from `trait Corp`
- **Rules:** `corp.trait`

## Question

Accept [RFC 0116](../design/rfcs/0116-books-account-for-every-claim.md): the
law `books_drop` goes from RFC 0082's `trait Corp`, and the Heap's books say
that all of its live memory is claimed.

## Decisions

| | Question | Answer |
|---|---|---|
| B1 | Remove `books_drop`, so that no proof can lose what a heap cell holds, or keep it and allow such leaks | open; the agent recommends to remove it |

## Log

### 2026-12-23, project thread "Build arenas in std"
Found while the Heap's claims were changed to one per byte. A program of about
60 lines exchanges the claim to a full cell for a claim to nothing. The
question went to the owner on a decision card.
