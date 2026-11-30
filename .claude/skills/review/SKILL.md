---
name: review
description: Review a pull request adversarially.
---

# Reviewing

1. Establish the kind of the pull request and what authorizes it. A build change needs accepted rules; a design change needs the owner.
2. Run `cargo xtask pr-check --base origin/main` and read every expectation change it reports.
3. For each new rule: is it testable, and are there examples on both sides?
4. For each rejected example: is it rejected for the reason it cites and no other?
5. For each new test: can it fail? Weaken what it tests.
6. For each diagnostic: apply the checklist at the end of `design/diagnostics.md`.
7. For trust: does anything assume more than `design/TRUST.md` allows?
8. Report findings as comments. Anything outside the scope of the pull request becomes an issue for a pull request of its own.
