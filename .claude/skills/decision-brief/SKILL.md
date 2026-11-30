---
name: decision-brief
description: Prepare the owner's open decisions.
---

# Preparing a decision brief

1. Run `cargo xtask questions` and start from `QUESTIONS.md`: the open `decision` issues, most blocking first, then soundness problems and design work.
2. For each: the question in one sentence, what it blocks, the options with what each costs, a recommendation, and the example that shows the difference.
3. Keep each to what fits on a screen. Link the issue for the rest.
4. After the owner decides, record the decision in the log of the issue with the date and where it was made, and close it with `- **Closed by:**`.
