---
name: litmus
description: Write litmus examples for a rule, and probe the rule with adversarial variants.
---

# Writing litmus examples

1. Run `cargo xtask context <rule-id>` and read the rule and its existing examples.
2. State the one question the example asks. If you cannot say it in a sentence, split the example.
3. Write the smallest program that asks it. Put it in the topic directory with its neighbours: `litmus/<topic>/<name>.<outcome>.prvb`.
4. Write its neighbour on the other side of the line: an accepted program and a rejected one that differ in as little as possible.
5. For a rejected example, mark the line with `//~ error[Pnnnn]:`, and add `//~ if-run:` saying what running it anyway would do. Use the code of the stage that reports the error (`diagnostics/`); if none reports it yet, use a planned code, or add a planned page as `diagnostics/README.md` says. Then re-record `compiler/crates/testkit/tests/litmus_marks.txt` with `BLESS=1 cargo test -p proverb-testkit --test litmus_marks`.
6. Check it is rejected for one reason. Read it as the checker would: would it still be rejected with the cited rule removed? If yes, fix the program until the answer is no.
7. For an accepted example, add `//~ run:` lines only for results you have seen from a run. Do not write a result you worked out by hand.
8. If the specification does not settle the answer, name the file `.open.prvb`, add a `decision` issue, and cite it with `//~ issue:`.
9. Probe: try the variants a hostile reader would. Aliasing, early exits, loops, a second lifetime, the same thing behind a struct field. Each variant that the rule does not clearly answer is an open example.
10. Run `cargo xtask check`.
