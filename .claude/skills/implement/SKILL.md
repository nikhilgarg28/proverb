---
name: implement
description: Implement a task against accepted rules, in the Lean model and then the compiler.
---

# Implementing

1. Read the task issue and run `cargo xtask context` for each rule it cites.
2. If a rule, its record and a decided example disagree, or the rules do not answer something you need, stop that part and add a `decision` issue.
3. Model first: add the feature to `lean/` with litmus programs in the core and random programs that plant the mistakes the rule forbids. Weaken the new rule and see that a test notices. Remove the rule's line from `lean/Reference/rule-unbuilt.tsv` and bring the shared model or its note up to date (AGENTS.md, "The shared model keeps up").
4. Then the compiler. Elaboration must emit core that the core checker accepts; a rejection there is a bug in the compiler.
5. Diagnostics: follow `design/diagnostics.md`. Give each new error a code, a page in `diagnostics/` and a test of its rendered text.
6. Run `cargo xtask check`, `cargo xtask diff-core`, `cargo test --workspace` and the Lean suite. Report what each printed.
7. Do not change `spec/` or `design/` in the same pull request.
