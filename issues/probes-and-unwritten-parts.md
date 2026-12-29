# Probes, `...` for proofs, and `todo!()`

- **Kind:** decision
- **Status:** open
- **Blocks:** replacing the disabled proof templates in the examples
- **Rules:** `mod.spec.hole`, `mod.spec.hole.fill`, `test.probe`, `test.probe.closed`, `ops.todo`, `syntax.lex.tokens`, `syntax.expr`, `syntax.attr`, `builtin.syntax`, `syntax.expr.builtin`, `mod.spec.items`, `mod.spec.final`, `mod.spec.restate`, `mod.spec.complete`, `logic.prove`, `ops.by`, `cfg.placement`, `cfg.helpers`

## Question

Shall [RFC 0194](../design/rfcs/0194-probes-and-unwritten-parts.md) be accepted? The owner chose the three forms, their
names, and that `...` stands only for proofs for now. These choices are left:

| Choice | Recommendation | Alternative |
|---|---|---|
| P1. How the implementation fills a hole | It writes the whole function again, and the compiler allows no other difference | It writes only the proofs, which needs a way to name each hole |
| P2. Where a hole may stand | In any function body of a spec that runs or gives a proof, after `by`, as a proof argument or as a `#` entry | Only after `prove!(P) by`, and only in a probe |
| P3. A probe with no hole | Written once, in the spec | Copied into the implementation as well |
| P4. `todo!()` | Needs no permission, warns, and a release build refuses it | Needs `&Abort`, and a release build accepts it |
| P5. RFC 0190 (PR 1000) and its build (PR 1001) | Closed in favor of this RFC; the tests of PR 1001 carry over | Kept, with this RFC as a change to it |
| P6. A claim that uses a logic function without a body in the spec, which the implementation could define as `true` | Allowed, as in contracts today; the RFC says what such a probe does not show | A warning at each such name, which hidden representations would set off too |
| P7. A proof that needs a state or fact from between two calls | The spec names it with a `let` | `...` as a statement, where the implementation may add logical `let`s |

## Log

### 2026-12-29, the owner, in a project thread

The three forms go into one RFC, without a convention for laws. `...` is restricted to proofs and proof strategies for now.
Earlier the same day: the proposal for `todo!()` is good, and the name is probe if audit is taken.
