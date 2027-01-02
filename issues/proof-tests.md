# Check a client program copied from a module spec

- **Kind:** decision
- **Status:** open
- **Blocks:** replacing the disabled proof templates in the examples with checked items
- **Rules:** `syntax.attr`, `cfg.helpers`, `cfg.selection`, `mod.spec.items`, `mod.spec.final`, `mod.spec.closed`, `mod.spec.restate`, `mod.spec.complete`, `mod.spec.proof-test`, `mod.spec.proof-test.copy`, `mod.spec.proof-test.scope`, `mod.spec.proof-test.check`

## Question

Adopt [RFC 0190](../design/rfcs/0190-proof-tests.md)? RFC 0051 makes
a function with a body in the spec final. The proposal adds a narrow
exception that lets an author review calls and goals independently of
the proof steps that connect them.

| Choice | Recommendation | Alternative |
|---|---|---|
| T1. Opt in | `#[proof_test]` on private free functions in both blocks. Allow ordinary arguments, generics, control flow and `needs`. Select enclosing modules only. | Reinterpret every `by { todo }` in an existing body, including a use of a local named `todo`. |
| T2. Protect the program | Require a complete copy with identical syntax outside designated proof blocks, ignoring ordinary comments and spacing. Even a zero-hole test has a copy. | Generate a proof function for each claim, or compare just the signatures. |
| T3. Protect meanings | Apply spec closure to the protected program, including inferred selections, and signature rules for opening definitions. Let replacements use private proof helpers. | Allow hidden implementation declarations to determine the meaning of a protected call as in an ordinary complete function body. |
| T4. Expose facts | Check the finished function with ordinary proof rules. No caller can invoke it or import its conclusions. Keep public laws as explicit logic functions. | Export statements of an arbitrary program as new theorems. |
| T5. Check cost | Compare once and check one completed body per selected configuration. Keep mutation experiments outside normal checks. | Require the compiler to generate and check variations on every build. |

These choices would authorize the specific rules and examples in the
proposal. They leave automatic generation of mutations and new public
theorem syntax for separate work.

## Log

### 2026-12-29, examples in PR #952

The [scenario runner](https://github.com/nikhilgarg28/proverb/blob/944ebe65e/examples/check_scenarios.py)
compares ten functions with eleven proof replacements. It catches edits
to the skeleton. It cannot check name resolution or prevent dropping the
runner. An [outside tree client](https://github.com/nikhilgarg28/proverb/blob/944ebe65e/examples/bplus/DIARY.md#the-first-eligible-keys)
also catches a weakened public guarantee that leaves the library valid.
