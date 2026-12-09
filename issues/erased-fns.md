# Erased functions in place of permission steps

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0023; stage C of [core-conformance-stages](core-conformance-stages.md), which lowers the deed rules
- **Rules:** `fn.erase`, `fn.erase.signature`, `fn.erase.body`, `fn.erase.call`, `fn.erase.generated`, `core.check.erase`, `logic.fn.kinds`, `logic.fn.step.results`, `logic.fn.step.calls`, `core.syntax.steps`, `core.check.step`, `core.check.enter.deed`

## Question

[RFC 0023](../design/rfcs/0023-erased-fns.md) replaces permission steps
with functions marked `#[attr(Erase)]`, which the compiler checks and whose
calls it removes. The owner chose the explicit marker over inferring
erasure (2026-12-09). Three choices remain.

| # | Question | Options | Recommended |
|---|---|---|---|
| E1 | How is the marker spelled? Blocks the parser and every declaration of the deed rules | `#[attr(Erase)]`, an attribute of the macros RFC's form, open to every package. Or a keyword, `erased fn` | `#[attr(Erase)]`: no new keyword, and the attribute table already exists in RFC 0018 |
| E2 | May an erased body recurse? Blocks nothing now; the deed rules and memory primitives do not recurse | No recursion: calls only to erased functions declared before. Or recursion with a measure, as `logic.fn.total` allows a logic fn, checked in the core by a decreasing proof at each recursive call | No recursion for now; a measure can be added by a later RFC when a library needs it |
| E3 | May a logic fn call an erased function? Blocks `logic.fn.kinds` | No: a term contains no action. Or yes, inside a proof only | No |

## What it blocks

Stage C of core conformance would otherwise lower the deed rules into the
core's `step`; with this RFC they are calls.

## Log

### 2026-12-09

Raised with RFC 0023. The owner asked whether permission steps could be
ordinary functions, then chose an explicit marker checked by a
conservative rule over erasure inferred from a body.
