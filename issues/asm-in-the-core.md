# Accept RFC 0140, asm code in the core?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0140 on a decision card, 2026-12-25
- **Blocks:** landing the core step of the build of RFCs 0121 and 0130
- **Rules:** `core.asm.syntax`, `core.asm.block`, `core.asm.code`, `core.asm.labels`, `core.asm.jump`, `core.asm.exact`, `core.asm.select`

## Question

[RFC 0140](../design/rfcs/0140-asm-code-in-the-core.md) writes down as rules three choices that the
owner made on decision cards on 2026-12-25. Are the rules the ones that were meant?

| Card | Answer |
|---|---|
| How should the core language write an asm block? | Two statements: start and end |
| Should reading a union in place tell what it holds, as matching an enum does? | Yes, same as an enum |
| How should the core language write the labels of asm code? | A group of joins |

Only the second changes what a source program means outside asm code: more programs that match a union
by `&` are accepted. The recommendation is to accept.

## Log

### 2026-12-25
Opened with the RFC. The options behind each card are in the RFC under "Alternatives".

A fresh reviewer compared the text with the Lean model. It found no unsound rule in the model, and 14
places where the text said less or more than the model does. Five of them let the text accept a wrong
program: an owned value could be lost at a label, a register could be taken over while a borrow still
described it, a jump could be called with no label, a function with no parameters that runs code counted
as erased, and nothing said when the payload of a matched union stops being usable. The text now says
what the model checks. 
A second reader checked the repairs against the model and the step that erases proofs. Nothing serious
was left. One repair was wrong, on what a write inside a matched payload ends, and five sentences were
less exact than the code. All are corrected. Both reviews were reading only.

The owner accepted the RFC on a decision card.
