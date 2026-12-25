# Accept RFC 0140, asm code in the core?

- **Kind:** decision
- **Status:** open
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
