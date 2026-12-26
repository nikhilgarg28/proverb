# A Corp names the owner of each value it stores

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner accepted RFC 0118 on 2026-12-25 (PR #623)
- **Blocks:** nothing
- **Rules:** `corp.owns`, `corp.trait`

## Question

Accept [RFC 0118](../design/rfcs/0118-a-corp-says-who-owns-each-value.md)?
`trait Corp` gets `owns` and three laws, and a store of a value that may not be
lost asks that no other claim owns a part of the place. A program can then no
longer lose such a value through
[a Corp it writes itself](a-corp-can-lose-a-linear-value.md).

The owner chose this direction on 2026-12-24. Two things are new since then:

- **The laws differ.** The third law on the card was that two claims never own
  the same place. That is false for the Heap, which lends a cell in two halves,
  so the RFC's store asks for a claim that is alone instead.
- **There is a limit.** A place whose claim is shared can't hold a value that
  may not be lost. That rules out a `Mutex<Vec<u8>>` or a channel of `Box`es
  until a later RFC. std has no such type today.

## Options

- **Accept.** No linear value is lost on a normal exit, in std or in any other
  library that keeps books of its own. Lifting the limit later refuses no program
  that is accepted now.
- **Let only std write a Corp.** A small change without the limit for other
  libraries, because they can't keep books for their own memory at all. Shared
  places in std would still need an answer of their own.
- **Accept the loss.** Decision C3 would have to be weakened, and no type could
  rest its safety on its values being ended.

Recommendation: accept.

## Decisions

| | Question | Answer |
|---|---|---|
| O1 | Which rule stops a program's own Corp from losing a linear value | The Corp says who owns each value. Owner, 2026-12-24 05:31Z |
| O2 | Accept the laws in their final form, with the limit for shared places | Yes. Owner, 2026-12-25 06:57Z |

## Log

### 2026-12-24, project thread "Build arenas in std"
O1 was chosen on a decision card. The laws were then proved in the Lean model and
tried on std in a prototype, and a separate session reviewed the RFC.

### 2026-12-25, project thread "Build arenas in std"
Before deciding, the owner asked how a lock could hold a value that must be
ended. A trial in the Lean model relaxed the condition of a store, and nothing
was lost there either:
[shared-places-hold-values-that-must-be-ended](shared-places-hold-values-that-must-be-ended.md).
The owner then accepted the RFC.
