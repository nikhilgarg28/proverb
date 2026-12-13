# Should closed logical definitions be opaque in Core client conversion?

- **Kind:** decision
- **Status:** open
- **Blocks:** independently reusable proofs of clients of closed definitions
- **Rules:** `logic.unfold.checked`, `logic.unfold.dependencies`, `logic.unfold.signature`

## Question

Should a checked Core interface enforce the same body visibility that
source elaboration promises? The [RFC 0063 proposal](https://github.com/nikhilgarg28/proverb/blob/ac166942382cb99fd85757e46750bc897a54285e/design/rfcs/0063-search-visible-bodies.md#L33-L41) retains transparent kernel conversion.
A client can currently close the equation for a call of a closed function
by reflexivity. Filtering search candidates alone leaves the same path open
to an explicitly supplied term.

I recommend exporting the symbol and its public theorems. Check a one-step
equation where the body is visible. Let an authorized opening instantiate
that equation and record the dependency at that application. Do not
make the private equation a public axiom. Kernel computation on ordinary
data stays unchanged. The alternative is to check visibility only in
elaboration and include every transparent body used by conversion in the
client cache key. That approach needs a complete dependency trace.

Exercise both holes and written proofs. Editing a private body behind an
unchanged interface must preserve a closed client's result. An explicit
opening must invalidate the dependent application. An opening of one call
must leave calls in its body closed.

## Log

### 2026-12-13, PR #225

Raised during review of the accepted transparency policy and the pending
source unfolding restrictions. The source restriction is needed either way.
