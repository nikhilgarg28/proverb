# Language changes for compile time

- **Kind:** decision
- **Status:** open
- **Blocks:** resolving imports per module without whole-package rounds; sharing checked items between configurations; the module spec RFC's treatment of imports
- **Rules:** `mod.use.glob`, `mod.use.forms`, `mod.names.lookup`, `mod.names.collision`, `mod.vis.local`, `cfg.placement`

## Question

Adopt [RFC 0050](../design/rfcs/0050-compile-time-language.md)? It carries
the items of draft RFC 0014 that are still live.

### Name lookup

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| G1: glob imports | Remove `use path::*` everywhere: modules, enum variants, brace-list entries and `pub use`. Imports and re-exports are named | Keep: the import index is a fixpoint over the whole package, and every unqualified name depends on its absence from every globbed module |
| G2: exceptions | None. The prelude stays as it is: a fixed table of names (`mod.prelude`), which is a lookup and not a glob. Tests name or qualify what they use | A `use super::*` allowed in test modules, or a user-declared prelude module: each keeps the glob machinery alive for one case |
| G3: variants by name | `mod.use.forms` states that an enum is a path prefix for its variants, `use a::Color::{Red, Green};`. The compiler already resolves this; only `mod.use.glob` mentioned enums as an import source | Variants reachable only through the enum, `Color::Red` |
| G4: the error | One error at the `*`, which names the two repairs. When the path resolves, it lists the names this module uses that the target declares, as a `use` ready to paste, and those names get no separate "not found" errors | A plain syntax error at `*`, then one "not found" error per name |

### Configuration

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| C1′: gating in signatures | Nothing inside a signature is gated, directly or through `when`; configuration decides only whether a declaration exists | Keep: a signature differs per configuration and so does everything that depends on it |
| C1′a: literal and pattern fields | `cfg` no longer gates a field of a struct literal or of a pattern, since no declared field is gated. Match arms stay | Keep the positions: they can only produce a literal that is wrong in one configuration |
| C2: one public surface | Deferred | Shares signatures across targets and features; forbids feature-gated public API |

### Unused declarations

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| U1: unused imports | A warning, per import leaf; re-exports count as used; a requirement on the compiler's diagnostics, not a rule | An error: every recorded edge is used, but a build stops when code is commented out and test-only imports need a gate |
| U2: unused parameters, `needs` entries, locals | Warnings unless named with `_`; a requirement on the compiler's diagnostics, not a rule of the specification | Nothing: an unused `needs` entry costs every caller an obligation |
| U2a: named facts | A name given to a fact (`if h: c`, a loop's names, an operand name) is a local name and is warned about like one | Only `let` and pattern bindings |

## Log

### 2026-12-10, RFC 0050

Raised with RFC 0050. G1 was chosen by the owner on 2026-12-05 while going
through draft RFC 0014 (pull request #95, branch
`rfc-0014-compile-time-language`, never merged): that branch's
`issues/compile-time-language.md` records "The owner chose G1: glob imports
are removed, enum-variant globs included", and its entry of 2026-12-06
records "Tests without globs qualify names." RFC 0014 stated G1 in prose
only: it changed no rule and added no example. On 2026-12-10 the owner
asked for the decision to be found or an RFC written. G2 to G4 are new
with this RFC and await the owner.

### 2026-12-10, the rest of RFC 0014

The owner asked for RFC 0014's other live items to be added to RFC 0050
and updated for the language since. That branch's issue records, on
2026-12-06, "The owner chose C1′ and deferred C2, possibly for good" and
"the owner chose U1 (unused imports are errors) and U2 (warnings for
unused parameters, `needs` entries and locals unless named with `_`)".
C1′a and U2a are new with this RFC and await the owner. RFC 0014's proof
search items are not carried: the owner's decisions of 2026-12-09 and
2026-12-10 and RFC 0047 replaced them.

### 2026-12-10, the owner's review

The owner said G1 and U2 are clear and chose to make U1 a warning instead
of an error. The rule `mod.use.unused` and its examples are withdrawn from
the RFC; U1 is specified with U2 as a diagnostic. The owner asked what
C1′ changes from RFC 0014; the answer is the RFC's list under section 2
(gates supplied through `when`, literal and pattern fields, trait
members). C1′ and C1′a await the owner.

### 2026-12-10, C1′ approved

After reading the three changes to C1′ (gates supplied through `when`, no
`cfg` on a field of a struct literal or of a pattern, trait members), the
owner answered "Yep sounds good. Approved". C1′ and C1′a are chosen as the
RFC states them. The RFC's status is unchanged until the owner asks for
acceptance to be recorded.
