# Glob imports

- **Kind:** decision
- **Status:** open
- **Blocks:** resolving imports per module without whole-package rounds; the module spec RFC's treatment of imports
- **Rules:** `mod.use.glob`, `mod.use.forms`, `mod.names.lookup`, `mod.names.collision`, `mod.vis.local`

## Question

Adopt [RFC 0050](../design/rfcs/0050-no-glob-imports.md), which removes
glob imports (`use path::*`) from the language?

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| G1: glob imports | Remove `use path::*` everywhere: modules, enum variants, brace-list entries and `pub use`. Imports and re-exports are named | Keep: the import index is a fixpoint over the whole package, and every unqualified name depends on its absence from every globbed module |
| G2: exceptions | None. The prelude stays as it is: a fixed table of names (`mod.prelude`), which is a lookup and not a glob. Tests name or qualify what they use | A `use super::*` allowed in test modules, or a user-declared prelude module: each keeps the glob machinery alive for one case |
| G3: variants by name | `mod.use.forms` states that an enum is a path prefix for its variants, `use a::Color::{Red, Green};`. The compiler already resolves this; only `mod.use.glob` mentioned enums as an import source | Variants reachable only through the enum, `Color::Red` |
| G4: the error | One error at the `*`, which names the two repairs. When the path resolves, it lists the names this module uses that the target declares, as a `use` ready to paste, and those names get no separate "not found" errors | A plain syntax error at `*`, then one "not found" error per name |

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
