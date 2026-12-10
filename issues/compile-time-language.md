# Language changes for compile time

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0050 on 2026-12-10, recorded below
- **Blocks:** resolving imports per module without whole-package rounds; sharing checked items between configurations; the module spec RFC's treatment of imports
- **Rules:** `mod.use.glob`, `mod.use.forms`, `mod.names.lookup`, `mod.names.collision`, `mod.vis.local`, `mod.names.pattern`, `cfg.placement`

## Question

Adopt [RFC 0050](../design/rfcs/0050-compile-time-language.md)? It carries
the items of draft RFC 0014 that are still live.

### Name lookup

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| G1: glob imports | Remove `use path::*` everywhere: modules, enum variants, brace-list entries and `pub use`. Imports and re-exports are named | Keep: the import index is a fixpoint over the whole package, and every unqualified name depends on its absence from every globbed module |
| G2: exceptions | None. The prelude stays as it is: a fixed table of names (`mod.prelude`), which is a lookup and not a glob. Tests name or qualify what they use | A `use super::*` allowed in test modules, or a user-declared prelude module: each keeps the glob machinery alive for one case |
| G3: variants by name | `mod.use.forms` states that an enum is a path prefix for its variants, `use a::Color::{Red, Green};`. The compiler already resolves this; only `mod.use.glob` mentioned enums as an import source | Variants reachable only through the enum, `Color::Red` |
| G5: variants in patterns | A warning for a bare pattern name that binds and is also the name of a variant of the scrutinee's enum. `mod.names.pattern` is unchanged ([pattern-names-always-bind](pattern-names-always-bind.md)) | Nothing: a variant missing from a named import list makes its arm a silent catch-all |
| G4: the error | One error at the `*`, reported by resolution, which names the two repairs. When the path resolves, it lists the names this module uses that the target declares, as a `use` ready to paste, and those names get no separate "not found" errors | A plain syntax error at `*`, then one "not found" error per name |

### Configuration

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| C1′: gating in signatures | Nothing inside a signature is gated, directly or through `when`; configuration decides only whether a declaration exists | Keep: a signature differs per configuration and so does everything that depends on it |
| C1′a: literal and pattern fields | Keep `cfg` on a field of a struct literal and of a pattern: they are expression positions, change no signature, and build a struct declared twice under opposite gates | Remove them (an earlier draft): then such a struct needs two gated constructor functions |
| C1′b: type elements | `cfg` does not gate an element of a tuple type, which would be a gated field under another spelling | Leave it: `type T = (u32, #[cfg(x)] u8);` varies a signature |
| C2: one public surface | Deferred | Shares signatures across targets and features; forbids feature-gated public API |

### Unused declarations

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| U1: unused imports | A warning, per import leaf; re-exports count as used; a requirement on the compiler's diagnostics, not a rule | An error: every recorded edge is used, but a build stops when code is commented out and test-only imports need a gate |
| U2: unused parameters, `needs` entries, locals | Warnings unless named with `_`; a use in the signature or contract counts; trait impl members are exempt; a requirement on the compiler's diagnostics, not a rule of the specification | Nothing: an unused `needs` entry costs every caller an obligation |
| W1: source warnings | Exit status unchanged, a build option to fail on warnings, stored with the item's result and reported again when it is reused, no attribute to allow one | Leave undefined until the build |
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

### 2026-12-10, adversarial review

A fresh session reviewed the RFC. The owner had chosen to record
acceptance after the review. What changed in answer to it:

- `named-for-glob.accept.json` re-exported a private module more widely
  and so broke `mod.vis.local`; the module is now public.
- C1′a is reversed. The draft removed `cfg` on a field of a struct literal
  and of a pattern "since the fields they name are present in every
  configuration". That is false for a struct declared twice under opposite
  gates, which the RFC itself recommends. The positions are kept. This
  differs from what the owner approved earlier today and awaits the owner.
- C1′'s claim is narrowed: a selected declaration has one text; what it
  refers to (a gated alias, an impl or class supplied through
  `cfg_attr`) can still differ and is seen by recorded lookups.
  `cfg.placement` now names type elements (C1′b) and use-tree entries,
  keeps the sentence on contract clauses, and drops positions the grammar
  never allowed.
- The glob error is reported by resolution, not the parser, and does not
  depend on whether the path resolves. The grammar keeps `*` with a note.
- `mod.use.forms` keeps the old rule's statement that type members are
  not imported, with `import-type-member.reject.json`.
- G5 is added: with named imports a variant missing from the list makes
  its arm a catch-all, so a warning is asked for.
  `pattern-names-always-bind` is carried to `main`.
- W1 is added: the project had no definition of a source warning.
- U1 no longer offers `#[cfg(test)]` automatically; U2 counts uses in the
  signature and contract and exempts trait impl members.
- In `import-index-without-rounds`, "as `mod.use` already says" refers to
  the sentence now in `mod.vis.local`, and its target is restated on a
  benchmark under `perf/` when built.

### 2026-12-10, accepted

Shown the four changes the review forced (C1′a reversed, C1′b, G5, W1),
the owner answered "sounds good, please proceed". RFC 0050 is accepted
with every recommendation in the tables above: G1 to G5, C1′, C1′a, C1′b,
U1 as a warning, U2, U2a and W1. C2 stays deferred. The build follows the
RFC's implementation sequence; `import-index-without-rounds` and
`configuration-in-every-key` are its tasks.
