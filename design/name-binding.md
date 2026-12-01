# Names, visibility and package ownership

- **Status:** accepted

## Decisions

The owner accepted N1-N16 in
[the decision record](../issues/resolution-choices.md). Types and values
resolve independently. Lookup chooses the nearest binding in the required
namespace and never retries an outer binding after a type error. Modules
share the type namespace; named-field struct construction uses it too.

Collisions are visibility-aware. Private helpers in separate files may
coexist, but widening one exposes a collision. Every dependency of an
exposed signature or contract is equally visible. Publishing logical
declarations leaves their bodies opaque. Ordinary methods default to
file-private; interface members inherit their interface's visibility.
Ordinary implementations stay within the defining package and gain no
private-field privilege.

Pattern lookup distinguishes constants and constructors from bindings.
Missing constructor payloads and static patterns are errors. Generic
parameters have whole-list scope but unique spellings; ordinary parameters
and dependent fields have earlier-only scope. Named block declarations
have whole-block scope, while local initializers see only earlier bindings.
Input contract names enter the body; output contract names do not create
body variables or establish the evidence they promise.

Imports bind only selected names, permit direct declaration imports and
per-entry aliases, and import all visible bindings of a name across
namespaces. Duplicate imports are errors even for identical declarations.
A package's declared name survives relocation of its checkout.

## Costs and alternatives

Separate namespaces let a named-field struct and a function share a name;
syntax and use context select the binding. Keeping all names together
would avoid such reuse but create additional collisions. Importing both
namespaces means an upstream addition can introduce a downstream import
collision. Explicit module qualification avoids unwanted unqualified names.

Whole-block declarations support forward references and mutual recursion
without changing execution order. Whole-list generic scope similarly
supports mutually referring bounds. Distinct spellings within a parameter
list keep those bounds readable even where separate namespaces could
disambiguate them.

The decisions add compile-time checks, not runtime flags or namespace
metadata. Source privacy is enforced in the frontend; the resolved core
does not reconstruct source modules or file visibility. Comparison with
independent Lean frontend implementations is testing, not a preservation
proof for the whole source-to-core translation. Omitted diagnostic codes
must not be counted as covered by a successful comparison.

## Packaging boundary

N16 decides explicit source names and errors for missing naming metadata
in normal package builds. The broader package-management design in
[PR #36](https://github.com/nikhilgarg28/proverb/pull/36) separately covers
identity, dependency aliases and `Proverb.toml`; its exact manifest schema
is still an owner decision in `issues/package-formats.md` on that branch.
This record does not invent a competing encoding, dependency resolver or
registry. Explicit in-memory frontend inputs retain their supplied names.
The distinction between normal package builds and the loose-source
compatibility mode in #36 must remain explicit when the changes combine.

## Rules

| Rule | Meaning |
|---|---|
| `mod.module` | Shared namespaces respect file privacy |
| `mod.names.collision` | Only co-visible same-namespace declarations conflict |
| `mod.package.name` | Manifest names survive checkout relocation |
| `mod.names.namespace` | Type and value namespaces are separate |
| `mod.names.lookup` | Nearest binding, without type-directed retry |
| `mod.names.module` | Modules and module aliases use the type namespace |
| `mod.names.struct` | Named-field construction uses the type namespace |
| `mod.names.block` | Named declarations have whole-block scope |
| `mod.names.binders` | One binding group has distinct names |
| `mod.names.pattern` | Bare patterns distinguish bindings and named patterns |
| `mod.vis.signature` | Exposed dependencies are equally visible |
| `mod.vis.method` | Ordinary methods default to file-private |
| `mod.vis.interface` | Interface members inherit visibility |
| `mod.import` | A path imports a module or declaration |
| `mod.import.forms` | Explicit selection and per-entry aliases |
| `mod.import.namespaces` | Imports bind every visible target namespace |
| `mod.import.clash` | Duplicate imports are errors, including identical targets |
| `mod.impl.package` | Ordinary implementations stay in the defining package |
| `values.local.scope` | Local bindings follow their initializer |
| `fn.param.scope` | Parameter types depend on earlier parameters |
| `fn.contract.scope` | Input evidence and output obligations have distinct scopes |
| `gen.param.scope` | Generic bounds see the whole generic list |
| `gen.interface.members` | Interface implementations supply declared members only |

## Implementation

The separate [implementation task](../issues/name-binding-implementation.md)
tracks Rust/Lean reconciliation, comparison coverage and validation. No
implementation is claimed by this design PR. New litmus examples are
decided expectations; current compiler snapshots can expose the gap until
the implementation PR follows.
