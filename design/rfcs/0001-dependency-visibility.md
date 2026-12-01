# RFC 0001: Public and private package dependencies

- **Status:** proposed
- **Issue:** issues/dependency-visibility.md
- **Supersedes:** none

## Summary

A dependency is private unless its declaration permits public exposure.
The package checker rejects an external identity in a public interface
unless a chain of public dependency edges reaches its resolved package.
The interface includes contracts, models and interface implementations,
as well as runtime types. Compiler-only layout and implementation metadata
can still depend on private packages.

Accepting this RFC would adopt the six proposed rules in
[chapter 17](../../spec/17-dependency-visibility.md). It would not implement
package resolution, settle the whole manifest format, change the core's
proof rules, or promise a measured compilation speedup. Existing rules and
decided source examples are unchanged. All package cases below are paper
examples; the repository checker parses their source and validates their
structure, but does not execute the proposed package verdicts.

## Motivation

An HTTP library uses a URL package and a parser package. Its public
operations take `url::Url`; parsing is an implementation choice. Today
the module specification has no way to express this intended distinction.

Illustrative dependency entries, using TOML notation:

```toml
[dependencies]
url = { path = "../url", public = true }
parser = { path = "../parser" } # private by default
```

```proverb
import url;
pub fn normalize(value: url::Url) -> url::Url { value }
```

The declaration is allowed with the public edge to `url`, and rejected
with that edge private. An internal call to `parser::parse` is allowed
with a private dependency. Returning `parser::Error` publicly would require
the author to expose the parser package or define an HTTP-owned error.

This makes dependency coupling an explicit, reviewable choice. A public
type, contract or model should not silently grow a dependency because an
implementation happens to use it.

## Design

### Input and manifest boundary

The package checker consumes a resolved dependency graph. Each node has
a package identity, public declaration summary and separate representation
metadata. Each direct edge carries `public: bool`, defaulting to false.
Only Boolean values are valid. `std` is an implicit public dependency,
preserving `mod.std` and the prelude.

The examples use virtual `proverb.toml` files with `[package] name` and
local `[dependencies]` entries containing `path` and optional `public`.
That notation specifies each fixture's graph without downloading packages.
This RFC settles the visibility field's meaning and default, not the
manifest's filename, complete grammar, registry/version syntax or resolver.
Those remain in [manifest and package signatures](../../issues/undesigned-areas.md).
A first checker can operate on a supplied resolved graph; end-to-end CLI
integration waits for the manifest decision.

### Exposure is a property of resolved identities

For package P, start with P and `std`. Follow P's public edges and then
public edges from every reached node. The resulting set is P's public
dependency closure. A private edge does not authorize exposure. An identity
reachable by another all-public path is already authorized, even if P also
has a private direct edge to it. Diagnostics show the authorizing or
missing path; the spelling used to reach a declaration does not matter.

The checker traverses every public declaration, including unused public
items. It checks the declaring package identity of each external symbol
in the semantic public surface. Each identity must be in that closure.
The closure is transitive: a dependency cannot hide its own exposed
dependency. It is computed over resolved identities, not package names.
Two independently resolved versions of a package remain distinct.

### The semantic public surface

Start with unrestricted `pub` items and the client-visible declarations
of their types. Follow:

- parameter and result types, public fields, aliases, generic bounds,
  associated types and their bounds;
- `needs`, `gives`, public logical signatures, public model types and
  published laws, including external predicates and permission types;
- interface implementations available to clients of a public type,
  including the interface identity, associated types, method contracts
  and laws. A derived implementation is checked in the same way;
- externally named types required by a published C signature or the
  complete C layouts that its header must expose.

Traversal is by declaration identity, with a visited set, so recursive
types or mutually referring logical declarations do not cause recursion
without end. A transparent alias does not hide the identity it denotes.
An exposed foreign interface implementation is a dependency even if no
function signature explicitly writes the interface name.

An ordinary runtime body's calls and a proof body's helper lemmas are not
part of this surface. A public contract stated in P's vocabulary may be
proved using a private dependency. Checking or replaying that proof may
still require the dependency's checked artifact; that is not a grant of
source-level access to clients.

Logical function bodies remain opaque outside their file, as required by
`logic.fn.opaque`. The checker traverses their declared signatures and
published laws, not calls hidden in their bodies. Privacy of a runtime
field does not hide an external model type that the public `Model`
implementation exposes, or an external predicate named in a public law.
Using a private helper inside the model function's body alone does not
expose it. Checked bodies remain implementation and proof-replay metadata.
This RFC does not introduce transparent logical definitions.

### Private representation

```proverb
import storage;
pub struct Cache { entries: storage::Table }
```

The private field alone does not expose `storage`. The field's structural
model has the same privacy as the field (`types.logical.model.visibility`).
Clients may hold a whole `Cache` or its whole model without naming the
field. The compiler still needs the layout, and public class properties
such as `Copy` or `Discard` must still be recorded in Cache's interface.
Changing those properties can invalidate callers even when `storage`
remains private.

A field made `pub`, an accessor returning `storage::Table`, an exported
model alias to a storage type, or an exposed storage interface implementation
crosses the boundary and requires a public path. For `pub extern` layouts,
private fields can also expose dependency type names in C: source-field
privacy cannot suppress the ABI exposure required by `trust.abi.type.export`.

### Source names and type identity

Public visibility does not insert names into another package's source
namespace. A source path into another package needs a direct declared
dependency, except for the existing implicit `std`. Both private and public
direct dependencies permit ordinary imports of that package's public items.
No dependency flag makes another package's private items visible.

A caller can receive an inferred external type through a dependency's
public signature without spelling its package name. To spell that package's
path itself, the caller declares a direct dependency. There are still no
re-exports and each item retains its declaring path (`mod.vis.local`).

Metadata carries the resolved package identity through this process. A
caller directly depending on `url` v2 cannot pass its `Url` to a signature
requiring the `Url` from v1 merely because the packages share a name.
Visibility neither unifies versions nor changes feature resolution. A
resolver can reject incompatible graphs earlier; this rule forbids
silently treating different resolved identities as equal if they coexist.

### Diagnostics and compilation

An exposure error points to the exported declaration, the external type,
predicate or interface, and the private edge in the manifest/graph. It
shows a short path such as `http::Request -> model -> parser::Tree` and
suggests declaring a public dependency or exposing an HTTP-owned interface.
It reports one cause rather than every downstream consequence. Error codes
and rendered diagnostic tests belong to the implementation PR.

Visibility protects an interface boundary; it does not remove build,
link, proof-replay or release-specialization dependencies. If a private
dependency changes but the public semantic summary stays equal, caller
type/proof checking may be reused. If layout changes, callers storing the
type by value may need code generation. If a public contract, class,
logical signature, model type or published law changes, affected callers need
rechecking. If a specialized body changes, affected code must be regenerated.
These remain separate cache keys. No speedup is claimed without measurement.

## Rules

The fixtures use the same graph on each side of a boundary wherever
possible, changing only an edge flag, a declaration's exposure or the
resolved identity. See the cases themselves for complete virtual trees.

| Rule | Examples |
|---|---|
| `mod.dependency.visibility` | `litmus-packages/dependency-visibility/default-private.accept.json`, `litmus-packages/dependency-visibility/default-private-result.reject.json`, `litmus-packages/dependency-visibility/non-boolean.reject.json` |
| `mod.dependency.exposure` | `litmus-packages/dependency-visibility/public-result.accept.json`, `litmus-packages/dependency-visibility/private-result.reject.json`, `litmus-packages/dependency-visibility/transitive-public.accept.json`, `litmus-packages/dependency-visibility/transitive-private.reject.json`, `litmus-packages/dependency-visibility/public-interface.accept.json`, `litmus-packages/dependency-visibility/private-interface.reject.json` |
| `mod.dependency.logical` | `litmus-packages/dependency-visibility/public-contract.accept.json`, `litmus-packages/dependency-visibility/private-contract.reject.json`, `litmus-packages/dependency-visibility/private-proof.accept.json`, `litmus-packages/dependency-visibility/public-model.accept.json`, `litmus-packages/dependency-visibility/private-model.reject.json` |
| `mod.dependency.representation` | `litmus-packages/dependency-visibility/private-storage.accept.json`, `litmus-packages/dependency-visibility/public-field.reject.json`, `litmus-packages/dependency-visibility/public-abi.accept.json`, `litmus-packages/dependency-visibility/private-abi.reject.json` |
| `mod.dependency.import` | `litmus-packages/dependency-visibility/direct-import.accept.json`, `litmus-packages/dependency-visibility/transitive-import.reject.json`, `litmus-packages/dependency-visibility/inferred-result.accept.json` |
| `mod.dependency.identity` | `litmus-packages/dependency-visibility/same-identity.accept.json`, `litmus-packages/dependency-visibility/distinct-identities.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Public exposure includes bounds, aliases, associated types, derived and explicit interface implementations. Nominal identity remains tied to the resolved package. No new coercion or blanket impl. |
| Contracts, logic and proofs | Public logical signatures, permission types, model types and published laws participate. Logic bodies keep their existing file opacity; proof replay still tracks their dependencies. |
| Ownership and permissions | No new authority is created. A permission's visibility is distinct from possession of its value. Storage is checked through existing class and model rules. |
| Erasure and runtime behavior | No runtime operation, representation change or permission erasure change. This is a declaration/graph admission check. |
| Modules, compilation and caching | Adds a checked author declaration to resolved dependency edges. Imports remain explicit. Semantic, layout and implementation dependencies stay distinct. |
| C interoperability | The generated public header is an additional exposure surface. A private source field may expose a foreign dependency's type name through its required C layout. No ABI eligibility is widened. |
| Diagnostics | Explain the exposure path and the private edge, including logical exposure; unsupported package support is not a successful rejection test. |
| Trust model and Lean model | Adds no axiom or trusted declaration. Exposure classification must not delete dependencies required for proof validation. No core statement rule changes; a pure graph/reference model and differential tests should precede a fast package checker. |

## Alternatives

- **Infer public dependencies without a declaration.** Less manifest text,
  but an accidental API leak silently becomes a compatibility commitment.
  The proposed checker infers the actual exposure and compares it with
  explicit permission to expose it.
- **Public by default.** Easier migration for a large existing ecosystem,
  but loses the early warning. Proverb has no settled manifest to migrate.
- **Every dependency in compilation metadata is public.** Simple to
  classify, but private field storage, helper proofs and release bodies
  would defeat abstraction. Keep compiler dependency metadata separately.
- **Check only runtime function signatures.** Misses models, contracts,
  interfaces, public aliases and foreign headers. It is insufficient for
  a language whose public API carries proofs.
- **Expose transitive names automatically.** Convenient but makes source
  name lookup change when another package changes its manifest. Keep
  direct dependencies explicit while loading transitive type metadata.
- **Tie visibility to version unification now.** Makes the initial rule
  depend on an undesigned resolver. Preserve identities and defer policy.

## Prior art

[Rust RFC 3516](https://rust-lang.github.io/rfcs/3516-public-private-dependencies.html)
adds public/private dependency declarations to detect accidental API
exposure and improve compatibility tooling. It supersedes RFC 1977 and
defers resolver changes. [Cargo's current experimental implementation](https://doc.rust-lang.org/cargo/reference/unstable.html#public-dependency)
uses a Boolean `public` field with a private default. Proverb adopts that
intent, extends the public surface to its logical API, and preserves its
own declaration-based checking and lack of re-exports. This is not a claim
that Rust's proposed lint is complete or stabilized.

## Unresolved questions

The owner decisions and recommendations are in
[dependency-visibility](../../issues/dependency-visibility.md): adopt the
private default and public closure, include the logical and C surfaces,
keep explicit source imports, and separate representation dependencies.
Acceptance settles those recommendations, not the broader manifest or
resolver design in [undesigned-areas](../../issues/undesigned-areas.md).

Implementation order after acceptance:

1. Define normalized package identities, graph edges and semantic exposure
   summaries. Build a small reference checker over them and turn these
   virtual cases into graph tests, including cycles, shared public paths,
   transparent aliases and recursive declarations. These are language
   checking tests, not a new runtime primitive.
2. Implement the package exposure checker and diagnostic traces; mutation
   tests remove each traversal edge kind and must catch the loss. Verify
   that public flags never widen access to private declarations.
3. Once the manifest/identity format is decided, materialize and run the
   package cases through the CLI. Keep unsupported distinct from failure.
4. Add cache-invalidation tests for private body changes, private layout
   changes, public models/contracts and release specialization. Measure
   same-machine incremental builds before making performance claims.
