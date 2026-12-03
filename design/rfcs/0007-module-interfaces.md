# RFC 0007: Inline module interfaces and checked implementations

- **Status:** proposed
- **Issue:** issues/module-interfaces.md
- **Supersedes:** none

## Summary

Add `interface mod name { ... }` and `impl mod name { ... }`: one reviewed
module interface and at most one selected implementation block. The interface
owns visibility, signatures, contracts, type properties and declared instances.
Implementations repeat full function signatures, including needs/gives, without
visibility modifiers. Deferred types/constants/associated items are checked
implementation obligations. Interface-provided definitions are fixed.

This is a separate proposal requested by the owner, based on proposed
[RFC 0006 / PR #57](https://github.com/nikhilgarg28/proverb/pull/57). Merge that
PR first; both PRs target main under repository policy. Scope::Needs / PR #58
is not a prerequisite. No parser, compiler, model, loader or ABI implementation
is included. The examples below and the fixtures are paper programs.

Acceptance authorizes these exact semantics, including the recommended narrow
boundaries listed in the decision issue; it does not authorize deferred module
polymorphism, new trust, arbitrary const evaluation or opaque nominal permission
syntax. The decision to write this RFC is not its formal acceptance.

## Motivation

A human can review a small stable contract while an agent improves the body:

```proverb
pub interface mod arithmetic {
    pub fn next(x: u32) -> (result: u32)
        needs(@(x < 100))
        gives(@(result === x + 1));
}

impl mod arithmetic {
    fn next(x: u32) -> (result: u32)
        needs(@(x < 100))
        gives(@(result === x + 1))
    {
        x + 1
    }
}
```

The duplication is intentional. The implementation is readable by itself, and
the compiler checks that its promised behavior has not drifted. Private helpers
and representations can change; a stronger caller requirement, new exported
method or extra trait instance requires an interface edit.

Other uses include independent client development before a body exists,
platform implementations selected by cfg, reference/optimized implementations,
auditing public proof and permission contracts, and tests against a stable API.
They use one selected implementation, not simultaneous module instances.

## Design

### Identity, inline placement and one implementation

Both blocks declare members of one ordinary module. Callers use `m::f` and
normal visibility. Pairing is by a simple module name in the same enclosing
logical module; ordering within that parent is not significant. Child pairing
also works across the parent's interface and implementation blocks.

There is one active interface and at most one active implementation block.
Every remaining obligation must be supplied by that block. A wholly defined
interface may omit the implementation block. Neither block can be reopened or
split into fragments. Normal private child modules can organize helpers.

Both forms are inline only. There is no `interface mod m;`, `impl mod m;`,
path attribute, file extension or provider-discovery syntax. An enclosing
ordinary module can use RFC 0006's normal file organization. There are no
generic modules, module values, cross-package providers or module inheritance.
The name `interface` is distinct from the type-polymorphic `trait` keyword.

### What goes in each block

| Declaration | Interface | Implementation |
|---|---|---|
| Runtime function or accessor | Complete signature/contract, optional fixed body | Body if deferred; exact repeated signature |
| Logic function, lemma or resource step | Complete signature, optional checked fixed body | Checked definition/proof if deferred |
| Concrete struct/enum/union | Complete fixed declaration, including private fields | No duplicate or extension |
| Opaque nominal runtime type | Kind, parameters, class/derive profile | Same-kind private representation |
| Abstract type member | Bounds and kind constraints; optional fixed equation | Type choice if deferred |
| Constant | Type; optional fixed initializer | Constant initializer if deferred |
| Static/static mut | Type, visibility, mutability; optional initializer | Checked initializer if deferred |
| Trait | Complete trait, laws, required associated items, method defaults | No replacement of trait declaration |
| Inherent members / trait instance | Heads, bounds, associated items, methods/laws | Reserved member completions |
| Import or reexport | Normal dependency and visibility rules | Private imports only at module boundary |
| Exposed child | Inline child interface or existing-module reexport | Matching child implementation |
| Private helper/test | May declare it if intentionally fixed or part of the reviewed internal contract | Additional private items and ordinary private children |

Expressions are allowed in types/indices, contracts, attributes, constant
initializers and permitted function bodies. The interface cannot execute loose
statements or startup actions. This does not broaden const.expr or logic.fn.
Fixed interface bodies may call helpers declared in that interface, but cannot
resolve an implementation-only helper. Extra implementation imports cannot
change what a reviewed name denotes; ordinary binding collisions are errors.

### Full signatures, visibility and fixed definitions

Completions repeat fn/logic fn/accessor kind, all parameters and bounds, modes,
result types/binders and needs/gives. Compare resolved declarations in the
interface view, permitting consistent binder renaming and transparent aliases.
Do not normalize through hidden implementation equalities or prove arbitrary
contract equivalence. Contract entry names exposed to explicit named calls
remain the interface names, even if a local implementation binder is renamed.

The implementation cannot add requirements or drop guarantees. It may prove
stronger local facts and use private helpers. Calls rely on declared contracts;
permission conservation, accessor restoration, linear cleanup and ordinary
logical termination still apply. Matching is not a substitute for body checking.

Completions carry no visibility modifier, even an identical or private one.
Interface visibility is authoritative. Additional direct implementation items
are private. Ordinary restricted helper visibility inside a private child is
allowed only within the implementation subtree, not as an export loophole.

Any body, type equation, concrete representation or initializer provided by the
interface is fixed. An identical duplicate is still an error. This includes
concrete trait-instance bodies. A trait declaration's method body remains an
overridable default under the existing trait rules; it is not a final concrete
instance. A declared concrete instance lists override signatures explicitly;
omitting a method selects its available default and cannot be reversed secretly
by the implementation. Required methods cannot be omitted from that declaration.

### Deferred type members, nominal representations and models

```proverb
pub interface mod codec {
    pub type Element;
    pub const WIDTH: usize;
    pub struct Buffer;
}
impl mod codec {
    type Element = u32;
    const WIDTH: usize = 64usize;
    struct Buffer { count: usize }
}
```

`Element` is an abstract type member, completed by a type choice. `Buffer` is a
nominal type, completed by its representation. They are deliberately different:
the first adds no nominal orphan/coherence ownership; the second owns a stable
nominal identity and must be completed by a struct, not an alias.

Outside ordinary clients cannot infer Element = u32 or WIDTH = 64. They can use
the declared symbols and published bounds/laws. Write an equation/initializer
in the interface to publish it. Two abstract members completed by u32 do not
imply distinct runtime types or a proof of type inequality. Sealing supplies no
new trait instance identity. A slot's trait bounds must be satisfied by existing
checked instances of its chosen type; do not define new impl heads on a slot.

Module type slots use existing associated-type logical parameters and bounds,
not general type-parameterized associated types. Ordinary slots require Discard;
the proposed RFC 0002 `?Discard` escape, if used, is the existing extension, not
an implicit linearity waiver. Logical function kind must be determined from
the interface: Logical alone may hide a permission, while Logical + Copy
excludes one. If a deferred slot could change pure-versus-resource classification,
reject that signature until its public constraints determine the kind. Do not
assume purity from an implementation that happens to choose Int.
The first nominal opaque forms are sized runtime
struct/enum/union declarations. Fully declared logical/permission wrappers and
associated permission slots remain usable. An opaque nominal logical/permission
kind marker is explicitly deferred, rather than inferring a public resource
classification from hidden fields.

Opaque nominal defaults remain move-only and Discard. Copy and !Discard are
declared with the existing class attributes. A Discard representation may hold
linear fields when its interface declares a checked Drop instance consuming
them, exactly as for ordinary types; !Discard and Drop remain incompatible. Derive requests in the interface
are obligations checked over the completed representation. No hidden automatic
Copy, comparison instance or public shape projection is inferred. A structural
ModelOf remains opaque to outside proofs. Public custom model equations and
instances belong in the interface and must be satisfied by the representation.

For an abstract logical predicate, the interface promises exactly its laws.
If valid(x) is merely declared, choosing an always-true definition may satisfy
a weak contract. Fix important semantic definitions or state sufficient laws
in the reviewed interface. The compiler does not infer the reviewer's intent.

### Associated constants and instance closure

```proverb
pub interface mod storage {
    pub trait Source {
        type Item;
        const WIDTH: usize;
        fn get(&self) -> Self::Item;
    }
    pub struct Reader;
    impl Source for Reader {
        type Item;                // Deliberately abstract to clients.
        const WIDTH: usize;       // Deliberately symbolic to clients.
        fn get(&self) -> Self::Item;
    }
}
impl mod storage {
    struct Reader { value: u32 }
    impl Source for Reader {
        type Item = u32;
        const WIDTH: usize = 4usize;
        fn get(&self) -> Self::Item { self.value }
    }
}
```

Traits gain plain-data associated constants, with ordinary constant-expression
restrictions, no parameters and no trait-level initializer defaults initially.
They do not select instances. Read a unique associated member as T::WIDTH, or
explicitly select it as <T as Trait<Args>>::WIDTH; a generic T needs the bound.
Ambiguous short reads fail, and neither spelling infers an instance from a
constant value or associated output. A required trait item is an obligation for its
future implementers; only the concrete Source-for-Reader declaration creates
this module's completion obligation. Fixed associated definitions in that
declaration are public equations; deferred ones remain abstract. A caller that
needs Item = u32 must get that equation from the interface.

An undeclared impl for Reader is rejected, whether Reader is opaque or concrete.
Moving the impl to another module or descendant of the same crate does not
escape this rule. An extra externally usable inherent method is likewise rejected. Private
inherent helper methods may be added inside the owning impl mod; their
visibility does not escape the module and its descendants. Imported
receiver types with an interface-owned trait also require declared instances.
A wholly private helper type can have its own instances; they remain subject
to global coherence and cannot expose the helper or additional public instances.

This is not a globally sealed-trait feature. A downstream crate can still
implement its own trait for an exported type when ordinary ownership rules
allow it. That instance belongs to the downstream module's declared surface.
The owning crate's interface cannot anticipate every future foreign trait.

Interface declarations reserve global instance entries; completions fill them,
not duplicate them. Overlap checks include required representation equalities
and private helper instances. Type aliases, hidden choices and associated
outputs cannot launder ownership or separate overlapping heads.

### Privacy, nested modules, cfg and tests

Descendant privacy stays. A child implementation may use parent-private data
and hidden type/constant equations, creating a tracked implementation dependency.
Its interface is checked without those hidden equations and may not leak them.
Logical unfolding stays restricted to the defining module; being a descendant
with private access does not make a logical definition unfoldable.

An exposed child is declared by an inline child interface and completed inside
the parent implementation. Additional ordinary private children, including
cfg(test) test modules, are allowed. Public reexports refer to declared
identities; they cannot turn an implementation-only helper into an export.

Cfg selects declarations before matching and completeness. Multiple textual
impl mod alternatives are allowed only when at most one is selected. Only the
selected program is proved; each artifact records its configuration. The same
whole-entity restrictions remain, including no cfg on individual trait members.
Module functions within impl mod remain module entities. No requirement to
prove cfg formulas equivalent in every possible build is introduced.

### Checking, artifacts and trust

There are three separate results:

1. A well-formed interface can provisionally check clients and record obligations.
2. A checked complete crate supplies every active definition, even unused exports,
   proves laws, checks representations and resolves coherence obligations.
3. A generated artifact additionally has concrete layout/constant/ABI data and
   any bodies required by linking, specialization and inlining.

Do not turn deferred lemmas into axioms or let a cycle of unfinished lemmas
justify itself. Existing logic termination/cycle rules apply. Runtime recursive
contracts retain ordinary semantics. Explicit trusted/foreign declarations still
need their existing admission rules and trust reporting; a semicolon adds none.

Source interface text and compiler metadata are different. A client can check a
function on [u8; codec::WIDTH] symbolically, but needs the completed width for
layout/code generation. Symbolic opacity is transitive: an ordinary constant
initialized from a deferred constant or size_of/align_of of an opaque type
retains those symbolic leaves when unfolded by a proof. Completed numeric values
used in artifacts cannot leak back through constant folding. Ordinary symbolic
algebra and facts established by a runtime comparison remain available; hidden
values cannot justify skipping semantic checking of a branch. A private field
or hidden constant change can invalidate
that code without changing the public proof contract. Ancestor-private users,
logical unfolding, release specialization and inlining also record the actual
dependencies. No stable ABI, fixed object-file boundary, or universal no-rebuild
promise is made. By-value C export cannot obtain a public layout merely from
an opaque declaration; use the existing supported concrete C boundary.

No runtime interface dispatch, dynamic lookup, representation wrapper or runtime
ownership flag is implied. Abstract members lower with checked witnesses to the
selected representation. Independent validation of this abstraction and its
proof transport is an implementation prerequisite, not an unchecked erasure
shortcut. Private dependency exposure still includes public models, equations,
contracts and instance heads; private representation metadata cannot become a
source-level import permission.

## Rules

All new rules are staged in spec/21-module-interfaces.md. The existing-rule
patches make its scoped exceptions explicit in chapters 3, 7 and 16. Other
module/ownership/constant/trait rules are inherited, not silently replaced.
Each listed rule has an acceptance and rejection case. Fixtures deliberately
use the pending-syntax mechanism; no verdict has been executed by a compiler.

| Rule | Examples |
|---|---|
| `iface.declaration` | `litmus-packages/module-interfaces/declaration.accept.json`, `litmus-packages/module-interfaces/declaration.reject.json` |
| `mod.module` | `litmus-packages/module-interfaces/declaration.accept.json`, `litmus-packages/module-interfaces/declaration.reject.json` |
| `mod.names.collision` | `litmus-packages/module-interfaces/declaration.accept.json`, `litmus-packages/module-interfaces/declaration.reject.json` |
| `iface.single` | `litmus-packages/module-interfaces/single-block.accept.json`, `litmus-packages/module-interfaces/single-block.reject.json` |
| `iface.inline` | `litmus-packages/module-interfaces/inline-only.accept.json`, `litmus-packages/module-interfaces/inline-only.reject.json` |
| `iface.contents` | `litmus-packages/module-interfaces/contents.accept.json`, `litmus-packages/module-interfaces/contents.reject.json` |
| `iface.names` | `litmus-packages/module-interfaces/header-resolution.accept.json`, `litmus-packages/module-interfaces/header-resolution.reject.json` |
| `iface.visibility` | `litmus-packages/module-interfaces/visibility.accept.json`, `litmus-packages/module-interfaces/visibility.reject.json` |
| `iface.private` | `litmus-packages/module-interfaces/private-helper.accept.json`, `litmus-packages/module-interfaces/private-helper.reject.json`, `litmus-packages/module-interfaces/private-method.accept.json`, `litmus-packages/module-interfaces/private-method.reject.json` |
| `iface.signature` | `litmus-packages/module-interfaces/signature.accept.json`, `litmus-packages/module-interfaces/signature.reject.json`, `litmus-packages/module-interfaces/needs.accept.json`, `litmus-packages/module-interfaces/needs.reject.json`, `litmus-packages/module-interfaces/sealed-signature.accept.json`, `litmus-packages/module-interfaces/sealed-signature.reject.json`, `litmus-packages/module-interfaces/permission-mode.accept.json`, `litmus-packages/module-interfaces/permission-mode.reject.json` |
| `iface.fixed` | `litmus-packages/module-interfaces/fixed-body.accept.json`, `litmus-packages/module-interfaces/fixed-body.reject.json`, `litmus-packages/module-interfaces/fixed-constant.accept.json`, `litmus-packages/module-interfaces/fixed-constant.reject.json`, `litmus-packages/module-interfaces/instance-fixed-body.accept.json`, `litmus-packages/module-interfaces/instance-fixed-body.reject.json` |
| `iface.body` | `litmus-packages/module-interfaces/checked-body.accept.json`, `litmus-packages/module-interfaces/checked-body.reject.json`, `litmus-packages/module-interfaces/linear-cleanup.accept.json`, `litmus-packages/module-interfaces/linear-cleanup.reject.json` |
| `iface.type.member` | `litmus-packages/module-interfaces/type-member.accept.json`, `litmus-packages/module-interfaces/type-member.reject.json` |
| `iface.type.abstract` | `litmus-packages/module-interfaces/type-equality.accept.json`, `litmus-packages/module-interfaces/type-equality.reject.json`, `litmus-packages/module-interfaces/associated-equality.accept.json`, `litmus-packages/module-interfaces/associated-equality.reject.json` |
| `mod.declaration.complete` | `litmus-packages/module-interfaces/type-equality.accept.json`, `litmus-packages/module-interfaces/type-equality.reject.json` |
| `iface.type.nominal` | `litmus-packages/module-interfaces/nominal.accept.json`, `litmus-packages/module-interfaces/nominal.reject.json` |
| `iface.type.concrete` | `litmus-packages/module-interfaces/concrete-type.accept.json`, `litmus-packages/module-interfaces/concrete-type.reject.json` |
| `iface.type.classes` | `litmus-packages/module-interfaces/class-profile.accept.json`, `litmus-packages/module-interfaces/class-profile.reject.json`, `litmus-packages/module-interfaces/no-copy-leak.accept.json`, `litmus-packages/module-interfaces/no-copy-leak.reject.json`, `litmus-packages/module-interfaces/linear-cleanup.accept.json`, `litmus-packages/module-interfaces/linear-cleanup.reject.json`, `litmus-packages/module-interfaces/drop-discharge.accept.json`, `litmus-packages/module-interfaces/drop-discharge.reject.json` |
| `iface.type.model` | `litmus-packages/module-interfaces/model-opacity.accept.json`, `litmus-packages/module-interfaces/model-opacity.reject.json` |
| `iface.constant` | `litmus-packages/module-interfaces/constant-definition.accept.json`, `litmus-packages/module-interfaces/constant-definition.reject.json` |
| `const.item` | `litmus-packages/module-interfaces/constant-definition.accept.json`, `litmus-packages/module-interfaces/constant-definition.reject.json` |
| `iface.constant.abstract` | `litmus-packages/module-interfaces/constant-opacity.accept.json`, `litmus-packages/module-interfaces/constant-opacity.reject.json`, `litmus-packages/module-interfaces/associated-value.accept.json`, `litmus-packages/module-interfaces/associated-value.reject.json`, `litmus-packages/module-interfaces/constant-alias-opacity.accept.json`, `litmus-packages/module-interfaces/constant-alias-opacity.reject.json`, `litmus-packages/module-interfaces/layout-constant-opacity.accept.json`, `litmus-packages/module-interfaces/layout-constant-opacity.reject.json` |
| `const.use` | `litmus-packages/module-interfaces/constant-opacity.accept.json`, `litmus-packages/module-interfaces/constant-opacity.reject.json`, `litmus-packages/module-interfaces/constant-alias-opacity.accept.json`, `litmus-packages/module-interfaces/constant-alias-opacity.reject.json` |
| `iface.associated` | `litmus-packages/module-interfaces/associated-constant.accept.json`, `litmus-packages/module-interfaces/associated-constant.reject.json`, `litmus-packages/module-interfaces/associated-type.accept.json`, `litmus-packages/module-interfaces/associated-type.reject.json`, `litmus-packages/module-interfaces/associated-equality.accept.json`, `litmus-packages/module-interfaces/associated-equality.reject.json`, `litmus-packages/module-interfaces/associated-value.accept.json`, `litmus-packages/module-interfaces/associated-value.reject.json`, `litmus-packages/module-interfaces/trait-requirement.accept.json`, `litmus-packages/module-interfaces/trait-requirement.reject.json` |
| `gen.trait` | `litmus-packages/module-interfaces/associated-constant.accept.json`, `litmus-packages/module-interfaces/associated-constant.reject.json` |
| `gen.trait.members` | `litmus-packages/module-interfaces/associated-constant.accept.json`, `litmus-packages/module-interfaces/associated-constant.reject.json` |
| `mod.vis.trait` | `litmus-packages/module-interfaces/associated-constant.accept.json`, `litmus-packages/module-interfaces/associated-constant.reject.json` |
| `iface.defaults` | `litmus-packages/module-interfaces/trait-default.accept.json`, `litmus-packages/module-interfaces/trait-default.reject.json`, `litmus-packages/module-interfaces/default-selection.accept.json`, `litmus-packages/module-interfaces/default-selection.reject.json` |
| `iface.instance` | `litmus-packages/module-interfaces/trait-instance.accept.json`, `litmus-packages/module-interfaces/trait-instance.reject.json`, `litmus-packages/module-interfaces/outside-extension.accept.json`, `litmus-packages/module-interfaces/outside-extension.reject.json`, `litmus-packages/module-interfaces/private-method.accept.json`, `litmus-packages/module-interfaces/private-method.reject.json`, `litmus-packages/module-interfaces/drop-discharge.accept.json`, `litmus-packages/module-interfaces/drop-discharge.reject.json` |
| `iface.instance.private` | `litmus-packages/module-interfaces/trait-helper.accept.json`, `litmus-packages/module-interfaces/trait-helper.reject.json` |
| `iface.coherence` | `litmus-packages/module-interfaces/coherence.accept.json`, `litmus-packages/module-interfaces/coherence.reject.json` |
| `iface.nested` | `litmus-packages/module-interfaces/nested.accept.json`, `litmus-packages/module-interfaces/nested.reject.json` |
| `iface.privacy` | `litmus-packages/module-interfaces/descendant.accept.json`, `litmus-packages/module-interfaces/descendant.reject.json` |
| `iface.cfg` | `litmus-packages/module-interfaces/cfg.accept.json`, `litmus-packages/module-interfaces/cfg.reject.json` |
| `iface.complete` | `litmus-packages/module-interfaces/completeness.accept.json`, `litmus-packages/module-interfaces/completeness.reject.json`, `litmus-packages/module-interfaces/trait-requirement.accept.json`, `litmus-packages/module-interfaces/trait-requirement.reject.json` |
| `iface.logic` | `litmus-packages/module-interfaces/logic.accept.json`, `litmus-packages/module-interfaces/logic.reject.json` |
| `iface.storage` | `litmus-packages/module-interfaces/storage.accept.json`, `litmus-packages/module-interfaces/storage.reject.json` |
| `static.item` | `litmus-packages/module-interfaces/storage.accept.json`, `litmus-packages/module-interfaces/storage.reject.json` |
| `iface.layout` | `litmus-packages/module-interfaces/symbolic-layout.accept.json`, `litmus-packages/module-interfaces/symbolic-layout.reject.json`, `litmus-packages/module-interfaces/layout-constant-opacity.accept.json`, `litmus-packages/module-interfaces/layout-constant-opacity.reject.json` |
| `mod.signature` | `litmus-packages/module-interfaces/symbolic-layout.accept.json`, `litmus-packages/module-interfaces/symbolic-layout.reject.json` |
| `iface.associated.lookup` | `litmus-packages/module-interfaces/associated-lookup.accept.json`, `litmus-packages/module-interfaces/associated-lookup.reject.json`, `litmus-packages/module-interfaces/associated-bound.accept.json`, `litmus-packages/module-interfaces/associated-bound.reject.json` |
| `iface.type.kind` | `litmus-packages/module-interfaces/logical-classification.accept.json`, `litmus-packages/module-interfaces/logical-classification.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and traits | Abstract associated choices versus owned opaque nominal types; explicit classes, models, constants and closed owner-crate instances |
| Contracts, logic and proofs | Full signature matching; fixed/deferred definitions; no implicit axioms or circular lemma discharge |
| Ownership and permissions | Normal modes, cleanup and accessor obligations; no inferred public resource properties |
| Erasure and runtime behavior | Checked representation substitution; no new runtime dispatch or allocation |
| Modules, compilation and caching | RFC 0006 namespace/privacy; semantic interface keys separate from completed layout and body dependencies |
| C interoperability | Existing concrete ABI requirements; opaque declarations alone authorize no by-value C representation |
| Diagnostics | Point to interface and completion, show first differing component, missing member or undeclared instance; expose source names, not core forms |
| Trust model and Lean model | No trust entry added; model/prove abstraction transport and obligation closure before implementing them |
| Configuration and tests | Selected-program completeness; private descendant tests retain internal access and dependency tracking |
| Package dependencies | Public closure includes equations, models and instances; representation-only imports remain private subject to existing ABI rules |

This extends mod.module/mod.names.collision for paired completion, separates
mod.declaration.complete/mod.signature views, adds trait constants to gen.trait,
gen.trait.members and mod.vis.trait, and scopes const.item/const.use/static.item
exceptions to interfaces. Accepted baseline examples are untouched. RFC 0006's
owner-crate implementation placement remains for ordinary modules; this RFC
adds the explicit interface closure restriction. Existing pending generic-core
work must retain real nominal identities and representation-independent signature
checking; this proposal does not claim that generic compilation is implemented.

## Alternatives

- Keep only generated module signatures: supports incremental compilation, but
  implementation edits can change the contract being reviewed automatically.
- Separate header files or implementation fragment registries: useful for large
  trees, but rejected for this version in favor of ordinary inline modules.
- Multiple implementation blocks: easier distribution of source, but increases
  completion discovery and review surface. One selected block is simpler.
- Omit contracts in completions: avoids duplication, but makes agent-edited bodies
  less self-contained. Require duplication and machine-check it; IDE generation
  can remove typing work without changing meaning.
- Ignore implementation visibility: misleading source. Redundant visibility with
  exact matching is viable, but adds another repeated component without benefit.
- Lexically private trait instances: would need new selection/evidence/coherence
  semantics. Use private helper types and ordinary coherent instances instead.
- Publish every deferred type/value equation from the completion: easier metadata,
  but undermines the reviewed boundary and causes implementation choices to change
  client type/proof assumptions. Publish intended equations in the interface.
- Make all type slots fresh nominal types: prevents sharing a chosen type and
  confuses associated types with opaque representations. Keep both explicit.
- Finalize trait defaults because they appear in an interface: changes ordinary
  trait semantics depending on placement. Only concrete definitions are fixed.

## Prior art

- [OCaml module signatures](https://ocaml.org/manual/5.3/moduleexamples.html)
  distinguish abstract and manifest type components and hide implementation
  details. This proposal initially has one named module and no functors or
  first-class modules, and additionally checks permission/proof contracts.
- [Rust traits and associated items](https://doc.rust-lang.org/reference/items/traits.html)
  supply useful syntax and the default-method distinction. A module interface
  is not a trait instance or a new coherence mechanism.
- [D interface files](https://dlang.org/spec/module.html#di-files) separate public
  declarations from implementation source. This proposal uses inline blocks
  instead of an additional file organization mechanism.
- C/C++ declarations illustrate separate compilation, but declaration matching
  alone does not establish ownership or functional correctness. Proverb must
  check the repeated contract and the completed bodies and representations.

## Unresolved questions

The complete proposal awaits the owner decision in
[module-interfaces](../../issues/module-interfaces.md), I1–I12. Recommendations
above are precise proposed rules, not silently accepted implementation policy.
The record calls out these boundaries for particular review: sealed associated
type/value choices; mandatory full signatures; no completion visibility; closed
owner-crate instances but lawful downstream-owned traits; ordinary trait defaults;
and the narrow initial opaque/associated-constant forms.

Explicit follow-ups in that same issue block only their own extensions: opaque
nominal logical/permission kind syntax, associated constant/type defaults beyond
existing method defaults, parameterized modules, cross-package providers,
multiple blocks/fragments and ABI-stable opaque by-value export. None is licensed
by acceptance here. General const evaluation remains its existing deferred work.

### Implementation sequence and validation

1. Specify interface/implementation witnesses and obligation closure in the
   independent model, including abstract equality transport, linearity, instance
   identity and logical termination. No admitted proof assumptions.
2. Add syntax/resolution and declaration indexing after acceptance: pair inline
   modules, build the interface environment and match full signatures. Remove
   pending markers only when sources actually parse.
3. Implement abstract views, completion checking, associated constants, class/model
   validation and global coherence, with independent reference comparisons.
4. Feed checked metadata to elaboration and backends; use actual representation
   dependencies for layout/codegen and interface dependencies for client checking.
5. Execute the boundary cases and mutate each implemented check to show the
   corresponding rejection catches its removal. Exercise all selected cfg variants.
   Measure repeated single-body edits, hidden-layout changes, hidden constants,
   extra instance attempts, ancestor-private users and proof unfolding separately.

Required adversarial cases include duplicate providers, missing unused members,
contract drift, body overrides, hidden equality leakage, ownership class leakage,
undeclared instances moved to another module, trait default selection, opaque
model fields, circular lemmas and const/layout cycles. Future cache tests must
actually change the referenced layout/body and observe dependent work; source
fixture structure is not evidence of either compile speed or cache correctness.

Validation results and independent review are recorded in the PR. The current
compiler does not implement these constructs. Repository checks validate the
record, rule provenance, fixture metadata and supported parsing only; they do
not validate the new source semantics, proof soundness, runtime behavior or speed.

### Independent review

A fresh review session, which did not write the proposal, checked the rules and
fixtures against the affected existing specification. Findings corrected private
inherent-helper visibility, preservation of Drop-based linear-field discharge,
transitive constant/layout opacity, abstract-slot logical kind classification,
associated-constant lookup, default override selection and rejection isolation.
The revised proposal has no remaining blocker reported by that review.

There are 100 new paper package cases. The reviewer ran `cargo xtask check` on
the revised tree: 604 rules, 334 single-source examples, 98 issues; 0 errors and
15 warnings. Warnings cover pending syntax and existing coverage categories.
This is a design review and structural check, not source execution or a proof of
the proposed abstraction mechanism. Final committed-tree checks are in the PR.
