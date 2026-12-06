# RFC 0011: Local proof assumptions in checked trusted bodies

- **Status:** proposed
- **Issue:** issues/trusted-body-assumptions.md
- **Supersedes:** none

## Summary

A package can supply an executable implementation and identify each proposition
it takes on trust. The compiler checks the implementation and produces a trust
report that the build driver can authorize. This revises the blanket prohibition
in `trust.no-assume` and the source restriction in `mod.std.trusted`.

## Motivation

A board library has a checked routine that reads an ADC. Its author knows the
board configures a 12-bit channel. A wrapper can isolate that hardware fact and
give its clients an ordinary range guarantee.

```
trusted "the board configures channel 0 in 12-bit mode"
fn sample() -> (r: u32) gives(@(r < 4096)) {
    let raw = read_channel_zero();
    let h: @(raw < 4096) = assume!(_);
    prove!(raw < 4096) by h;
    raw
}
```

Here `read_channel_zero` stands for a separately declared board operation.
A caller can use the guarantee at a call to `sample`. Moving the assumption
into an ordinary caller is an error.

## Design

The operation is a bare compiler-known bang form under RFC 0006. A qualified
`self::assume!(P)` is an error even in a trusted body. A call written
`assume(x)` resolves in the ordinary function namespace. The applicable
declaration is determined at the expanded use site. The explicit
form supplies a checked proposition. The inferred form requires an expected
proof type that determines that proposition. The result supports the same proof
binding, passing, substitution and return rules as any other proof of its type.

Give each assumption a local proof binder in the checked Core body certificate,
or an equivalent scoped representation with the same admission checks. It
carries the declaration identity, site and typed proposition. The type checker
reconstructs the site's local context before admitting the proof binder.
The kernel can then check its uses with ordinary hypothesis rules. The ordinary
kernel environment gains no constant for assuming an arbitrary proposition.
A trusted author could nevertheless export a function that proves any
proposition, or proves `False`. Its assumption site is a dependency of
clients' logical reasoning even if that reasoning is entirely erased. Forging a site in an
ordinary body, moving it across a branch, or substituting a later value for the
one used in its proposition must fail. Access to an assumption in a branch
follows the ordinary lexical fact/export rules.

Ownership and calls still undergo their usual checks. For example, the
assumption that an address is valid is a proof value. Performing a store still
requires the corresponding permission. A false proposition can invalidate
proof-dependent guarantees. The trust report must therefore identify its
source even if the function is later inlined or its proof erased.

### Admission and report examples

For the package fixture `explicit-and-inferred.accept.json`, the expected
source assumptions are two separate entries. Both originate in the fixture's
`app::report`, both carry its written board reason and proposition
`calibrated(n)`, and their ranges identify the two distinct macro invocations.
The first proof is unused. Neither optimization profile may drop its report
entry or ascribe the second one to `main`. The declaration and package come
from the admitted compilation unit. A cached object cannot choose its origin
by supplying a display name in its certificate.

As a Core admission test, take an ordinary checked `fn f` with a proof
obligation `P(x)`. Replace its certificate with a reference to the first
site of the trusted fixture. The declaration and body do not own that site;
admission fails even when the copied proposition has the right type.
Clearing the trust marker on the original function and retaining its sites
must also fail. Reusing a genuine certificate after changing a recorded
predicate or moving its use before its site must fail. These are model
and implementation acceptance tests awaiting executable fixtures.

An indirect call through an `extern fn` retains the separate conditions of
`trust.abi.call` and the existing trusted-callback example. Core's `core.check.call-pointer` currently admits no
indirect extern call. RFC 0011 supplies no new Core operation or exemption
for one. The difference between this Core rule and the existing surface
callback example is a separate FFI reconciliation task. Possessing a proof
object grants no foreign-call authority to an ordinary caller. An empty
list of source assumptions does not certify that the build used no FFI trust.

Opening an otherwise eligible checked pure logical definition follows
`logic.unfold.checked`. Its opening equation, inferred laws and specialized
proofs keep the originating assumption dependency. The compiler may neither
manufacture an unconditional entry in the global logic environment nor loop
through an unfinished witness to obtain a proof.


## Rules

| Rule | Examples |
|---|---|
| `builtin.syntax` | `litmus-packages/trust-assume/ordinary-function-name.accept.json`, `litmus-packages/trust-assume/qualified-form.reject.json` |
| `trust.assume.local` | `litmus-packages/trust-assume/explicit-and-inferred.accept.json`, `litmus-packages/trust-assume/ordinary-caller.reject.json`, `litmus-packages/trust-assume/nested-function.reject.json`, `litmus-packages/trust-assume/missing-expected-type.reject.json`, `litmus-packages/trust-assume/unproved-guarantee.reject.json`, `litmus-packages/trust-assume/stale-after-write.reject.json`, `litmus-packages/trust-assume/proof-is-not-a-permission.reject.json`, `litmus-packages/trust-assume/export-block-proof.accept.json`, `litmus-packages/trust-assume/branch-escape.reject.json` |
| `trust.assume.report` | `litmus-packages/trust-assume/explicit-and-inferred.accept.json`, `litmus-packages/trust-assume/ordinary-caller.reject.json` |
| `trust.base` | `litmus-packages/trust-assume/explicit-and-inferred.accept.json`, `litmus-packages/trust-assume/ordinary-caller.reject.json` |
| `trust.no-assume` | `litmus-packages/trust-assume/explicit-and-inferred.accept.json`, `litmus-packages/trust-assume/ordinary-caller.reject.json` |
| `mod.std.trusted` | `litmus-packages/trust-assume/explicit-and-inferred.accept.json`, `litmus-packages/trust-assume/ordinary-caller.reject.json` |
| `core.syntax.functions` | `litmus-packages/trust-assume/explicit-and-inferred.accept.json`, `litmus-packages/trust-assume/ordinary-caller.reject.json` |
| `overview.no-ub` | `litmus-packages/trust-assume/explicit-and-inferred.accept.json`, `litmus-packages/trust-assume/ordinary-caller.reject.json` |
| `core.sound.statement` | `litmus-packages/trust-assume/explicit-and-inferred.accept.json`, `litmus-packages/trust-assume/ordinary-caller.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The enclosing function keeps its checked signature. Calling it conveys only its declared contract. |
| Contracts, logic and proofs | `assume!` checks a proposition, produces a first-class proof and can satisfy a local proof obligation. Merely marking a body trusted adds no facts. |
| Ownership and permissions | A proof carries no permission, does not initialize a place and cannot duplicate a token. |
| Erasure and runtime behavior | Only the proof erases. The executable body undergoes ordinary checking and lowering. |
| Modules, compilation and caching | Bind each assumption to its originating package and declaration. Preserve report entries when consuming cached artifacts or generating specialized instances. Package authorization belongs to the driver. |
| C interoperability | Bodyless C imports and their declared contracts keep their existing checks. |
| Diagnostics | Identify the use site and nearest enclosing declaration when authority is missing. An ambiguous underscore needs an expected proof type. |
| Trust model and Lean model | Add the reported propositions to the build's trust assumptions. Rust and Lean Core admission must both reject forged, ill-typed, or out-of-scope sites. Ordinary proof-kernel hypothesis checking suffices once admission establishes the site's authority. |

## Alternatives

A trusted declaration without a body needs a separate executable binding for
each operation. Trusting a whole function contract hides which facts actually
require review. A globally available axiom for arbitrary propositions would
let any library bypass the function boundary.

## Prior art

Rust permits restricted operations in an explicitly unsafe context. Proverb's
operation yields a proof object and can affect callers through the declared
contract of checked code. Lean's local hypotheses illustrate how the kernel
can check all downstream reasoning under an explicit premise.
[Rust Reference](https://doc.rust-lang.org/reference/unsafe-keyword.html)
[Lean reference](https://lean-lang.org/doc/reference/latest/The-Type-System/Propositions/)

## Unresolved questions

The compiler boundary is settled by the owner’s instructions. The dependency manifest and version-approval protocol belongs to the
build-driver work. Its input is the report described here. The compiler
implementation must test both surface forms, Core re-admission, inference
failures, calls and nested scopes, preserved permission checks, and report
provenance across both profiles. These examples describe proposed behavior.
