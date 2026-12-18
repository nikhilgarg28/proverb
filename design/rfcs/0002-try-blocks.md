# RFC 0002: Try blocks and a lawful Try interface

- **Status:** accepted
- **Issue:** issues/try-blocks.md
- **Supersedes:** none

## Summary

Add `try { ... }` as a local destination for `?`, define the library
interface behind both constructs, and check cleanup against the scopes an
exit actually leaves. Standard and user-defined carriers use the same
nominal `Try` implementation. Success is wrapped automatically; residuals
are transferred without implicit conversion.

This clarifies `fn.contract.explicit` and revises `ops.try`, `ops.try.linear`, `ops.try.fact` and the `?` row of
`elab.table`. It preserves ordinary ownership, join, scope and trust rules.
The blanket ban on a live linear value becomes an exit-sensitive check;
this partially addresses [cleanup on early exit](../../issues/cleanup-on-early-exit.md),
without introducing `defer`, rollback, exceptions or automatic disposal of
linear values. That decision remains open.

This is a design PR. No parser, library implementation, compiler stage or
Lean semantics is implemented here. The 2026-12-13 refresh brings the
syntax up to date (`trait`, `snap!`, `#[derive(!Discard)]`); the build
follows acceptance, Lean model first. The virtual package fixtures are paper
examples; source with proposed grammar is explicitly marked `unparsed`.
Their semantic verdicts and proofs have not run. The small xtask extension
validates that marker and reports the limitation; it does not parse `try`.
RFC 0001 is reserved by the independent dependency-visibility PR; this RFC
requires only the already merged machinery, not that proposal.

## Motivation

With function-level `?`, a caller cannot group several failures for local
handling without explicit matches or a helper function:

```proverb
fn dimensions(w: Result<u32, u32>, h: Result<u32, u32>) -> u32 {
    let result: Result<(u32, u32), u32> = try {
        let width = w?;
        let height = h?;
        (width, height)
    };
    match result { Ok((width, _)) => width, Err(_) => 0u32 }
}
```

Here the function returns an integer. An error reaches `result`, and the
match handles it. No exception is thrown. The first failing operation ends
the block; earlier side effects remain. An ordinary `return` still exits
the function.

Local exits also make explicit cleanup useful:

```proverb
#[derive(!Discard)]
struct Ticket { id: u32 }
fn consume(t: Ticket) { let Ticket { id } = t; }
fn work(t: Ticket, input: Option<u32>) -> Option<u32> {
    let result: Option<u32> = try { input? };
    consume(t);
    result
}
```

The ticket survives both exits of the local block. It is consumed before
the function returns. In contrast, declaring the ticket inside the block
and skipping its consumption on `?` remains an error. Keeping a resource
outside a block is useful only when all reaching paths preserve a
compatible state and the continuation really discharges its obligation.

## Design

### Syntax and control destinations

`try` becomes a reserved keyword. `try BlockExpression` is an expression
and evaluates immediately. Its normal tail is an unwrapped success value;
an empty block or a block ending in a semicolon has tail `()`. There is no
`catch`, `throw`, heterogeneous form, or success-wrapping function modifier.
To handle the outcome, use an ordinary match. To propagate it further,
apply `?` to the resulting value.

A function or closure body establishes its own propagation destination.
Within that body, `?` targets the innermost enclosing `try`; without one it
targets the body's return type. A nested function or closure never targets
an outer block. `return`, `break` and `continue` retain their existing
lexical destinations; a try block introduces no loop. These exits bypass
success wrapping. They still perform the cleanup for the scopes they leave.
An abort is still an abort with no unwinding.

### Choose the result type from context

A try block must receive a carrier type C from a surrounding type annotation
or declaration, such as a typed let, a function result or a resolved call
parameter. C must implement `std::ops::Try`. Its tail is checked as
`C::Output`. Do not search implementations backwards from an associated
type, guess Result, or choose a carrier from the first `?`. A local such as
`let x = try { Some(1u32)? };` needs a type annotation; a following `?` or
method call does not choose x's carrier retroactively.

This is intentionally simpler than Rust's current family inference.
`gen.assoc` forbids associated types with type parameters, so a Rust-style
`Family::WithOutput<T>` is unavailable. This RFC adds no type constructors,
GATs or higher-kinded types. The typed-let syntax above is the first slice;
more inference can be proposed separately without changing its meaning.

For `e?` with operand type S and destination C, S and C must implement Try,
and `S::Residual` and `C::Residual` must be the same nominal type, with
ordinary definitional reduction/index-equality obligations. `S::Output`
and `C::Output` may differ. No `From`, subtyping or implicit error conversion
is consulted. Explicitly map an error before `?` when conversion is wanted.

The residual identifies the propagation family. Standard families have
different nominal residual wrappers. A user-defined family chooses its own
wrapper, or deliberately shares an existing residual to opt into
interoperation. Identically shaped but distinct wrappers never match.

### Library protocol and checked laws

The following is the proposed declaration schema, not a new trusted rule
or an implemented std file. As everywhere in logical code, a runtime value
named in a contract reads as its model (`logic.capture`), and Branch's
constructors in logic build its structural model
(`types.logical.model.structural`).
All three runtime methods are ordinary callable interface methods.

```proverb
pub enum Branch<T: ?Discard, R: ?Discard> {
    Continue(T),
    Break(R),
}

pub trait Try {
    type Output: ?Discard;
    type Residual: ?Discard;

    logic fn view(s: ModelOf<Self>) -> ModelOf<Branch<Output, Residual>>;

    fn branch(self) -> (b: Branch<Output, Residual>)
        gives(@(view(self) === b));
    fn from_output(x: Output) -> (r: Self)
        gives(@(view(r) === Branch::Continue(x)));
    fn from_residual(x: Residual) -> (r: Self)
        gives(@(view(r) === Branch::Break(x)));
}
```

`Self`, Output and Residual may be linear. `type A: ?Discard` makes that
permission explicit for an associated type, just as for an ordinary type
parameter; without it A retains the ordinary Discard requirement. Generic
implementations may not silently discard a potentially linear payload.
Branch is Discard exactly when its potentially linear payload parameters
permit it, following the existing conditional-class rule.

The three postconditions are the protocol's **law obligations**. They are
proved by checking each method body against its interface contract, under
`gen.trait.contract`; they are not new axioms. The pure total `view`
classifies a model into exactly one branch. The disjointness and
injectivity of Branch's constructors on models then establish these derived laws:

1. On returning executions, branching a value built by `from_output(x)`
   continues with the same model of x.
2. On returning executions, branching a value built by `from_residual(r)`
   breaks with the same model of r.
3. Reconstructing the branch of a carrier preserves its view. Hidden
   representation fields need not be bit-for-bit identical.

No runtime method is called inside a proposition. The generic derivations
use the methods' postconditions and enum equality; implementations supply
no unchecked proof of these laws. `view` remains opaque outside its file,
but generic code may use its declared name and the method contracts.
There are no additional ambient permission requirements or extra logical
permission outputs on these three methods. Owned permissions may be carried
inside Self, Output and Residual and move by ordinary rules. Stronger
preconditions cannot be added by an implementation.

Model equality proves a fact, never ownership. Every runtime method
must separately pass the existing resource checker. A module may explicitly
consume its own representation under the usual rules; merely implementing
Try grants no new way to discard a deed, duplicate a linear payload or
move a pinned scope deed. It is not a general claim that equal models
contain interchangeable resources. The laws promise neither termination,
no-abort behavior nor absence of side effects beyond ordinary contracts;
no optimization may erase these calls on the strength of the laws alone.

### Standard carriers and user implementations

| Carrier | Output | Residual | view / runtime branch |
|---|---|---|---|
| `Option<T>` | T | `NoneResidual` (a distinct empty struct) | Some(x) continues with x; None breaks with the empty residual |
| `Result<T, E>` | T | `ResultResidual<E>` (a wrapper owning E) | Ok(x) continues with x; Err(e) breaks with the wrapped e |
| User `Attempt<T>` below | T | `Stop` | Done(x) continues; Cancelled and Failed(e) break with distinct Stop variants |

Constructors reverse these mappings. Residual wrappers carry the exact
error payload, including any ownership it holds. No implementation is
selected by enum names, variant spelling or structural resemblance. Only
an explicit coherent impl for the designated `std::ops::Try` opts in.
A different interface also named Try does not opt in.

The standard library publishes checked pure mapping lemmas as ordinary
`Option::try_view(s: ModelOf<Self>)` and `Result::try_view(s: ModelOf<Self>)`
members, outside the Try impl member lists. Each returns a proof equating
`Self::view(s)` to the case expression in the table. Clients call these
lemmas to recover concrete Some/Ok facts without unfolding a private view
body. Their proofs use their same-file view definitions; they add no axiom.

A user family can preserve more than one early-exit alternative:

```proverb
pub enum Attempt<T: ?Discard> { Done(T), Cancelled, Failed(u32) }
pub enum Stop { Cancelled, Failed(u32) }

impl<T: ?Discard> Try for Attempt<T> {
    type Output = T;
    type Residual = Stop;
    logic fn view(s: ModelOf<Self>) -> ModelOf<Branch<T, Stop>> {
        match s {
            Attempt::Done(x) => Branch::Continue(x),
            Attempt::Cancelled => Branch::Break(Stop::Cancelled),
            Attempt::Failed(e) => Branch::Break(Stop::Failed(e)),
        }
    }
    fn branch(self) -> Branch<T, Stop> {
        match self {
            Attempt::Done(x) => Branch::Continue(x),
            Attempt::Cancelled => Branch::Break(Stop::Cancelled),
            Attempt::Failed(e) => Branch::Break(Stop::Failed(e)),
        }
    }
    fn from_output(x: T) -> Self { Attempt::Done(x) }
    fn from_residual(r: Stop) -> Self {
        match r {
            Stop::Cancelled => Attempt::Cancelled,
            Stop::Failed(e) => Attempt::Failed(e),
        }
    }
}
```

The implementation inherits the three method contracts; each body must
prove them by its cases. The same-file definition of view reduces to the
corresponding constructor equality, so the obligations are reflexivity,
not assumptions. The fixture includes this implementation and use sites
with a changed success type. A mutation that maps Cancelled to Failed(0)
in branch or reconstruction violates the declared view and must be rejected.

The source above uses constructor notation for the models of Branch and
Stop inside view, not a runtime call. This is specification-level source;
the precise model elaboration and these proofs must be tested in the
implementation work, and unsupported diagnostics are not passing tests.

### Naming the continuing proof

A let binds contract results of the outermost operation only
(`fn.contract.explicit`). For example, in `let x # known = f()?;` the
outermost operation is `?`. It exposes one proof (`ops.try.fact`).
Changing the number of entries in the contract of `f` cannot change
which proof `known` names. To name both, write:

```proverb
let carrier # from_f = f();
let x # known = carrier?;
```

Here `f` gives one proof about its result. Let `before` denote the model
of that same carrier at entry to `branch`. Lowering evaluates the operand
once and binds the result of the call as `let b # h = carrier.branch();`.
The declared postcondition gives `h: @(view(before) === b)`. In the
`Continue(x)` case, substitute the constructor for `b` using the case
equality. Bind the resulting proof of `@(view(before) === Branch::Continue(x))`
directly to `known`. This uses ordinary case reasoning without a proof
hole, a second call or an additional law. Omitting `# known` leaves the
same fact unnamed. The carrier's model suffices even when branching
consumes a linear value.

The `Break` arm exits before either `x` or `known` is bound. Neither name
escapes the continuing scope. For a concrete `Some` or `Ok` fact use the
standard mapping lemma with the view equality.

### Linear cleanup and joining

Every nonlocal exit has a lexical destination. For a breaking `?`, first
evaluate its operand, call branch once, move the selected payload, and
construct the destination carrier. Keep that value in a temporary. Then
leave precisely the scopes between the exit and its destination, performing
their existing drops, Scope::exit calls and hold releases in reverse
declaration order. Finally
transfer the temporary to the destination. A normal block tail evaluates
once, calls `C::from_output` once, and takes the same cleanup path.

Moving a result is not permission for a local lifetime key to escape.
Check the result's type and contained permissions against the destination
before accepting the transfer. A cleanup call still needs its deed; a
custom Try residual cannot take a pinned deed away from Scope::exit.

An owned linear local in a scope being left must already be consumed or
be transferred into the result; it is never implicitly dropped. The same
holds for live linear temporaries and potentially linear generic values.
Ordinary Discard locals use their existing drop rules. A `using` scope's
pinned deed is discharged by its required exit, not rejected merely for
being live before that exit. Borrowed places must be whole when released.

An outer linear value may remain live because its scope is not left. All
paths reaching the block continuation must nevertheless satisfy
`values.open.join`: nonplain places and borrowed places have compatible
states; the existing plain-local exception remains unchanged. Resources
must fit one legal join context. If a permission exists on only some paths,
use the existing conditional-contract rules where they suffice or carry it
in the result's payload. This RFC adds no conditional ownership flags and
no inference that correlates arbitrary outer moves with a result tag.

A `return` inside a try block leaves the function and therefore cannot
rely on cleanup code written after the block. Likewise break/continue may
skip that continuation. Such exits must discharge the obligations they
actually cross. A failure returning from the function must establish its
declared postcondition; a local try exit does not establish a function
postcondition early. Facts from only one branch do not leak through a join.

### Lowering and validation boundary

Lower to ordinary calls, cases, a result place and a join point. Function
propagation uses return after cleanup; local propagation initializes the
result place and jumps to the block continuation. The continuation lives
in the context outside the block. Existing outer holds and pinned deeds
remain in that context, not as moved jump arguments. No new core statement,
trusted declaration, unwind mechanism or runtime tag beyond library enums
is required by the specified core. The currently implemented monomorphic
core and its generic/interface gaps still constrain implementation; this
RFC does not authorize a naming-based special case or a body-check bypass.

The package fixture format gains a per-file `unparsed` reason. This solves
the process dependency in which a design must supply examples before the
parser can be built from accepted rules. Metadata and RFC provenance remain
checked; pending syntax is visible in check/context output, and a marker
must be removed when its source parses. Existing source examples retain
strict parsing. Changing the marker of an existing case is reported by
pr-check as an expectation change. This tooling is the only executable
change in this PR.

## Rules

| Rule | Examples |
|---|---|
| `ops.try` | `litmus-packages/try-blocks/function-propagation.accept.json`, `litmus-packages/try-blocks/plain-operand.reject.json` |
| `ops.try.linear` | `litmus-packages/try-blocks/continue-skips-cleanup.reject.json`, `litmus-packages/try-blocks/custom-linear-output.accept.json`, `litmus-packages/try-blocks/generic-inner-leak.reject.json`, `litmus-packages/try-blocks/generic-outer-linear.accept.json`, `litmus-packages/try-blocks/inner-linear-leak.reject.json`, `litmus-packages/try-blocks/linear-residual-transfer.accept.json`, `litmus-packages/try-blocks/linear-success-transfer.accept.json`, `litmus-packages/try-blocks/outer-linear.accept.json`, `litmus-packages/try-blocks/return-skips-continuation.reject.json` |
| `fn.contract.explicit` | `litmus-packages/try-blocks/outer-proof.accept.json`, `litmus-packages/try-blocks/outer-proof.reject.json`, `litmus-packages/try-blocks/split-proof.accept.json`, `litmus-packages/try-blocks/split-proof.reject.json` |
| `ops.try.fact` | `litmus-packages/try-blocks/outer-proof.accept.json`, `litmus-packages/try-blocks/outer-proof.reject.json`, `litmus-packages/try-blocks/split-proof.accept.json`, `litmus-packages/try-blocks/split-proof.reject.json`, `litmus-packages/try-blocks/false-failure-fact.reject.json`, `litmus-packages/try-blocks/success-fact.accept.json` |
| `ops.try.block` | `litmus-packages/try-blocks/double-wrap.reject.json`, `litmus-packages/try-blocks/empty-success.accept.json`, `litmus-packages/try-blocks/reserved-keyword.reject.json`, `litmus-packages/try-blocks/success-wrap.accept.json` |
| `ops.try.target` | `litmus-packages/try-blocks/missing-carrier.reject.json`, `litmus-packages/try-blocks/success-wrap.accept.json` |
| `ops.try.residual` | `litmus-packages/try-blocks/nearest-residual.accept.json`, `litmus-packages/try-blocks/nearest-residual.reject.json`, `litmus-packages/try-blocks/different-error.reject.json`, `litmus-packages/try-blocks/explicit-error-map.accept.json`, `litmus-packages/try-blocks/option-into-result.reject.json`, `litmus-packages/try-blocks/same-residual.accept.json` |
| `ops.try.control` | `litmus-packages/try-blocks/continue-skips-cleanup.reject.json`, `litmus-packages/try-blocks/loop-break-target.accept.json`, `litmus-packages/try-blocks/loop-continue-target.accept.json`, `litmus-packages/try-blocks/nested-closure-target.reject.json`, `litmus-packages/try-blocks/nested-function-target.reject.json`, `litmus-packages/try-blocks/nested-local-target.accept.json`, `litmus-packages/try-blocks/return-destination.accept.json`, `litmus-packages/try-blocks/return-is-not-block-value.reject.json`, `litmus-packages/try-blocks/return-skips-continuation.reject.json` |
| `ops.try.trait` | `litmus-packages/try-blocks/custom-carrier.accept.json`, `litmus-packages/try-blocks/custom-linear-output.accept.json`, `litmus-packages/try-blocks/lookalike.reject.json`, `litmus-packages/try-blocks/stronger-precondition.reject.json` |
| `gen.assoc.discard` | `litmus-packages/try-blocks/associated-discard.reject.json`, `litmus-packages/try-blocks/associated-linear.accept.json` |
| `ops.try.laws` | `litmus-packages/try-blocks/custom-carrier.accept.json`, `litmus-packages/try-blocks/wrong-branch-law.reject.json`, `litmus-packages/try-blocks/wrong-reconstruction-law.reject.json` |
| `ops.try.standard` | `litmus-packages/try-blocks/option-into-result.reject.json`, `litmus-packages/try-blocks/success-fact.accept.json` |
| `ops.try.cleanup` | `litmus-packages/try-blocks/inner-using-cleanup.accept.json`, `litmus-packages/try-blocks/outer-using-remains.reject.json` |
| `ops.try.join` | `litmus-packages/try-blocks/outer-linear.accept.json`, `litmus-packages/try-blocks/outer-state-mismatch.reject.json` |
| `syntax.lex.names` | `litmus-packages/try-blocks/reserved-keyword.reject.json` |
| `syntax.expr` | `litmus-packages/try-blocks/success-wrap.accept.json` |
| `syntax.stmt` | `litmus-packages/try-blocks/success-wrap.accept.json` |
| `elab.table` | `litmus-packages/try-blocks/inner-linear-leak.reject.json`, `litmus-packages/try-blocks/outer-linear.accept.json` |

All rows have acceptance/rejection boundaries. Pending syntax and expected
semantic diagnostics are different things; a parse error does not satisfy
a rejection. Existing `try-past-linear.reject.prvb` remains unchanged and
remains rejected: its failure actually leaves the ticket's scope.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Nominal Try, associated possibly-linear Output/Residual, context-selected carrier; no GATs, blanket impls, specialization or structural opt-in |
| Contracts, logic and proofs | Total pure view and checked runtime postconditions; exact model success fact; laws add no axiom or runtime-in-logic call; function postconditions checked on propagated returns |
| Ownership and permissions | Destination-sensitive cleanup; outer resources can survive; exited resources cannot leak; scope deeds stay pinned; joins and lifetime-key nonescape unchanged |
| Erasure and runtime behavior | Erase views/proofs, retain ordinary protocol calls/cases and ordered cleanup; no rollback or panic catching |
| Modules, compilation and caching | Interface contracts suffice for callers; view bodies remain file-opaque; check impls once, dictionary dispatch in dev and specialization in release under existing rules |
| C interoperability | Try adds no foreign ABI eligibility. A checked wrapper around an imported operation can return any lawful carrier; C contracts remain the existing trust boundary |
| Diagnostics | Show the failing carrier/residual types or the resource and skipped scope; law failures point to the contract and implementation branch; no core-internal names in user errors |
| Trust model and Lean model | No additional trust. Model the ordinary-call/control-flow expansion and compare with compiler elaboration; no assumption that the compiler already supports it |
| RFC process | Explicit unparsed paper sources permit new syntax proposals while keeping provenance and expectation guards |

## Alternatives

- **Keep explicit matches or helpers.** No syntax or inference work, but
  local recovery and cleanup are repetitive; a closure changes return and
  capture behavior.
- **Keep the blanket linear ban.** Easy to implement, but rejects the outer
  ticket example even though the continuation consumes it on every path.
- **Implicit error conversion.** Convenient when combining libraries, but
  contradicts ops.try's existing explicitness and complicates inference.
- **Infer the result family from residuals.** Requires a new type-family
  mechanism, reverse implementation search, or special treatment for std.
  Defer that separate generics choice; use existing expected types now.
- **A compiler-only Option/Result switch.** Smaller first implementation,
  but would strand user types and fail to specify the existing Try promise.
- **A universal untagged error type.** Makes unrelated cancellation,
  absence and error protocols interoperate accidentally. Nominal residuals
  preserve their meaning and allow deliberate sharing.
- **Automatically insert arbitrary cleanup code.** This is defer/errdefer
  or a richer scope interface, not implied by a local propagation target.
  Leave the remaining cleanup decision open.
- **Treat semantic laws as trusted declarations.** Unnecessary and unsound
  for user implementations; check their ordinary method contracts instead.

## Prior art

Rust's [RFC 3058](https://rust-lang.github.io/rfcs/3058-try-trait-v2.html)
separates continuation output from a nominal residual. Its
[RFC 3721](https://rust-lang.github.io/rfcs/3721-homogeneous-try-blocks.html)
keeps ordinary blocks in one family to improve inference. The
[current tracking issue](https://github.com/rust-lang/rust/issues/154391)
records an implemented nightly feature awaiting stabilization. Proverb
adopts local targets and success wrapping, retains explicit conversion,
and uses context-selected targets to respect its narrower generics.

Proverb's accepted [scope design](../scopes.md) supplies ordered exit calls
and explicitly leaves allocator/runtime-dependent cleanup unresolved.
The proposed local-block pattern discharges some of that work in ordinary
code after the block; it is not a general replacement for defer.

## Unresolved questions

The owner decisions are [T1–T6](../../issues/try-blocks.md): adopt the syntax,
context-selected carriers, lawful protocol, exit-sensitive linear rule,
existing joins/scope cleanup and explicit paper-source mechanism as a unit.
This recommendation is precise; the alternative options remain owner
choices, not implementation discretion. Acceptance of this RFC would not
close the broader cleanup decision or approve capabilities from PR #37.

After acceptance:

1. Write a small Lean reference for the protocol/view laws and cleanup
   expansion over existing core constructs, including returning/diverging
   paths, nested joins, holds and pinned deeds. Test that invalid resource
   transfers remain rejected. Resolve any missing core/generic capability
   through its own accepted decision rather than bypassing checking.
2. Add Try declarations and ordinary Option/Result implementations with
   checked contracts, plus the complete user Attempt implementation. Prove
   the round-trip consequences once; mutate each contract/view mapping and
   ensure proof checking catches it.
3. Implement parsing/resolution, associated-type class bounds and contextual
   typing; then lower through ordinary core calls and destination cleanup.
   Remove pending syntax markers as sources become parseable. Materialize
   these virtual trees as stage fixtures without changing intended verdicts.
   The reserved-keyword case must become an intentional parser rejection;
   migrate it to parser diagnostic fixtures rather than mark it pending.
4. Run all cases through source checking and the model/C/Cranelift paths
   when supported. Observe cleanup/call counts with logging scopes; mutate
   the destination, omitted cleanup, residual identity, deed transfer and
   join checks to ensure tests detect each loss. Unsupported is not passing.
5. Measure same-machine elaboration and checking costs, including nested
   blocks and generic custom carriers. No performance claim is made here.
