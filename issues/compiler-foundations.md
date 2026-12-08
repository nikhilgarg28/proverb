# Compiler foundations for checked generic libraries

- **Kind:** task
- **Status:** open
- **Rules:** `logic.match.refine`, `logic.version`, `logic.unreachable`, `fn.accessor.restore`, `ops.for.iter`, `gen.std.iter`, `ops.using`, `life.rules`, `mod.std.trusted`

## Work and acceptance

1. Check typed logical requirements and guarantees in Lean and Rust Core. Instantiate requirements at every call and provide them at function entry. Check malformed and unused declarations, permission channels, mutable entry/final models and accessor release timing.
2. Drive enum facts from actual constructor and guard tests. Retain the matched version when ownership moves. Make the constructor equation nameable with `h: Variant(x)` and verify scope, nesting, and incorrect evidence. A skipped guarded arm only establishes failure of the complete test on that execution. A guard may have effects. Preserve evaluation order and version identity. Cover borrowed, nested and scalar patterns and checked `unreachable` with surface `!`.
3. Select reachable std trait implementations by declaration identity, including model bounds, operators, calls within libraries, development dictionaries and release specialization.
4. Elaborate general Scope implementations including derived Lend/LendMut through ordinary method resolution. Verify pinned tokens, early exits, and a non-lifetime scope with executable cleanup. Use general erasure for ghosts and checked place/address operations for runtime references. Track the resource implementation in std-lifetime-build. Add same-key checked projection for fields, active variant payloads and in-bounds elements.
5. Type and elaborate callbacks and verify capture modes and ownership. Implement iterator-based for loops over Iterator and the owning conversion protocol, with shared/mutable lending, iterator needs, pattern bindings and normal loop cleanup. The present spec calls the owning trait Consume. Reconcile the requested IntoIterator name without introducing competing implementations.
6. Specify the scope of explicitly trusted bodies and local `assume!(P)` or contextually typed `assume!(_)`. Record the exact assumptions in the build trust report. Check ordinary bodies, callers, ownership and permission transfer. Track Try adoption and early-exit cleanup with RFC 0002.

Use stand-alone client types and incorrect programs to check each feature across its source, Lean, Core and executable boundaries. Option, Result and std::mem implementations belong to the separate library work.

## Remaining work ranked by impact on std

The December 5 ranking uses the library probes on #78 and the implemented
checkpoints on #87 (f21d3525) and #86 (4d82514e). Rank measures the number
and importance of library APIs unblocked. A lower-ranked prerequisite can
start earlier. Example method names identify clients of the compiler work.
The Option, Result and std::mem implementations have separate owners.

- [x] **1. Verify ordinary generic enum contracts end to end.** Close the gaps exposed by proved extraction and by-value methods. Check match-shaped needs and gives, named and inferred constructor evidence about the entry value after moving a non-Copy payload, explicit proof arguments, and checked divergence on an impossible arm. Check is_some, is_none, is_ok, unwrap, get, unwrap_err, unwrap_or, or, and, xor, flatten, ok_or and ok with their published contracts intact. Include exact disequality and constructors with explicit type arguments in cross-type results. An incorrect precondition or returned tag must reject. Direct typed calls and the basic unreachable eliminator already work.
- [ ] **2. Complete borrowed and move-sensitive matches.** Cover nested borrowed payloads, mutable payload bindings, and guards whose failure must preserve a linear value for a later arm. Keep evidence for the actual earlier pattern and guard failures through joins and loops. Finish exhaustiveness for nested alternatives. This supplies the bodies of observers and payload accessors across enum-based libraries.
- [ ] **3. Finish generic std trait operations and models.** Select and lower equality, ordering, and other applicable ordinary std trait members using the actual implementation and its bounds. Complete the needed Model and Snap cases, including generic receivers, aggregates, signed snapshots and model equivalence. Check library-to-library and client calls in both compilation profiles. Reachable declarations, ordinary dictionaries and named supertraits already work in represented cases.
- [ ] **4. Type and execute callbacks and closures.** Check callback arguments, results, contracts and captures, including movement, borrowing and scope. Carry invocation through Core, erasure and both compilation profiles. This unblocks map, map_err, and_then, filter, or_else and unwrap_or_else across Option, Result and iterators.
- [ ] **5. Finish generic and mutable accessors with restoration proofs.** Return fields, active payloads and indexed places from generic bodies. Check typed final values, parent invariants and outstanding permissions at release through nested calls, branches and loops. Reject stale proofs and overlapping edits. This is the compiler foundation for get_mut, insert, get_or_insert and mutable collection indexing.
- [ ] **6. Return first-class references with the input lifetime.** Connect checked selector execution to source and lowering for fields, active payloads and bounded elements. Preserve the precise subplace, capture and key. A client must be able to store the result and use it with the original Alive(k). Check both as_ref and as_mut, including exclusive access and restoration for mutable views. Scoped element access already runs, and Lean models first-class projection.
- [ ] **7. Generalize permission contracts and resource laws.** Carry user-defined permissions and checked resource laws through needs/gives, ordinary mixed data and permission arguments/results, fields and control-flow joins. Check generic Token operations, associated permission requirements, Fungible evidence and unique determination of implicit needs. This is shared infrastructure for iterator needs, scopes, allocators and lifetime-backed APIs. Coordinate #86 with #46/#50.
- [ ] **8. Dispatch using through Scope, Lend and LendMut.** Resolve enter/exit as ordinary trait methods, check the yielded pattern and pinned token, and clean up on every applicable exit. Erase ghost types and computations by the general rules. Exercise a user-defined non-lifetime scope with observable cleanup alongside shared and mutable lending.
- [ ] **9. Execute Iterator and IntoIterator loops.** Lower the loop to the selected conversion and next calls. Cover owned, shared and mutable heads, wrapped receivers, lifetime-indexed associated iterator types, iterator permissions, pattern binding and cleanup on break, continue and return. Owned-head trait selection and item inference already work.
- [ ] **10. Finish the lifetime resource lifecycle.** Make End return first-class death evidence, execute Lent and reclaim with the latest contents, and migrate Lifetime and Alive to the general resource machinery. Check wrong-key and double-reclaim rejection. This matters for owners that lend storage and then recover it. Much of the representation migration is transparent to ordinary shared readers.
- [ ] **11. Admit scoped trusted proof assumptions.** Subject to RFC 0011, elaborate assume!(P) and assume!(_) to a checked, erased proof site owned by the exact trusted body. Replay authority on saved Core and emit the proposition, reason and provenance for the trust report. This unblocks trusted low-level implementations. Package trust authorization belongs to the build driver.
- [ ] **12. Implement Try once RFC 0002 is settled.** Lower the approved branching and residual conversions and check ownership, facts and cleanup at early exits. This enables ? and try blocks for clients of fallible APIs. Libraries can already express the control flow with explicit matches.

After #87 the owner initially selected the implementation order **3, 1, 2, 5, 7, 9, 4, 6, 8, 10, 11, 12**. The numbers above retain their original meaning.

Following the second #78 report, the owner authorized prioritizing the
complete Option/Result API. The working order is **1, 2, 3, 4, 5, 6, 7, 8,
9, 10, 11, 12**. Finish the contracts on already-executable observers and
by-value methods first. Then check move-sensitive and borrowed payload
matches, followed by comparison dispatch. Callbacks unblock the transform
and fallback families. Mutable accessors and first-class reference returns
unblock insertion and borrowed views. Pull forward the permissions and scope
operations needed to validate those views, including exclusive views under
the accepted reference rules. Full iterator execution follows. Take/replace
also depend on the separately owned std::mem::replace in #88. Check its
mutable entry/final contract with a stand-alone exchange client under items
1 and 5. RFC 0002 remains proposed; revisit item 12 as soon as its decisions
land. Library completion requires the relevant APIs to run with contracts
present and their negative clients to fail.

Each item requires a positive source client and a rejection that exercises
its guarantee, the applicable independent Lean checks, source-level diagnostics
for newly covered failures, and execution in the affected profiles and backends.
Keep performance measurements with changes to measured stages. Use the library
clients to track which API families actually become usable.

## Log

### 2026-12-05, owner requests foundational compiler work

Carry these projects through in dependency order. The first match implementation can reuse the independently reconstructed enum-arm equation in the existing checked logical eliminator.

An arm-head identifier followed by a single colon is unambiguous in the current grammar. A path uses a double colon and a field pattern consumes its colon inside braces. The first implementation binds the existing constructor equation for explicit, unguarded enum variants in logical matches and runtime body certificates. Remaining work includes guarded and nested patterns, failure evidence for earlier arms, and borrowed matches.

The Lean ordered-match model records each earlier arm's actual pattern and guard observation and threads guard effects to the next test. Its selection carries a proof of failure at each step. A checked example reaches a second arm with the same pattern after the first guard changes state and returns false. Connecting this model to compiler-generated decision trees and source proof search is outstanding.

Runtime Boolean matches lower their literal and wildcard patterns to Core conditionals. Guards run in source order, and the false edge carries the observed Boolean fact into the next candidate. A regression exercises a failed guard that changes a later guard's result. A by-value enum case binds its payload once and tests the relevant flat variant and wildcard guards in order. A name on a flat Boolean literal or enum variant denotes its checked pattern equation in the guard and body. Separate arms testing the same tag may give that equation different names. The selected body also has the guard outcome. In the unguarded enum path, earlier wildcards and duplicate variants take priority over later arms.

The Iterator and Consume declarations now live in std::iter. Both resolve as source traits and type-check with the shipped library. This step does not yet provide the callable protocol for a for loop.

The trust authority for source assumptions is tracked in [trusted-body-assumptions.md](trusted-body-assumptions.md). The proposed operation checks an expected proposition, and the executable implementation remains subject to the ordinary ownership and call rules. The existing shared projection API issue tracks the recommendation of a single checked selector that keeps the original lifetime key, including a proof of the active variant or element bound when applicable.

Lean now derives a typed requirement from the actual operands of an ordinary direct Core call. A certificate proves that requirement and then checks the continuation under the callee's guarantee. A callee can use its own entry requirement, indexed by its entry arguments, even after a local changes. A separate contract test checks an entire group of internal direct-call bodies, rejects an unmet call, a stale entry fact and malformed declarations, and runs in CI. Production Core admission, the Rust checker, source translation, generic and indirect call paths, loops and mutable finals still need integration.

Production Rust and Lean Core admission now read the optional typed requirement on an ordinary function's declaration. Both check its type even when unused, check the proof at the actual arguments of every represented direct call, and allow the callee to use its entry premise. Five generated Core fixtures cover acceptance and rejection through the normal admission path. This first group is internal, closed and loop-free. Source translation, generic calls, mixed resource contracts and mutable finals remain open.

Ordinary source contracts that use a logical declaration in a proof requirement now use the typed translator. Direct callers get certificates even without a written postcondition. A source regression uses an opaque logical key in both contracts. Passing 7 succeeds, passing 8 fails, and returning 8 independently fails. The first source path covers straight-line returns in the direct-call group. Scoped proof statements, mutable finals, mixed permissions and generic requirements need further implementation.

Core checks caller coverage at the call itself. Unrelated ordinary functions can keep their existing bodies without a typed certificate. The model and fixtures include a library with such an unrelated function. A caller of a requirement still needs a certificate covering that direct call.

Typed proof statements can use a function's entry requirement. The scoped planner checks an implicit call requirement before binding its result and guarantee, and rechecks the erased plan against the Core goal. A regression uses an opaque proposition to distinguish same-block evidence from a discarded inner-block fact, including two arms that each learned the proposition. A call inside the arm that learns the proposition accepts. Both Lean and Rust reconstruct the direct-call and entry obligations.

The direct-call requirement is taken from the selected Core declaration in both checkers. Packages can also contain generic definitions and scopes. Generic callers must prove the requirements of ordinary callees at the actual arguments. A requirement on a scope hook still needs a scope certificate.

A free generic function may now declare typed proof requirements using its parameter models and declared logical trait evidence. Generic and concrete callers check the instantiated proposition before using its result guarantee. Development dictionaries and release specialization both use the checked declaration. Lean derives the same obligation independently. Regressions cover the wrong argument, requirements without a written guarantee and an ordering law that applies only to the diagonal pair.

Typed guarantees now distinguish mutable parameters’ entry models from their final models at return. Direct calls on whole locals update each mutable argument before assigning the call result. Regressions cover two reversed arguments, a stale caller proof, a wrong final store and a result assigned over a mutated argument. Projected borrows and restoration at accessor release remain open.

Shared permission arguments and typed proof obligations now coexist on direct calls. The source example borrows Alive under its selected lifetime key and proves a separate proposition about its integer argument. A permission-only needs clause leaves the typed predicate absent. Handwritten Core examples check the same separation for a user-declared Ticket, including missing and wrong-index permissions. Mutable or owned permission channels, permission-dependent proof terms and accessor restoration remain open.

Trait member proof requirements use the public substituted contract at concrete and abstract calls. Both Core checkers validate the requirement on unused abstract declarations and independently check each default or implementation body. A missing or different requirement in an implementation rejects. The executable example forwards a call through an abstract bound and proves a guarantee using the member’s entry requirement.

Loops can now discharge typed requirements at repeated calls and use their own entry premises on the original parameter values. Both checkers derive the premise before introducing the call’s result or guarantee. Wrong initial values and stale proofs after a loop-carried mutation reject. Mutable reference formals and mutable call effects inside typed loops still require separate support.

Loop certificates now track mutable formal values at each return and whole-local mutable arguments at calls. The loop effect analysis counts these calls as writes when deriving invariants. Tests distinguish an early return from a break followed by a return, reject a stale entry model on the backedge and invalidate old values even for a mutator with no guarantee. Projected borrows and accessor restoration remain open.

The parser recognizes both `assume!(P)` and `assume!(_)` and preserves their exact source ranges. An ordinary function named `assume` remains callable. Resolution diagnoses attempts in contracts, ordinary functions and closures, including a closure or ordinary local function inside a trusted body. Even a site owned by a marked body still rejects pending scoped Core admission and the trust decision in RFC 0011. No proof is manufactured in this frontend step.

By-value integer and character literal matches capture the scrutinee once. A failed guard may change the source variable, and later arms still test the captured value. An integer arm can use its named pattern proof in the guard or body. The certificate derives it by applying the equality primitive's positive implication to the observed Boolean result. The negative implication justifies excluding that integer in a fallback. Source tests reject a proof about the wrong integer and use after a write. Signed and unsigned integer proofs use Int and Nat respectively. Character matching executes, but a typed proof over a character still needs a character model. Borrowed and nested patterns and checked divergence remain open.

Boolean, integer and character literal/wildcard matches now read a borrowed scalar place in its requested mode. With no bound payload alias, the guard or arm can replace the whole mutable place. Later patterns test the captured value. A name on the pattern equation denotes a proof about that value. The shared and mutable cases use the same place and overlap checks as borrowed call arguments. Aggregate payload aliases and borrowed match expressions that yield places still need Core support.

Both Core checkers now require one arm for each enum variant. Repeating a tag cannot conceal an omitted variant, even when the number of arms matches the declaration. An extra duplicate after exhaustive coverage also rejects. This applies to compiler output and imported Core.

The executable Lean model now checks a borrowed enum discriminator without moving or copying the value. A tag-only arm binds no payload and keeps the existing obligation to consume or restore the parent. Shared and exclusive access check the current holds, even when the arm has no writes. The model tests a live non-discardable payload, repeated inspection and reversed arm order. Source lowering, Rust admission, checked pattern equations and payload aliases for borrowed enums remain open.

Rust now admits the same tag-only borrowed enum case as Lean. Runtime IR verifies that the place has enum type, the tags cover it exactly, and no arm reads a payload binding. C, Cranelift and LLVM load the discriminator from the original place. The dictionary callback reads the tag from each instantiated layout; the specialized version retains the same operation. Two handwritten Core programs execute on all three backends in both profiles. One preserves an owned linear payload for later consumption, and one inspects two generic layouts. These are Core clients. Source dispatch, borrowed pattern proof equations and borrowed payload aliases still need implementation.

Source matches on shared and mutable enum places now dispatch once when the patterns bind no payload. Failed guards keep their writes and later arms still test the captured tag. The source fact overlay preserves the access mode, place and arm bodies through cleanup and generic preparation; changing the mode in the overlay rejects in both checkers. The accepted whole-place replacement example now reaches Core admission. A source executable observes by shared borrow, replaces the scrutinee in a failed guard and later reads the new payload by value. Named constructor proofs and payload aliases on borrowed enum patterns remain open.

A borrowed enum arm can now name the equation for the value observed at dispatch. Both proof checkers quantify over every constructor field, including hidden fields of a generic linear type. These fields are available only in the branch proposition. They introduce no runtime locals or copy obligations. A failed guard may replace the scrutinee, and its original equation cannot establish the contents of the replacement. The source fixtures also exercise continuing joins and a generic loop. Named payload aliases and nested borrowed patterns remain open.

A trusted marker on a source body now preserves its typed requirements and guarantees. The caller must prove the requirement and the body must prove the guarantee. Only a bodyless trusted binding takes the separately validated intrinsic path. This fixes contract checking for existing marked functions and introduces no trusted proof site.

A by-value match on an enum place now reads the tag when every arm binds no payload. This preserves a generic linear input across the match, even when an arm names the constructor proof. A value-producing scrutinee still evaluates exactly once. A moved place cannot be inspected, and binding a payload by value through a shared parameter still rejects. Mixed arms that move a place only on some paths, borrowed payload aliases and nested patterns remain open.

Flat unguarded value matches can transfer a non-Copy enum place in a binding
arm and keep it in another. Rust and Lean check the move on the selected
arm, then apply their ordinary join and return checks. A constructor proof
name does not move the subject. A generic source loop checks both retained
and moved paths, including a rejected proof that reads the original after
the move. Mixed guarded patterns, nested matches within patterns, and
borrowed payload aliases remain open.
Mixed matches with a named fieldless constructor retain their existing
lowering pending [the fieldless constructor decision](nullary-enum-pattern-consumption.md).

The resolver validates the written reason on a checked source body too.
Empty and whitespace-only strings reject after escape decoding. This also
applies when the body has no assumption sites.

The written empty type `!` now reaches both frontend type checkers and Core.
A non-returning expression can supply an expected result. A returning value
cannot supply `!`, and an empty component does not make two aggregate types
interchangeable. The elaborator uses an internal enum with zero constructors.
A call producing that type ends its path with an empty case. The executable
fixture also contains empty matches on an owned and a shared empty place.
The library function eliminating a proof of `False` still needs its proof
argument carried into a checked Core elimination.

In pure logical code an empty match on a proof of `False` now elaborates
to the existing checked eliminator at the result's universe. In an ordinary
runtime function, by-value proof parameters contribute caller obligations
alongside written proof requirements. Named parameters refer to the corresponding
entry proofs, including when there is more than one proof parameter. A direct
call can supply a proof hole. Explicit call witnesses, trait-member proof
parameters and runtime empty elimination still need integration. The executable
and test launchers both reject entry signatures with an erased proof requirement.

The ordinary source body of `std::ops::unreachable(p: @False) -> !` now
eliminates its actual argument. The typed Core terminator requires a proof
of the built-in `False` at that point, even in saved Core. A direct call can
supply a checked proof hole. The argument erases in both build profiles.

Ordinary direct calls now accept explicit proof expressions, including
`unreachable(p)`. Each written witness checks against its component of the
callee's requirement instantiated with the actual Core arguments. Holes and
a separate written requirement are still discharged individually. A wrong
witness rejects even if the caller holds the correct proof under another
name. Coverage includes named entry proofs, proof expressions, selected
branches, a shared join and a loop exit. Proof arguments erase in both
profiles. An immutable entry witness keeps its original proposition across
later argument evaluation. For other expressions, retaining their proof
across an intervening runtime computation still requires capturing the
witness at its source evaluation point. These calls currently reject.

When evaluating a later runtime argument emits code, an earlier explicit
proof expression with an inferable proposition is now checked at its own
source position. Its checked value crosses branches as private evidence
for that argument. A later mutation cannot retarget the witness or discharge
an earlier obligation. Other arguments and subsequent code cannot use the
capture as an unnamed fact. A constructor requiring an expected proposition
at an earlier evaluation site still needs contextual inference.

Typed caller obligations propagate along direct call edges, including cycles.
A promoted caller that declares its own requirement propagates it to its
callers. A source contract that names the built-in False through an alias,
or explicitly captures a model in a requirement or mutable guarantee, now
uses its typed predicate. Closed natural inequalities in these contracts
use a checked induction proof of x <= x + d instantiated at d = y - x.
This proof has constant constructor depth in the size of the numerical gap.

The independent Lean resolver now checks declaration reasons and the lexical
boundary of both forms of `assume!`. Reference comparison checks each P0115
site's byte offset and its owning marker, including the absence of a marker
in a contract, an ordinary nested function or a closure. The resolver still
rejects all such sites pending checked Core admission and RFC 0011.

Resolution now distinguishes a trusted C header declaration from a source
function with a checked body. Top-level imported declarations bind names in
their enclosing module. Their trust reason applies to the external contract
and supplies no lexical authority for a source proof assumption. Rust and
Lean compare those bindings and diagnostics. Executable C import binding
and its downstream trust report remain separate from this name check.

Only a valid source trust marker identifies an assumption's owner. An
explicitly marked local function owns its own sites. Returning from that
function restores the outer owner. An invalid reason grants no ownership.

A use of a standard-library proposition or one of its arms now selects the
resolved source declaration, including through an import alias. Its arm
types and predicates bring in the propositions and logical helper bodies
they reference. The ordinary proposition and proof checks validate that
closure. Sealed `Dead` follows the same selection rule. Unused library
proofs are outside this compilation.

Standard-library structs, enums and their variant constructors now select
their resolved declarations, including field and payload type dependencies.
An ordinary aggregate containing an applied generic type uses the same
prepared type for its fields, enum payloads and local variables in Rust Core.
A source fixture reads both kinds of payload in a generic function and
dispatches on the shipped `std::cmp::Ordering`. Selecting std trait
implementations and their supertrait evidence is still open.

A call to an inherent std method now selects the actual method identified
by type checking. Its body can call another inherent method, including a
private helper in the same module. Uncalled methods remain outside the
selected program. The source regression makes an invalid method reachable
through a public wrapper and checks that its own false guarantee is diagnosed.
Trait implementations and supertrait evidence still require separate work.

Packages can implement a selected standard trait under an import alias and
call its checked member through an abstract type bound. The selected trait
supplies its own signature and member guarantees. A wrong result in the
package implementation rejects in Core. The optional-equality litmus still
requires supertraits, Model and operator lowering. Selecting its actual std
declarations exposes those unsupported forms.

When a generic call needs a concrete std dictionary, type checking records
the chosen source implementations, including dictionaries that discharge
their bounds. Elaboration follows these declarations from reachable bodies
and checks their methods. For example, Read for Wrap<Device> can use Raw for
Device without compiling Raw for an unrelated type. Core independently
resolves each requirement again. Removing the Raw implementation from saved
Core rejects in both checkers. Qualified calls and inherited default method
bodies follow the same checked source declarations.

Named supertraits now reach Core as typed prerequisites. In a generic body
bounded by Child, a qualified call to a method of Parent<A> can use that
inherited application. A different A still rejects. A std implementation
taking its parent witness from another std implementation retains both
declarations. Both Core checkers reject a saved program with the parent
removed. Qualified lookup is covered in both frontend references.
Short lookup of inherited members and Self class prerequisites remain open.

Resolution now preserves the exact expression, owning function declaration
and written marker of each candidate assumption in its source file. Ordinary
nested functions, closures and contracts acquire no such entry. The independent
Lean resolver derives the three syntax nodes as well. This supplies source
identity for later typed elaboration. A candidate entry grants no proof.

Short static and receiver calls now follow the named supertraits of declared
bounds. Reaching the same application along both sides of a diamond gives
one candidate. Reaching Raw<u32> and Raw<bool> gives two, even with a known
result type. Both frontends check termination of the reachable trait headers
before expanding applications. The source execution fixture passes a borrowed
receiver through the inherited dictionary in development and release builds.

For a proposed assumption site, the Lean and Rust proof models now check the
continuation as an ordinary conditional proof P → goal over the site's local
telescope. The explicit proposition and contextual proof type must agree up to
definitional equality. The hole form requires a contextual proposition. The
result still requires a proof of P. Introducing P at an authorized source
site, replaying that authority on imported Core and recording its trust
dependency remain separate admission work under RFC 0011.

The frontend checks comparisons on type parameters and associated types against
their declared ordinary bounds, including named ancestors. A comparison trait
alias keeps its std declaration identity. A same-named trait from a user
module supplies no built-in operator. The Lean reference now compares these
verdicts; executing the selected standard comparison still requires lowering.

Calls that pass bare type parameters and require only Copy or Discard now check
those classes from the caller's parameter declarations. Resolving unrelated
trait implementations previously hid missing class evidence in this path.
The operator fixtures check both rejection cases and the successful call
through an inferred type argument. Both frontends now compare that function.

Logical expressions and typed contracts now elaborate P <==> Q as a pair of
implications. A Boolean operand means that its captured value equals true.
A caller can use either implication, including in its own typed guarantee.
An unmet biconditional at a call rejects. Both Core checkers reject a saved
definition with only one direction. Standard PartialEq still needs the
declared equivalence of ModelOf<Self> and support for Model's associated
result type; logical equivalence of an arbitrary model is not sameness.

Logical signatures can now name unsigned integer snapshots. Their checked
type contains the mathematical value and a proof of its selected width's
upper bound. Passing a plain Nat or a snapshot with another bound rejects.
Snap<usize> uses the compilation target. Boolean values, Nat, Int, Prop,
proofs and Copy logical type parameters keep their logical representation
in snapshot annotations. These are types in signatures. Capturing an integer
from a live place still needs range evidence at the read. Generic Snap<Self>
for a runtime receiver, signed and aggregate snapshots, custom Model
implementations and declared model equivalence remain open.

For every width, Lean proves that converting between the unsigned Core
certificate and the reference model's finite integer preserves the value in
both directions. This establishes the representation used in signatures.
A live-place capture still has to supply the particular value's range proof.

In typed proof expressions, `snap!(place)` now reads a Boolean or unsigned
integer from the current model of a binding or visible field. The source type
determines the snapshot representation. For an unsigned integer Core checks
that the captured value and its range witness belong together. A later write
needs evidence for its own value. Boolean snapshots can appear in requirements
and guarantees, including a requirement on a nested field. These captures
erase. A runtime path that lacks implicit integer range evidence still needs
a provable bound in the current context. Transporting a snapshot as an
ordinary erased local, signed and aggregate captures, and generic runtime
receivers remain open.

The built-in expression `final!(flag)` names the final model of its mutable
formal in a typed guarantee. `snap!(final!(flag))` snapshots that final value.
The entry value, final value and returned value remain separate binders even
when all three have type bool. A caller with just a local `prove` can use a
callee's typed guarantee, including a final integer value. Capturing a final
value in a requirement, in an ordinary proof in the body, or from a shared
formal rejects. The existing resolved function spelling still works on this
branch. Final snapshots inherit the currently implemented scalar snapshot
types and range-evidence limits.

The built-in expression `model!(place)` uses the same current place model as
implicit capture. A source helper named `model` can coexist with the bang
form. Typed requirements, guarantees and local proofs use this expression on
generic values, visible fields and mutable finals. Field lookup on
`model!(final!(x))` uses the original aggregate declaration for visibility and
the final value for projection. A whole-record replacement is covered. The
typed runtime-body checker still needs to reconstruct the containing model for
an assignment to an individual field. A private field, computed non-place
or stale proof remains unusable.

A typed guarantee can now describe an assignment to one field of a mutable
record. During Core unpack/pack, a move empties its particular slot. Packing
requires every slot to be filled. Only then can a proof use the new whole
record. Untouched fields retain their entry values, including a generic
payload with no Copy or Discard bound. The source fixture sets a flag, proves
its new value, and consumes its linear sibling through the updated record.

The Rust and Lean symbolic checkers follow straight-line field transfers
on one open record at a time. They reuse the unchanged suffix of its model.
Nested edits, control flow or calls while a record is open, and the separate
loop-proof traversal still need coverage. Ordinary Core ownership and
invariant checks apply throughout.

In a pure logical function, `snap!(n)` on a parameter of type Nat, Int or
Prop returns that logical value. The same holds for a proof parameter, an
existing snapshot and a type parameter with Logical and Copy bounds. The
elaborator consults the parameter's source declaration. A runtime u32 whose
model is Nat still needs range evidence to construct its snapshot, and a
captured proof retains its original proposition. This covers named formals;
aggregate captures and general erased local bindings remain open.

For an owned loop head, Rust and Lean now select the standard iteration
trait by declaration identity. An Iterator supplies Item directly. Otherwise
a Consume implementation supplies IntoIter and its Iterator supplies Item.
The evidence check precedes projection. The loop body receives that type,
including an abstract associated type in generic code. A same-named trait
or an implementation with unmet bounds cannot authorize the loop. When
both protocols apply the direct iterator wins. A block used as the head
and the subsequent loop body are checked at their own positions.

The owning protocol is still declared as Consume. A client can import it as
IntoIterator. Borrowed heads and source queries outside the represented
generic fragment still lack complete frontend checks. The equivalent explicit
next call currently reaches P0300 for the shared permission Self::Needs.
Checked permission lookup for that associated type and executable loop
lowering remain open.

Shared, unnamed permission tuples now elaborate for unit and resolved Alive
components. A nested tuple retains the declared lifetime key and source order
of each shared need. A caller may satisfy two positions from one shared
permission with the same key. Missing or different keys fail lookup. Unit
contributes no permission slot and leaves adjacent proof obligations intact.
The independent Lean Core checker can replay the emitted permission and scope
metadata. Named tuple bindings, other permission carriers and generic
associated permission requirements still need representation.

The proof-control comparison now reconstructs the Core point for a proposed
assumption before checking the explicit or inferred proposition. A fact about
a call result fits after the call and fails before it. On success, Rust and
Lean must return identical conditional proof terms, including for a premise
of False. These terms still require a premise. Source admission and emitted
trust evidence remain pending under RFC 0011.

Character contracts and named scalar arm proofs now use the Unicode scalar
value as their Nat model. Runtime comparison checks retain the character
type. Both Core checkers reject a surrogate, a value above U+10FFFF, an
integer substituted for a character operand, and a certificate for the wrong
character. A failed guard may write the place. Its proof still describes the
value selected at dispatch. Nested patterns and borrowed payload aliases
remain open.

Rust and Lean now resolve a block-valued for or using head before introducing
its pattern. A same-named outer value is visible in the head, the body sees
the pattern, and the outer binding is visible again after the block. A using
statement introduces its pattern for the following statements. The iterator
fixture checks that the shadowing body binder has the associated item type.
The generic using fallback now checks a block-valued head and its distinct
body. Two independent type errors in these blocks are both visible. The
general entry and yielded pattern types still need the Scope protocol.

The parser now preserves a braced using in statement position as an
expression statement, including its optional semicolon. A final using can
return the block value. A non-final one runs its body and cleanup, including
on an early return. A semicolon must dispose of the result lawfully. The
execution fixture exercises the existing shared lifetime implementation.

The result of a braced using now comes from its body even while its general
Scope pattern type is unknown. Both frontends use the surrounding expected
type for a tail literal and accept divergence inside the body. They reject
a Boolean tail where an integer is required and a normally returning Boolean
in a non-tail scope without a semicolon. Checking the body's result does
not establish that the head implements Scope.

Block-valued conditions now use their syntactic position in runtime and
proof-valued if expressions and while loops. Proof-export coverage includes
the entire condition and counts only result branches as exported leaves.
The guarded match fixture combines a failed guard, a named equation and an
effectful loop condition. When reconstructing a source branch after a join,
both proof models abstract the tested value and retain the actual Boolean
constructor. A separate source capture with the same value can no longer
replace that constructor in the guard equation.

Named parameters in a callback type are visible to later parameter types
and its result. The closure's own parameter shadows an outer lifetime key
in those positions. A forward reference, a duplicate binder in the same
signature and a use after the signature all reject during resolution.
The Lean resolver now tracks the same order independently for callback
types, closure patterns and quantifiers. Calling and lowering typed
callbacks and validating their captures remain open.

Scalar literal patterns are checked against the scrutinee type in both
frontends, including nested scalar patterns. A signed minimum is a single
literal. Unsigned negation rejects even for a zero pattern. An integer outside
the scrutinee's range rejects before lowering. This type check does not
establish exhaustiveness or imply that every nested pattern lowers.

A declared enum with no variants can be eliminated with an empty match on
an owned or borrowed value. Core still requires an arm for each actual
constructor. Rust counts constructor coverage by the receiver's declaration
and variant index. A same-named variant of another enum cannot cover it.
The independent Lean frontend now compares P0214 for flat match coverage,
including guarded arms and patterns covering only some payloads. Combining
refutable payload patterns into an exhaustive partition remains open.

A bare identifier inside an enum payload or proposition witness can resolve
to a constructor or constant. The runtime and proof elaborators now consult
that resolution before binding a local. Previously, matching a present
payload against a nested absent constructor could take the absent arm.
Unsupported nested tests reject before Core emission. A local that shadows
the constructor still binds normally. Executing general nested patterns and
providing their refined arm evidence remain open.

An owned enum value or a Copy enum place can now test the constructor of
one payload field in each outer variant. Tests support both qualified tags
and resolved bare constructors. The emitted inner case borrows the extracted
field to inspect its tag. Guards run only for matching rows, once per
candidate in source order. Both frontends recognize exhaustive unguarded
coverage of that field, including a generic field instantiated with an enum.
Tags in different fields or rows requiring a guard do not establish coverage.
Borrowed payload projection, binding the contents of an inner constructor,
and composing its equation for a named arm remain open.

A name on a represented nested runtime arm now denotes the refined outer
equation. It can be used in the guard or body. The elaborator transports
the outer constructor equation along the checked inner equation with Eq.rec.
The telescope identifies the captured field and the version selected by the
match. Replacing an equal-typed sibling, claiming another tag or using the
equation about an overwritten place rejects. Both levels of case and the
transport are checked by the existing Core rules.

The Lean runtime type reference now visits the rest of a function containing
either form of `assume!`. Both frontends report a wrong runtime return type
after an assumption. Proof typing and lexical authorization are separate
checks. The resolver continues to reject both sites in the source regression
pending RFC 0011 admission.

An owned match can bind a field inside a nested Copy enum. The compiler
checks Copy for the actual instantiation of the outer enum and retains its
captured field for guards that bind the whole field. The inner case supplies
the checked payload to the named pattern proof. An equal-typed outer field
cannot replace the inner binding in that equation. Moving out of a nested
non-Copy enum and borrowing its interior still require separate lowering.

A guard that mutates its by-value Copy pattern binding now sees its own
local. The selected body sees the updated local. If the guard fails, the
next arm binds from the original captured payload and observes any writes
to outer state. Previously, assigning 7 to a binding of 42 in a failed
guard could make the next arm return 7. Named equations still describe the
value captured at dispatch. The Lean ordered-match model tracks the captured
payload, final arm locals and outer state separately.

A guard that uses a non-Copy payload inspects it under a shared Core hold.
The hold ends before the selected body and on early return. Changing or
moving the payload during the guard remains unsupported. Taking a shared
borrow in the guard and consuming the original payload in a later arm works.

A nested pattern on an owned value can transfer non-Copy contents when its
tag selects one unconditional candidate. Core moves the captured inner enum
only on tags with payload bindings. A fallback that binds the whole inner
enum retains it. The generic execution fixture transfers a !Discard ticket
by each path. A competing guard on the moving tag still needs a later move
point; the current elaborator rejects that case.

The Lean interpreter now retains the complete storage address of a hold
across a projection and a call. Taking a second field through an alias of
the first field used to stop interpretation of admitted Core. Actual field
writes now reach the original record. Element and slice reborrows retain
their original bounds and captured indices. Rust erasure captures the address
at a projected hold so that subsequent field accesses and calls reach the
same storage. Borrowing an enum payload needs an address for the selected
constructor field and corresponding Core authority.

An indexed hold captures the logical values of its index and range bounds.
Both Core checkers use those values for overlap checks, and a mutable
release updates the original element or range in the current aggregate.
Previously, after holding element zero, assigning two to the index local
could authorize another access to zero and a false proof of a write at two.
The Core fixtures exercise both rejections and the corresponding valid cases.

Indexing an array or taking a range reads the index locals. An exclusive
hold on an index permits that read through the held name. Using the
original index local directly while exclusively held rejects, even if the
array itself is freely accessible. A borrowed record field can supply an
index. The runtime IR loads its integer value through the held address.

Nested arms for the same constructor can share a moved non-Copy payload
across guards. Each guard using the linear binding receives a shared hold,
and the selected body takes ownership. A different constructor can retain
its whole value. A guard followed by an arm that needs the same constructor
whole still needs a borrowed projection before the ownership decision.

A shared enum match can now bind the selected payload by reference, including
a nested constructor. Each binder is a checked shared hold on the observed
parent and variant field. A guard can read a linear payload. Releasing the
holds makes the original value available to its owner. A named constructor
proof describes the observed field value. Core rejects moving the held
payload, an exclusive reborrow, replacing the parent, and joining holds
from different variants. Development dictionaries and specialized code
take the address of the selected field using its actual layout. The tests
cover linear, scalar, padded and zero-sized payloads. Mutable payload
aliases, place-valued match results and a guarded owned payload with a
fallback that needs the original whole constructor still require work.

The local assumption continuation can pass its proof to an ordinary logical
helper. Both models check a conjunction over a captured call result: selecting
its first conjunct proves the requested result; selecting its second fails.
CI now executes the Lean proof-control suite that checks this boundary.
The checked term still requires its premise.

An unguarded nested match can consume a non-Copy local directly. The
elaborator applies the existing Core move rule separately to each outer
variant. For example, a Boxed arm may move a nested ticket while a Direct
fallback can still pass the original delivery to a second match. Reading
the whole delivery in the consuming arm rejects. Retaining the whole
place on some inner tags of the same outer variant needs later projection
before the ownership decision.


The build driver now enforces version-scoped dependency trust approvals
before loading cached frontend results. A trusted C import keeps its
external declaration identity. Source assumptions retain a distinct
lexical owner and continue to require Core admission. Cached function
bodies retain their selected trait implementations, propagated proof
requirements and use of the empty enum representing the never type.

Manifest packages can import std::IntoIterator directly. It is a
public re-export of Consume. Implementing either spelling supplies the same
conversion and loop item type. Two implementations for the same receiver
overlap. Loose-source clients can import Consume under the local name
IntoIterator. Executable for loops still need associated permission
requirements and call lowering.

A trusted C header function must be a runtime declaration. The independent
Lean resolver now rejects a bodyless logical declaration at its trust marker,
as the compiler already did. The same fixture accepts a bodyless runtime
import and rejects an assumption in an imported contract.

The resolver checks C header provenance even inside a source block. A
function written inside the import cannot own an assumption, including a
marked function nested inside a purported imported body. A later assumption
in the enclosing source body still belongs to its own declaration. Rust and
Lean agree on these owners and diagnostics. A trusted block-local runtime
import still needs a module-scope binding.

A method's explicit receiver and its owner now have separate frontend
types. Previously a method of Bag written with self: Handle could return
self as a Bag and accept Bag::method(Bag {}). Both the type checker and
complete source check accepted this program. Both type checkers now
check the written type in the body and at calls, including the receiver
of a qualified trait call. The owning type still selects the implementation.
An executable wrapped receiver requires evidence that its Deref target is
the owner. Elaboration reports this missing check. Borrowing iteration also
needs indexed associated iterator results and the iterator's permission.
For example, with a concrete Bag implementation whose Iter(k) is Cursor,
the type-only pass can currently accept a qualified iter call in a function
returning bool. Full checking rejects the indexed definition. Completing the
borrowed-loop path requires rejecting that wrong result before publishing
the borrowing traits as supported.

When every pattern only inspects tags, a nested value match can keep the
whole linear scrutinee. The compiler releases temporary field holds after
capturing the inner tag and before running a guard. A failed guard may
replace the parent; later candidates match the captured tags and their
bodies see the replacement. Consuming the parent twice still rejects.

A trusted function returning a runtime reading cannot return
`assume!(valid(reading))` in its place. Both frontend checkers now diagnose
that type mismatch at the expression, including `assume!(_)` with a concrete
runtime annotation. The same check applies to ordinary proof and unfolding
expressions. Source admission of a local assumption still depends on RFC 0011.

An owned mutable local can be initialized again after its linear value moves.
The right-hand side is evaluated first, so `x = x` can transfer the same
linear value. The nested-match fixture consumes and restores a local in a
failed guard. Rust and Lean reject abandoning the previous owner's contents.
A rejection first found at Core admission can still surface as P0900 in the
build driver; mapping that rejection to the source assignment remains open.

Nested tag-only enum patterns also work on explicit shared and mutable
scrutinees. The mutable form acquires an exclusive hold on the source
place. Both forms release their temporary holds before a guard can replace
the owner. Shared matches can bind the nested constructor equation. Named
proofs on this mutable path still require typed proof planning for the
exclusive hold and release. Mutable payload bindings remain open.

Typed certificates now track whole-local exclusive holds and reborrows,
including the temporary hold for a named proof in a nested tag-only
mutable match. Releasing each hold restores its latest value to its
immediate parent. A typed postcondition about the old value fails after
a write, and a proof cannot read the parent while the child holds it.
Projected mutable payloads and loop-carried exclusive holds remain open.

By-value Boolean, integer and character matches can use an ordinary binding
as a catch-all arm. It receives the value captured before guards ran. A
successful guard can update its own mutable binding for the selected body.
A failed guard keeps its writes to outer locals, and the next arm binds the
original value. Binding an explicitly borrowed scalar place remains open.

An unguarded first arm binding the whole borrowed scrutinee now uses the
ordinary lexical place hold. It excludes conflicting owner access even if
the binding is unused. Normal completion, return and break release it.
Typed certificates can read a shared whole-local hold alongside its
parent; releasing one of two readers leaves the other active. A mutable
arm write reaches the parent's final model. A single-expression arm also
ends its unnamed proof facts when dispatch has only one possible path.
Borrowed bindings behind an earlier literal or guard remain open.

Guarded or later catch-all arms of a scalar match can now borrow a local
place. A failed guard releases its alias before the next arm. Its writes
reach the next alias, while literal tests and named equations still refer
to the match-time value. A successful guard keeps the alias through the
selected body. Reading the exclusive parent in that body or guard rejects.
This also covers shared arms, Boolean and integer dispatch, fallthrough,
early return, and break. Ordered borrowing from projections remains open.

A typed proof can now read a shared hold of a field of a whole record.
Its model comes from the actual held field, including when two sibling
fields have the same type. Ordered scalar matches can borrow that field.
A failed guard releases the borrow and preserves writes to a disjoint
sibling. Exclusive field models, projected temporaries and index bindings
remain open. A source proof in a catch-all copied below multiple guarded
literal branches still needs a common proof context at the join.

Generic development bodies can now hold whole locals and record fields by
address. Shared reads and exclusive writes run through nested reborrows,
including an aggregate field and a zero-sized field. Specialization and
dictionary calls both execute the typed generic field-read certificate.
This covers local and field places; general indexed holds remain open.

Ordered scalar bindings can borrow an array or slice element of a local.
Dispatch and later arms use the same saved index, even if a failed literal
guard changes the source index. Bounds and exclusive access still need to
check. Development dictionaries capture the element address when a generic
hold executes; changing its source index cannot redirect later writes.
Typed element models and arbitrary accessor projections remain open.

An ordered scalar arm can hold a direct record field exclusively. Writes to
the alias and a disjoint sibling survive a failed guard. Literal dispatch
continues to use the original scalar. Core checks release on normal and
early exits, including a break that repacks an owned parent. Typed proof
models for the exclusive field hold are a separate obligation.

Typed contracts now follow exclusive field holds through straight-line
unpack/edit/pack sequences. Disjoint aliases can exchange fields; release
restores each current value to its own slot. A generic flag update preserves
a linear sibling's model and permission. Reusing the swap certificate after
restoring an old field instead rejects. Branches inside the open edit and
typed models for indexed element contents remain open.

An open record edit now models multiple shared readers of a field alongside
an exclusive hold of a sibling. Each release ends exactly that reader.
Generic copies through the views preserve the selected field's model; drops
and lexical ends of replaced temporaries are checked. Holding a reader over
a conflicting field write rejects.

A returning scalar match now emits the common suffix of its guarded
candidate lists once. An earlier selected arm returns directly; failing
guards meet before the shared suffix. This removes duplicate proof markers
from returning integer, character and Boolean catch-all arms, preserves
guard effects, and rejects facts available on just one incoming path.
Matches that assign a result and continue, enum paths, and common arms
outside the suffix still need general proof-site handling.

A Boolean decision inside an open record edit now checks each path with
its own field values and outstanding holds. Entering a branch hypothesis
shifts previously written fields, the original record and the generic
model types. Its test can read the current contents of a disjoint Boolean
field, including a write that preceded the decision. The fixture selects between two generic writes,
preserves an earlier sibling write and an untouched field, and uses an
arm-local proof. The development dictionary reads a projected Boolean
through its layout callback. Enum decisions and loops inside an open edit
remain open.

A scalar comparison during an open record edit now introduces evidence about
the operands' current values. Rust and Lean both carry the field slots and
readers under the result and proof binders. In the source fixture a guard on
a rewritten sibling proves what was written. An ordered mutable field match
also proves the same final value after all three arms rejoin. Releasing an
unchanged projection after a failed guard preserves the original slot. This
lets the joined proof retain the original model of untouched siblings.

An implication over scalar captures in a runtime requirement, guarantee or
local proof now uses a typed proposition even without an explicit model
expression. A failed comparison can contradict an implication premise. The
elaborator builds a proof of False from the comparison and the premises
visible on that path, then uses ordinary elimination. Passing the wrong
integer or Boolean at a call, or changing the compared literal, rejects.

Runtime and logical bodies accept the RFC 0006 spelling `prove!(P)`,
including an explicit proof expression after `by`. Both spellings use
the same proof term and scope. The compiler rejects qualified bang forms.
The two RFC package fixtures now run through the driver. It accepts
reflexive equality and rejects the attempt to prove false at the proposition. Bare `by compute` uses checked constructors
for truth, equality, natural order, conjunction and disjunction after
reduction. Local facts or opaque definitions alone cannot supply that proof.
An ordinary function call `by compute(n)` still resolves normally.
Named linear arithmetic remains open.

A nested field path rooted at a shared borrow can be matched without copying
its intermediate records. For example, a generic function taking a
`Ref<k, Envelope<T>>` and `&Alive(k)` can match
`&r.deref().packet.slot` and read the active variant's payload. Development
dictionary callbacks obtain the address from the captured accessor receiver.
Both Core checkers reject a saved accessor call with its permission removed.
The Lean reader now decodes direct and generic accessor holds. Returning
the projected payload as a first-class reference with the original lifetime
still requires a checked Project operation.

The Lean library model now checks Project against the interpreter's storage.
A selection begins at the original address and carries evidence for each
field, active constructor, element or bounded range. The returned view has
the original key and the selected value's capture. If the parent agrees
with storage, reading the projected address yields that exact value.
The lifetime ledger's death evidence rules out a live read of the
projection. This model does not yet admit a source selector or create a
first-class projected reference in generated code.

A shared field and a bounded element can now occur in either order in a
source projection. For example, a generic client can match
`&r.deref().rows[i]` and read the active enum payload, or read a field of
`r.deref().rows[i]`. Development dictionary dispatch uses the saved element
address. Both termination checkers follow a known array's element when
checking its ownership class. A table of finite generic entries now checks;
an array of entries containing the table itself by value still rejects.
Removing the index bound also rejects. These reads occur within the
original hold. Returning a first-class same-key reference remains open.

The executable Lean projection model now replays a field, active payload,
element or range path against the captured parent. It checks that a
selector returned that exact address under the input reference. A sibling
with the same storage root and the same value rejects. Lean proves that
every valid path witness replays, and that a successful result on a
readable input reads the selected capture at the returned address with
the original key. This check runs in the reference model. Source selector
lowering and a first-class projected reference in Core remain open.

Both frontend type checkers now distinguish a result borrowed from a
method's returned place from a field of its owned temporary. If
`owned(&self) -> Packet`, returning `&p.owned().value` as a place rejects.
Changing the method to yield `&Packet` allows its field to be forwarded by
shared borrow. Forwarding an exclusive result requires a mutable place on
each returning arm. Selected method modes are available during lightweight
type checking as well as when the frontend retains the typed body. This
checks result shape and mutability. Proving that a local or alias
originates in a permitted caller root, and executing an ordinary accessor
body through Core, remain separate obligations.

A concrete source function or inherent method with one shared parent can
return that parent or one of its direct fields, including a Boolean choice
between fields. Both Core checkers require each return to select storage
rooted in a shared parameter and to have the declared type. The caller
retains the parent while it holds the result. An unnamed read releases
the hold after its statement. A named borrow through a temporary accessor
keeps that parent until the borrow ends. The Lean interpreter and native
backends return the selected address. The source fixture reads non-Copy
fields without moving them. First-class same-key Ref projection, generic
and exclusive accessor bodies, typed accessor contracts, and returning
through arbitrary nested paths remain open.

A concrete shared accessor can return an element of an array or slice
parameter. The selector can use a literal index or a usize parameter.
Core checks the bound at the return against the actual extent, and checks
the accessor's requirement at the call. A later assignment to the caller's
index leaves the returned address unchanged. A slice with a nonzero
offset yields the element of that slice. A shorter slice rejects a call
whose index would still fit the backing array.

In the Lean Project model, a selector's actual return address now determines
the path relative to the input Ref. Both branches of a checked accessor
are exercised after its frame has returned. The input can itself designate
a subplace. Another subplace of the same allocation with identical contents
cannot substitute for it. Lean proves that an address from any witnessed
selection recovers the same path and capture, and that a successful result
preserves readability under the input key. The interpreter retains each
slice extent on a returned address. A write through a nested slice applies
its offsets to the backing array. For an in-bounds element return, Lean proves
that the interpreter address recovers the exact parameter and relative index.
Source admission and erasure of a first-class same-key Ref projection remain
open.


Signed integer snapshots now pair the signed value with a proof that the
natural stored by its Int constructor fits the selected width. Lean proves
that this certificate and the mathematical signed interval convert in both
directions. This covers signatures and captures whose range can be proved
from the current value. A live signed formal with an unknown value still
needs range evidence at capture. Generic and aggregate snapshots, declared
model equivalence and comparison dispatch remain open under item 3.

On the built-in Nat, Int and Boolean logical carriers the elaborator uses
sameness for equivalence and its logical negation for disequality. A
generic logical parameter or opaque lifetime gets neither operation from
the representation of its values. User-defined equivalence still needs the
selected PartialEquiv evidence.

The Rust and Lean type checkers now filter equality and ordering
implementations by the applied receiver. For example, `PartialEq` for
`Pair<T,T>` admits `Pair<U,U>` and supplies no comparison on
`Pair<u32,bool>`. A fixed `PartialOrd` implementation likewise supplies
ordering only on its matching receiver. This filter handles the ordinary
type arguments represented by coherence. Checking every instantiated
prerequisite and executing the selected comparison remain open.

For a nominal comparison implementation with ordinary type parameters, both
frontends now instantiate its inline bounds at the actual receiver after
type inference. A bound can come from the caller, a concrete implementation,
or component-wise comparison evidence. The operators fixture distinguishes
an absent implementation, the wrong trait argument, missing Copy or Discard,
and partial versus total comparison on floats nested inside aggregates.
Explicit where clauses and logical-index obligations in comparison selection
still need representation. These source checks do not yet dispatch the
selected comparison or establish the implementation's model laws in Core.

An unrelated caller bound no longer prevents a comparison from using
independent evidence. For example, a function bounded by PartialEq on T
can compare two wrappers of u32 even if other PartialEq implementations
are outside the source query fragment. An unsuccessful search without the
caller's assumptions cannot establish a missing requirement. The Rust
size-change checker builds its closure by extending paths with original
edges. Its acceptance criterion and the independent Lean model are unchanged.

The type checker retains the concrete implementation identities used by an
accepted operator, including its nested comparison and named prerequisites.
Repeated uses share entries in the body’s existing dictionary list.
A failed aggregate comparison contributes no partial evidence. Calling
the corresponding method from the lowered operator is still pending.

The second #78 library probe was reproduced with a stand-alone generic
Slot<T> on the foundations branch. Its client of the shared observer returned 42 on
Cranelift in development. Adding the result/tag biconditional produced
P0312, as did the payload-or-default postcondition on a by-value fallback.
A match of Boolean arms in the extractor's needs produced P0200 before
its impossible branch could be checked. These are separate item 1 cases.
Check each with its contract intact, including qualified constructors;
wrong returns and calls without the required proof must reject.

For item 3, a T: PartialEq client using the operator still reaches the
missing operator lowering, and an explicit eq call independently reaches
the missing model equivalence and logical associated-type support. The
compiler now translates exact logical disequality and propositional
negation into a checked implication to False. A Slot<T> model can use
evidence excluding the empty variant. Boolean negation computes by case
analysis. Neither operation supplies evidence of the active tag by itself.

The checked enum-arm equation now rewrites the captured scrutinee to its
actual constructor and payload inside that arm. It is available at both
ordinary returns and local obligations such as proving False for an
unreachable call. The resulting proof terms use equality transport. A
stand-alone client checked a borrowed observer, by-value fallback, flatten,
conversion to a different enum and proved extraction with their contracts.
A wrong Boolean return, wrong payload, wrong tag, weakened extraction
requirement and empty caller each rejected. Fourteen separate Cranelift
development clients called inherent methods shaped like the #78 examples,
including the nested xor guarantee and extraction of the error payload;
each returned 42. The library author's unpublished #78 tree remains a
separate integration check. A contract on get, which returns a borrowed
payload as a place, still encounters the accessor/result-place gap (P0300).

An explicit proof parameter can carry the same Boolean tag proposition as a
needs clause. A callee may use the witness in prove and forward the requirement
to another generic function. Supplying a proof of a different proposition
rejects even when the right witness is already in scope. For shared get, the
next missing Core link is checking a typed guarantee on returnPlace against
the model of the selected payload. The existing executable borrowed-parameter
and field-address examples have value-return contracts excluded by the typed
admission path. Source selection also excludes generic accessor signatures.

The executable Lean interpreter now has a regression for returning a shared
arm alias from an enum accessor. The caller observes its own nested payload
after the selector frame has exited. The two candidate payload fields are
equal in value, so the test also checks the exact tag and field index of the
returned address. Substituting the first field for the second fails the test.
This exercises execution of a hand-written body. Static admission still
requires tying the returned alias to its shared parameter, discharging the
remaining arm holds, and checking the guarantee on that selected place.

Shared accessor bodies may now select a payload from a flat exhaustive
borrowed enum match and return its address. The Lean and Rust Core checkers
require the selected alias and its sibling holds to come from the shared
parameter. They retire the frame's payload aliases before the ordinary
return check verifies remaining ownership and permission obligations. A
by-value parameter cannot supply the returned address. The surface fixture
exercises both constructors and reads through the resulting places. The
current source path covers concrete accessors whose arms each return a
bound payload. Generic dispatch, proof-requiring empty arms and typed
postconditions on place returns remain open for get/get_err.

Generic shared payload selectors now run from a concrete caller. One
source program uses the same selector with a scalar and a struct, retains
both borrows and reads the selected payloads. Development uses a shared
dictionary body and returns the selected address through the call frame.
Release specializes the selector. The Core fixtures admit a borrow of
the caller's payload and reject an otherwise identical accessor taking
its parent by value. Typed contracts on place returns, impossible arms
and development calls to this accessor from another generic body remain
open.

A generic shared accessor can declare a typed guarantee about the value
at the place it returns. The checked two-layout selector now promises the
second field in a Pair and the sole field in a Single. Changing its body
to return the first field of the same type fails the source proof. Core
checks the model of the actual returned place. A shared accessor with a
typed requirement still needs proof support at hold-call sites before it
can be admitted. In particular the empty arm of get remains open.

The stand-alone get and get_err probes now run with both their tag
requirements and their constructor guarantees. A hold-call proves the
requirement on the actual arguments and introduces the guarantee about
the selected value. The empty arm calls the ordinary checked diverging
function. The caller proves two reconstruction equalities while both
borrows are live. Wrong input tags, a weakened requirement that admits an
impossible arm, and an equality using the other returned field all fail.
The acceptance fixture has concrete callers of generic accessors.
Generic dictionary callers, mutable accessors and restoration contracts
remain separate work.

Development dictionary callers now receive the actual place returned by
a body-backed generic shared accessor. The extraction client reads
through generic wrappers at bool and u32 and projects a field of a
borrowed, non-Copy generic record. Release of the view restores the
caller's frame slot. Both profiles retain the accessor's checked
requirements and guarantees.

The item 1 acceptance cases now cover the stand-alone equivalents of the
reported observers, by-value operators, and shared accessors. The exchange
client for #88 also checks the generic replace and swap signatures using a
non-discardable ticket. A generic caller forwards both of replace's
guarantees. Wrong entry and final equalities, and a double exchange that
undoes the promised update, reject. The accepted client consumes each
ticket once and observes the three distinct values after both calls.

Two broader proof cases remain open under items 2 and 5. One probe
destructures a linear record directly in a caller with typed proof sites
and receives P0300. Another asks proof inference to combine the final-value
equalities of two successive mutable calls into one generic wrapper
contract and receives P0312. The individually checked operations and
single-call forwarding above work.

Straight-line consuming record patterns now retain the individual field
values for typed proofs during extraction. A generic client consumes a
non-discardable ticket, proves the copied row equals its earlier value and
returns the seat under its declared guarantee. Rust and Lean Core reject
a sibling-field substitution. The original record remains moved. Loop
proofs and automatic composition across successive mutable calls remain open.

Source exhaustiveness now checks nested enum and Boolean payloads across
sibling fields together. For a pair of Boolean payloads every one of the
four combinations must be covered, and a guarded row cannot be the sole
coverage for a combination. The type checker also handles these rows
inside generic payloads. The independent Lean frontend agrees on the matching
fixture at both target widths. Executing general nested patterns that test
multiple fields still needs elaboration work.

Execution now covers unnamed constructor tests on several sibling enum
payloads. Guards run in source order on the captured tags, including when
a failed guard replaces the original enum under an exclusive borrow. The
stand-alone client checks all four combinations of two fieldless tags,
and then reads the replacement through the original owner. The Lean Core
checker accepts the generated program. Named equations across sibling
tests, bound payloads on that path and deeper nesting remain open.

Tag-only matches can also descend through additional generic enum
wrappers before testing sibling payloads. The included client handles
both an absent wrapper payload and a present pair. Removing the arm for
the deeply nested Right/Right combination is a source coverage error.

The Lean storage model now checks the selected tag and field index against
the current parent for each exclusive payload edit. Its field-update theorem
preserves the tag and every other field. The interpreter-state examples
edit two siblings in either order inside a struct. A wrong tag, bad index,
failed edit or write through the existing shared payload address rejects.
This step covers storage updates. Source pattern binding, exclusive hold
admission and typed proof restoration remain open.

An unguarded flat mutable enum pattern now binds its fields as exclusive
places from source through Rust and Lean Core, dictionaries, erasure and all
three backends. A generic exchange moves a non-discardable ticket from
its variant, replaces it and returns the old ticket. Reading the owner
after release observes the replacement. Ordinary ownership rejects using
the borrowed parent, releasing an uninitialized field and releasing a field
with a live reborrow. Typed certificates for mutable payload finals,
returning a mutable payload accessor, and nested mutable bindings remain open.

The next typed acceptance case adds both guarantees to the exchange:
the entry wrapper equals Full(old), and its final value equals Full(incoming).
The current source checker reports P0300 on this body. Its runtime success
and the storage theorem above cover different parts of that contract.

For an exclusive binding of the sole field of a variant, both straight-line
proof checkers now rebuild the parent model at release from the active tag
and the field's latest value. The generic ticket exchange proves its entry
and final guarantees. A second client proves a match-shaped contract for
writing the payload when present and preserving an empty variant. Swapping
the old and incoming values still satisfies ownership but invalidates the
saved certificate in Rust and Lean. Typed multi-field restoration and
loop-carried exclusive payload holds remain open.

A body-backed generic exclusive accessor can now return the sole payload
of a variant by place. The caller can move a non-discardable value from the
view, write its replacement and release the hold. Reading the enum then
observes the replacement. Both Core checkers require a direct exclusive
formal as the origin. The compiler regression also checks premature parent
access and release without replacement. The first-class typed accessor
contract relating the parent and result at yield and at release is still
open, as are multi-field and nested exclusive accessor results.

Lean now proves the payload address reads the selected value at yield.
For a parent owned by a caller frame, a successful write through the actual
interpreter address leaves the frame holding the same variant with the
selected field replaced. The result holds for any replacement value and
field index. Connecting the source yield and release predicates to these
storage facts in the typed Core checkers remains open.

For a generic exclusive accessor returning a unary variant payload, the
typed predicate now distinguishes four values: the parent at entry, the
parent at release, the field at yield, and the field at release. Lean and
Rust independently derive a body obligation quantified over every final
payload. They reconstruct the final parent from the active tag and that
payload. The source ticket accessor proves both equations. Substituting the
old field for the final one fails. An ordinary caller can execute it. Using
its two guarantees in a caller's typed proof at their respective boundaries
is still open.

The generic exchange caller now proves both its old ticket and the restored
parent from the public accessor contract. The checkers capture the parent's
entry model and the yielded model when the hold begins. At release they
instantiate the guarantee with the latest field and a fresh restored parent.
Weakening the accessor's guarantee or promising the wrong ticket in the
caller invalidates the proof. Exposing yield-only conjuncts while the view
remains live is the next timing case.

While the view is live, a caller can prove a conjunct of the accessor's
public guarantee that depends only on the captured parent and yielded
value. The Core checkers traverse the explicit predicate telescope and
exclude dependencies on either final value, including under local binders.
Reordering the conjuncts preserves the result. Removing the public yield
equation or reading the view after writing a different value invalidates
the old equation. An opaque predicate whose conjuncts cannot be inspected
still supplies its complete guarantee at release.

The generic ticket fixture now includes an empty variant, a match-shaped
requirement on the accessor, a checked unreachable arm, and a caller
forwarding that requirement. Calling it on the empty variant rejects.

An exclusive enum accessor can take owned arguments alongside its parent
and replace that parent before yielding a unary payload. The caller tests
the mutable argument in second position. It writes through the returned
place, releases the hold and reads the new contents. The Core predicate
uses each argument's entry model in declaration order. Promising that
the final field still equals the owned input rejects. After storing Full(next),
the two-variant client rules out Empty by projecting the Boolean tag from
the constructor equation. Lean and Rust check the transport proof. The client
uses a !Discard ticket, explicitly consumes the old empty enum under the entry
requirement, and consumes the original ticket after replacing it through the
yielded place. Calling the accessor on a full enum rejects. Proving
the stronger yield equation relating the reconstructed payload to next
remains open.

After storing Full(next), the accessor can now also prove out === next.
Proof search builds a total observer of the payload from the checked
constructor equation. The caller uses the public equation before writing
through the view; omitting the equation or asking for a different value
rejects. The get_or_insert client still requires conditional initialization
and a yield guarantee that distinguishes the two possible entry tags.

The get_or_insert-shaped accessor now checks its published match-shaped
yield and final-parent equations. On Full it discards the incoming value
using the declared Discard evidence and yields the original field. On Empty
it initializes the parent, inspects the new tag and yields the inserted
field. Clients prove the correct initial field in both cases, replace it
and read the restored parents. Both checkers enforce that a returning
projection comes from the same mutable parent. Claiming the incoming value
on Full or discarding an unconstrained linear payload rejects. A caller can also reuse a restored parent by
rewriting its model using the previous function’s public release guarantee.
Automatic search missed the second yield equation without that rewrite.

Nested Boolean literals now execute in the same pattern matrix as sibling
enum tags. Each branch reads the captured field before its guard. A failed
guard can replace the parent, and the next candidate still sees the original
Boolean fields. A client proves the numeric result for all four combinations
under one match-shaped guarantee and reads the new parent after dispatch.
Proof search uses the captured Boolean guard equations in their branch
scope. Swapping two results or changing the empty-variant result rejects.

A failed guarded binding on a non-Copy enum place used to consume the
parent eagerly. A wildcard could then abandon an explicitly !Discard
ticket. The elaborator now inspects a flat payload by shared borrow,
releases its views, and moves the parent only when the guard selects the
binding. A mismatched tag skips the guard entirely. A caller keeps the
ticket for the wildcard or destructures it in a later unguarded constructor
arm. Core in Rust and Lean rejects a return that abandons the ticket.
The checked source client also proves the returned seat for both variants.
Multiple binding guards, mutable provisional bindings, named arm proofs
on this path, and nested deferred moves remain open.

Several leading binding guards may select different variants of the same
generic enum place. Inspection dispatches once on its tag and borrows
only that variant's payload. The guards can pass a linear field by shared
borrow. Moving it inside the guard rejects. A successful arm may consume
the field, and a failed guard leaves the whole generic enum for the suffix.
Repeated guards for one tag still need ordered selection.

A single variant may now have several leading guards on immutable payload
bindings. Guards inspect the same live fields in source order. Elaboration
records the first successful arm before releasing the shared views, then
moves the selected payload without rerunning the guard. Failure of every
guard keeps the original enum available. The client checks observable
guard writes, skips guards for a different tag and transfers a linear ticket.

A named proof on a flat guarded binding can establish the exact constructor
and payload while the linear parent is still live. Both inspection and the
later move use the same source binding name in their respective Core
branches. A proof naming another constructor rejects. After selection,
reading the consumed parent in a fresh proposition rejects as well.

Unguarded arms can appear between flat immutable binding guards for other
variants. A Desk arm between two Mail guards transfers its ticket directly;
neither Mail guard runs on Desk. An unguarded pattern covering the guarded
tag remains a barrier. The regression checks the order and effects for
both tags and a failed pair of Mail guards.
The named-evidence client also uses the proof object after transferring
the payload. A fresh read of its consumed parent still rejects.

A flat guarded arm can bind its payload with `mut` for the selected body.
A non-Copy payload is still shared during guard evaluation. Its owner can
change the field after transfer. A Copy binding with no uses in its guard
also needs no provisional local. The false path sees both original fields.
Core rejects an attempt to mutate the non-Copy payload inside the guard.
A mutable Copy binding used by the guard still needs isolated storage.

Mutable integer, Boolean, character and unit bindings can have a separate
local during guard evaluation even when the enum place is non-Copy. Each
guard starts from its own original payload. Only the selected body reads
that guard's updated binding. A failed guard's writes to outer places
still take effect. The standalone client tests two mutable guards on a
linear enum, including mutation through a borrowed call. A stale
assumption about the mutated copy rejects in a separate proof case. Float
initializers and mutable guard storage for Copy aggregates and abstract
Copy parameters remain open.

A later unguarded arm for the same variant can bind its own named
constructor proof after a failed binding guard. The two proofs have
separate source scopes and describe the payload visible on each path.
A proof in an ordinary arm for a disjoint tag can still hit P0301
because that body is emitted in both dispatches, and proof replay
requires a single location for each written proof.

Floating-point guard copies now use the same private storage. The initial
value is built from zero bits at the exact source width. The successful
arm observes the negative-zero bits the guard wrote, and the failure and
different-variant paths observe the original positive values.

A mutable guard can also copy an aggregate or a type parameter with Copy
and Discard evidence. The elaborator saves the local in an ordinary
internal Core enum and recovers the chosen value in the selected body.
This uses regular Core variant operations and needs no new trust. Failed
guards leave the original payload live. Aggregate recovery adds a
discriminant test. The checker can verify a proof inside the guard after
a whole aggregate assignment. Proving the same exact aggregate value in
the selected body still needs the guard's path-specific facts.

Equality and disequality on a type parameter or associated type with
PartialEq evidence now retain the standard member's declaration identity
and lower to an ordinary checked Core member call. Inherited evidence
works for dispatch. Both operands are shared borrows, including storage
for a temporary right operand, and a right-side write to the left place
rejects. The focused package fixture uses a checked comparison contract
that compares one field of a linear record. Generic callers can prove the
exported contract and later consume both operands. The fixture supplies
a small replacement for std::cmp. The full standard library still
requires logical model equivalence and the associated Model result.

Nominal equality and disequality also retain the selected PartialEq
member. The comparison checker keeps the chosen implementation at the
root of the obligation, including the concrete dictionaries needed by its
conditional bounds. The package fixture compares nested standard-library
records using a primitive leaf implementation and no comparison trait
import at the client. The separate linear-record fixture checks a
concrete comparison's declared proof contract. The real std comparison
interfaces still need their model relations, including logical models
whose shape depends on a generic receiver's type arguments.

A logical trait implementation on a generic runtime receiver now builds
its model from the implementation's model parameters. Witness formation,
default specialization and projection use the same parameter order. A
Pair with Boolean then integer fields and a Pair with integer then
Boolean fields check separate reflexivity proofs over their second
fields. Treating its two generic model parameters as equal rejects.
This covers structural ModelOf for applied receivers. The standard
library's Model associated result and contracts on aggregate comparison
calls remain open.

Typed calls can now capture a shared record field as the checked model
of that field. The conditional comparison fixture forwards two generic
payload fields to the selected payload dictionary and proves the
aggregate's contract. Replacing the right argument with the left field
in both positions cannot justify that contract. This uses the existing
field projection in both Core checkers. Mutable and indexed projected
arguments still need their own update and bounds rules.
A required proof for a specific borrowed field also checks against that
field. Passing a different field of the same type rejects even when the
caller has the proof for the intended field.

A trait can now declare an ordinary associated runtime output alongside
logical members that are independent of that output. Core checks the
associated definition and logical witness separately. A generic wrapper
forwards the selected payload implementation's proof and associated
output at two different instantiations. A forged witness or omitted
associated definition rejects. This does not represent an associated
logical carrier such as `Model::M`, or a proof that refers to the model
of an abstract associated runtime output. The selected declaration must
determine the carrier of both `ModelOf` and its checked witness.

Both Core checkers admit a logical witness that holds a type together with
the operation that produces values of that type. A checked generic contract
can project the type and the operation from its declared witness. Two
receivers with the same input model can choose different output carriers.
The checker rejects a method that returns the wrong carrier and a generic
certificate that substitutes the input model for the abstract carrier.
Source `Model::M` declaration, selection and snapshot conversion still need
to use this representation.

Source traits can now declare unindexed `type Out: Logical` and define
it in each implementation. Elaboration checks the associated type and the
methods that use it in one witness, with no runtime associated slot.
Qualified and short paths use the selected trait application. A generic
wrapper can forward `T::Out` through its declared bound. The source
regression exercises two receivers with the same input model and distinct
outputs, a default proof, a checked runtime contract and a generic
wrapper. Changing the declared method result, substituting the other
receiver's witness or claiming a fixed type under an abstract bound rejects.
Additional associated bounds, indexed carriers, and the standard `Model`
trait's snapshot input and capture conversion still need support.

Logical trait signatures can now use `Snap<Self>` for a concrete scalar
receiver. The interface supplies that input after any ordinary model
input, and both Core checkers derive it from the receiver's signedness
and width. The source fixture combines it with a logical associated
output, a default law and an ordinary model input. A different width or
signedness cannot satisfy the interface. Target-sized receiver snapshots
use the width selected for the build. Abstract snapshot inputs, aggregate
snapshots and replacing the structural model at ordinary capture sites
remain open.

Aggregate snapshot types preserve record fields, enum tags and their
payloads, and applied type arguments, including unused ones. A record
capture builds every field snapshot from the model of the current value
and checks the required numeric range evidence. A logical function can
project snapshot fields with their bounded types and source visibility.
The regression uses a nested record and checks a shared capture whose
range evidence comes from its precondition. Reusing a proof after
replacing the record rejects. Enum value capture, automatic nested range
facts, erased ghost fields and abstract snapshot parameters remain open.

Core now walks straight-line statements iteratively when deriving typed
body obligations. A long generic body checks without exhausting the
test thread's stack. The scalar and aggregate snapshot source fixtures
also check with a 1 MiB stack.

Logical matches can now observe enum snapshots. They use the original
variant declarations and bind bounded payload snapshots, including
fields of a generic payload. A live enum can be captured when its
existing model has the exact snapshot type, as in the Boolean fixture.
Capturing an enum whose payload requires conversion, such as a byte
modeled as Nat, still needs that conversion checked in each variant.

A capture can now reconstruct a snapshot when the current enum model
reduces to a known constructor. Each payload field gets its own checked
snapshot, including the original numeric range obligation. Tests reject
changing the tag, changing its payload, or omitting the range evidence.
An opaque enum value still needs a way to supply bounds for the active
variant's payload.

An ordinary `let` can bind a snapshot for erased checking. The binding
keeps the value from its own capture point when the source place changes.
The source proof context carries named logical values through joins with
their checked types. It validates each predecessor and keeps the binding
in its lexical scope. A logical value cannot serve as proof evidence or
change into a proof binding on one predecessor.

An enum capture can now split an input with an unknown tag. The generated
logical eliminator selects the actual variant and checks each payload
against that variant's range evidence. A match-shaped requirement can
supply the bounds. Evidence about another input or about a weaker range
does not suffice. Closed calls can prove the requirement for literal
payloads below the bound as well as at the bound.

Typed body certificates now obtain the range of a concrete integer
parameter from its runtime type at entry. Source code can capture the
parameter with `snap!` without adding a redundant requirement. This
also applies to shared parameters and the selected widths of `usize`
and `isize`. Both Core checkers reconstruct the premise from the
declared type and retain its parameter positions under specialization.
The public contract and runtime representation are unchanged.
The regression uses an independent written requirement, a loop and
two generic instantiations. It checks a signed minimum, both pointer
widths and rejection when a proof narrows the physical range.
Opaque aggregate payloads, call results and mutable final models still
need their own range evidence.

A typed body can also capture a shared record parameter whose concrete
integer fields lie inside nested records. The two Core checkers derive
the ranges for the selected field paths from the entry model. Another
field of the same integer type cannot supply the proof. The source
fixture checks a borrowed generic record and two instantiations of the
caller without a written range requirement. Abstract fields, opaque enum
payloads and arbitrary values produced after entry still need evidence.

An entry enum's concrete integer payloads now supply their physical ranges
to a typed body. Both Core checkers derive a proposition whose constructor
selects the applicable range facts. A shared `Packet<u8>` can be snapped
with an unknown tag and without a range requirement. The source fixture
checks empty, unsigned and signed variants across two generic
instantiations. The certificates reject a different field, a different
variant and a nonexistent payload position. A call returning an opaque
enum still needs its own evidence, as do abstract and nested payloads.

Snapshot conversion also handles `usize` and `isize` in aggregate
payloads. The source test checks the actual maximum and minimum for each
supported pointer width against its selected target.

The constructor-specific entry evidence now follows field paths through
record payloads as well. A shared enum can be captured when its tag is
unknown and a selected variant contains a generic record instantiated with
a nested concrete integer field. The source proof search exposes each
range even when the selected variant supplies several facts. Both Core
checkers resolve paths against the physical declarations. A sibling field
of the same type and a nonexistent field both reject. This covers records
inside a root enum. A nested enum inside the payload, an abstract field, and
an opaque call result still need separate support.

A snapshot can now use integer range evidence derived from the enum result
of an ordinary call, including concrete fields inside record payloads.
Both Core checkers bind the evidence to the new result model and use the
returned variant to select the bounds. It coexists with the callee's
contract about its mutable arguments. The selected paths are kept through
specialization. The source checks include a capture inside a loop and a
callee that returns 255 when its input has a proof of a tighter bound.
Reusing that input proof for the result rejects. Results containing
abstract fields and ranges for mutable final models still need support.

The same call-result evidence now covers standalone fixed-width integers
and integer fields of returned records. Rust and Lean derive each range
from the return type at the selected target width. The empty field path
selects a scalar result. Other paths select fields in the returned record
under the result's own binder. The source regressions include a nested
record with signed and unsigned fields, 32-bit and 64-bit pointer widths,
and rejection of tighter bounds that hold only on the input. Core
rejects using a wider scalar or a sibling field to establish the requested
range. Capture of opaque mutable finals and abstract payloads remains open.

After an ordinary call, typed bodies can capture a whole mutable argument
whose new value is opaque. Rust and Lean derive scalar, record-field and
active enum ranges from the mutable formal types. The facts refer to
the final models in formal order and coexist with the callee's written
guarantees. Reversed local declaration order does not change which output
receives each range. A narrower range proved before mutation, a wider
mutable sibling's range and the returned value's range cannot stand in
for evidence about the selected final. This covers post-call captures.
Capturing an integer snapshot of a symbolic final directly inside a
contract and projected mutable arguments remain separate work.

Typed `needs` and `gives` clauses now accept concrete scalar snapshots
of symbolic entry, final and result models. A proposition using these
captures is checked under a proof of the declared integer ranges. Each
premise belongs to the proposition that uses it. A caller can instantiate
a snapshot guarantee from the checked entry and output facts. The source
cases check signed values and the selected pointer width, and reject an
unmet snapshot requirement or a body that changes a promised final value.
The evidence is represented in ordinary logic and erases. Whole aggregate
snapshots inside contracts and abstract snapshot types remain open.

Typed contracts can now capture whole records with represented nested
integer fields. The same field-path builder derives ranges for symbolic
contract captures and for entry and call evidence. A contract sees the
entry, returned and final record models separately. The source regression
checks signed and unsigned nested fields, rejects an unmet snapshot
requirement and rejects a nested field write that breaks a preservation
guarantee. Snapshot checking reuses exact range conjuncts already in scope
before invoking general proof search. Contracts over enum captures with
integer payloads and abstract snapshots remain open.

Typed needs and gives clauses can now capture a whole enum with represented
payloads. The selected constructor supplies its own field bounds. An
empty variant needs no payload evidence. The source cases relate entry,
final and return captures, including a signed integer inside a record
carried by a concrete generic enum. The tests reject a changed final tag
and a caller that supplies a different payload. Abstract payloads and
enums nested inside payloads remain open.

Standalone logical functions can now accept and return Snap<T> using an
abstract snapshot carrier, including fields of records and payloads of
enums that contain T. A helper forwards that carrier through another
logical call. Its callers select the structural snapshot type when they
instantiate T. The source example uses byte and Boolean snapshots and
checks the returned payload and fallback through unfold. A proof cannot
substitute ModelOf<T> or the snapshot of another type parameter for Snap<T>.
Capturing a live abstract value requires checked snapshot evidence at
its actual program point. Logical member telescopes and runtime contracts
do not yet carry that evidence.

A generic runtime body can now capture a direct abstract formal while it
still holds its entry value. Both Core checkers require the private body
certificate to hold for every assignment of snapshots to the selected
arguments. Arguments of one type share the carrier and have independent
values. Branches and loops retain entry snapshots, and a saved proof can
still refer to the old snapshot after a write. The source check rejects
recapturing the changed formal. This step does not carry snapshot values
through public runtime contracts, call outputs or aggregate payloads.

Abstract snapshots now follow exact symbolic entry values through moves,
copies and whole-place writes. A replacement sourced from another formal
uses that formal's snapshot. The original snapshot remains available as a
saved logical value. The body proof still rejects equating the replacement
with the old value without evidence. A fresh opaque call result has no
entry snapshot to reuse. Core continues to check the same private
certificate representation through both compilation profiles.

Structural snapshot capture now handles constructed generic records and
known enum constructors over abstract entry values. A field projection can
recover the original entry value by ordinary computation. The snapshot
retains the aggregate's declaration, snapshot type arguments, active tag
and bounded concrete fields. The source case includes a packet carrying
a linear ticket and rejects the wrong payload or variant. An opaque
generic enum or a payload from an opaque call still needs capture evidence.

Private body certificates now capture incoming generic records and their
nested abstract fields. The selected physical field path belongs to a specific
entry parameter. Rust and Lean validate the paths, their types and uniqueness.
The tests distinguish two same-type arguments and sibling fields, and show a
whole-record replacement using its new snapshot without invalidating the saved
one. Opaque generic enums and snapshot evidence across calls remain open.

An incoming generic enum can now be captured before a runtime match. A
private body certificate binds abstract payload snapshots under equations
for their actual entry argument and variant. Capture uses the observed tag
and applies the witnesses only in the corresponding constructor. The source
case follows the entry value through a move, checks all three variants and
rejects substitution of a different formal. Payloads captured independently
after runtime matching and snapshots across public calls remain open.

A runtime match on an entry enum can now capture its abstract payloads and
represented nested fields. The elaborator uses the actual branch binders and
transports the selected constructor equation to the entry witness. Captures
follow the payload when it moves. Borrowed matches, sibling fields and
overlapping matches on different arguments are covered. Matches on newly
produced enum values and snapshots across public calls still need evidence.
An exclusive match that takes out a payload and writes its replacement also
checks both snapshots. A direct overwrite with implicit discard in a
conditional mutable arm still reaches the typed Core diagnostic
`undeclared disposed local`. That cleanup remains part of mutable restoration.

A private body can now snapshot an owned call result of abstract type when
an entry place already supplies that type's snapshot carrier. Each actual
call introduces a separate value in the certificate after its ordinary
guarantee. The source checker follows the returned value through moves,
constructed records and calls inside loops. Calling a function again or
learning equality of the two models does not transfer the earlier snapshot.
Both Core checkers validate the selected carrier against the result type.
Results without an entry carrier, opaque aggregate results, abstract
mutable call finals and public snapshot contracts remain open.

A result may now introduce a private snapshot carrier even when there is
no entry place of its type. A generic factory can return an abstract value
that the caller captures locally. Each abstract type has its own carrier,
including when release specializes two distinct type parameters to the
same concrete type. Repeated calls that share a carrier still have separate
snapshots for their actual results.

A trait implementation with no written guarantee still rejects when a
local snapshot requires a typed body certificate. The implementation's
synthetic predicate is compared with the trait's absent guarantee even
though the source signatures match. Keep these private certificates out
of the public contract comparison while checking their bodies in both Core
checkers.

Local typed proofs in a function without a written proof contract now
use a private certificate. Both Core checkers verify the body and require
the certificate's conclusion to be trivial. Exact trait signature checks
still compare the public requirements and guarantees. An ordinary call
gets no fact from a private certificate, and a function pointer remains
eligible when the public signature permits it. Changing the certificate
to a public contract invalidates cached checks of address-taking callers.

A caller can capture an opaque record returned by a generic function,
including nested fields of abstract type. Both Core checkers validate each
selected field path against the result type and bind a separate snapshot
for the field. Source capture follows the actual result through moves.
A same-type sibling or a field from another call has separate evidence.
Opaque enum results and abstract mutable call finals still need capture
support.

An owned call result of generic enum type now supplies guarded snapshots
of its abstract payloads. Both Core checkers select the paths from the
physical result type and require the equation for its actual constructor.
The source checker uses those witnesses for whole-value capture and for
payloads bound by a match, including after moving the result. Tests
exercise both variants, a fieldless variant, a linear payload and a stale
snapshot from an earlier call. Nested enum payloads, abstract mutable
call finals and public snapshot contracts remain open.

A call now supplies a new private snapshot for a whole mutable argument of
abstract type. Both Core checkers select these arguments in mutable formal
order, even when the caller lists its locals in another order. The return
and each mutable final have separate witnesses. A source client replaces
two linear tickets and captures their finals alongside fields of the
returned record. The checker rejects reuse of the entry, the other final,
or a returned field to prove the selected final. Abstract aggregate
mutable finals, projected mutable arguments, and public abstract snapshot
contracts still need support.

A logical trait implementation may now use `Snap<Self>` when its receiver
is a generic record or enum with a represented structural snapshot. The
implementation has a separate snapshot type for each receiver parameter,
in declaration order, alongside its model types. The selected witness
instantiates them from the actual type arguments. A generic record fixture
returns the snapshot of one field as a logical associated type at two
concrete instantiations and checks an inherited law. Both Core checkers reject a
witness that substitutes a model type or swaps the parameter snapshots.
Abstract snapshot-bearing bounds and custom `Model` capture still need
separate support.

Cleanup now records when a payload hold is released. A conditional overwrite
of a generic borrowed payload moves the displaced value into an owned
temporary for discard. Releasing the payload restores the parent and ends
the alias for subsequent cleanup. A guarded match can still bind an owned
value under the same lowered local name after releasing a guard's borrow.
The source regression checks the replaced value, the untouched branch and
a fieldless variant. Its stale entry snapshot fails after the overwrite.
The existing Core model already checks the distinction between the held
field and the owned temporary.

Logical comparison now selects the canonical `std::logical::PartialEquiv`
declaration for a concrete logical type. `==` applies its checked relation
and `!=` negates that proposition. The source fixture implements the
trait through an alias, checks both operator forms, and rejects using the
relation as an identity proof. Equality on bounded integer snapshots uses
identity at the declared width. Rust and Lean accept a checked coarse
relation and reject using it to prove that false and true are identical.
Generic model-equivalence bounds and ordering still need implementation.

A logical implementation can now use a declared bound that itself takes
a receiver snapshot type. Each bound gets the snapshot of its selected
receiver. The witness uses separate model and snapshot inputs in
implementation parameter order. The standard `Model` declaration now
states that `M` is logical. A conditional `Model` implementation on a
generic record uses the second field's model witness at two concrete
instantiations. Another trait uses that bound for a logical associated
type even though its own receiver does not need a snapshot. The source
checker rejects substituting the first field's snapshot. Applying
custom models automatically at capture sites remains open.

The frontend coverage index now records one fewer unsupported declaration
for each of the existing optional-equality and variant-order cases. Their
library comparison implementations remain open.

Concrete runtime capture now calls the selected standard `Model` witness
over the actual value's snapshot. `ModelOf<T>` selects its logical `M`.
Explicit and bare captures agree in entry requirements, result guarantees
and mutable finals. `snap!` still exposes the original bounded fields, and
direct field paths select the place before reading its model. A wrong return
cannot reuse a different value's capture. Lean checks the emitted Core with
ordinary logical application and no new trust rule. Structural composition
with custom-modeled fields and abstract runtime Model captures still need
implementation.

A flat match on a mutable enum place can now use its payload alias in a
guard. The guard and later arms for that tag read the held place. A failed
guard leaves its writes in the place, and a replacement of the overlapping
parent still rejects. The source fixture checks both outcomes, a generic
move-only payload, early return, and rejection of a stale proof in the
fallback. In a final fallback with no payload binding, the hold ends
before the body can replace the parent. Rust and Lean check both continuing
paths and reject a parent write with a live hold. Nested mutable aliases
and paths needing to resume payload binding after a tag-only guard remain
open.

An unguarded mutable pattern can now bind a payload inside a second enum.
The nested case borrows the original field exclusively, and the child
hold ends before the parent hold. Scalar proofs see the updated field,
and a generic replacement works with a move-only payload. Other variants
explicitly discard the unused replacement. The source checker rejects a
stale proof and an overlapping parent write, and names the binding in the
pattern. Guarded nested aliases and mixed nested patterns that replace a
parent still need work.

Pure logical code now resolves `ModelOf<T>` through the declared `T: Model`
bound. The generic function receives the bound's snapshot type and checked
witness even if its surface signature only names the model type. A generic
caller can forward that model to another logical function. Conditional
implementations can use the alias for a bound's associated type. A proof
cannot substitute the raw snapshot type or compose an aggregate model out of
raw fields that have declared models. Public capture of abstract runtime
places and structural composition still need implementation.

Concrete structural record models now compose the selected model of each
field. A model field reads the field's public logical type, while a runtime
field path selects the actual place before capturing it. The fixture checks
a nested record, a concrete instance of a generic wrapper, and the original
bounded integer field under `snap!`. The checker rejects a different return
and a field typed as its raw snapshot. Structural enum composition and
record composition over abstract runtime carriers remain open.

A concrete structural enum model retains the selected tag and composes the
models of that variant's payloads. Logical constructors and matches use
those field types. Snapshots keep their original payload types. Enum model
conversion shares the snapshot checker's constructor-dependent range
premises when a selected model needs a bounded snapshot. The source
client checks an empty tag, a populated tag and a bounded hidden field.
Abstract runtime model carriers still need support.

One borrowed-match boundary is recorded in
[borrowed-match-guard-replacement.md](borrowed-match-guard-replacement.md).
A failed tag-only guard can change the place before a later candidate
would bind the original payload. The compiler currently rejects that write.

Pure logical functions can now use `ModelOf` on a record or enum whose
component is bound by `T: Model`. Their fields carry that bound's associated
`M`, and `Snap<T>` and Core's underlying carrier remain distinct. The source
fixture proves that constructing and matching a generic enum returns the
original modeled payload, then checks the proof with both a Boolean model
and a bounded integer model. Abstract runtime captures remain open.

Nested mutable payload bindings now work in guards and later candidates.
If a guard fails, its writes remain visible through the fallback arm's
binding. Cleanup releases the nested payload before its enclosing hold,
including an early return from the guard. The regressions check a scalar
proof, a generic owned replacement and the actual name in an overlap
diagnostic. Replacing the root from a final nonbinding nested arm still
requires releasing the whole chain before entering that arm.

A fieldless constructor on a linear place now preserves the original
place, as confirmed in [the owner decision](nullary-enum-pattern-consumption.md).
The arm can return the original ticket and cannot leave it behind. A
caller can explicitly consume the whole ticket with `match { ticket }`.
The source checks both guarded and unguarded choices. Core diagnoses
abandonment through its existing linear return check. The old internal
acceptance fixture now writes the whole move explicitly. The enum-library
and snapshot test clients use explicit whole moves where they consume
every variant. The snapshot round trip returns the original empty packet
from its nonbinding arm. The contracts and rejected proofs stay the same.

A final nonbinding nested arm can now replace the mutable scrutinee.
The selected arm releases the payload and then the enclosing hold before
the write. A sibling arm with a named binding still holds the parent for
that arm. The source test reads the restored parent after the match joins
and after the arm leaves a loop by `break` or `continue`.
Typed final guarantees combining an updated payload with a replacement
root still need proof support.

A typed runtime requirement can quantify over `Snap<T>` with a `T: Model`
bound. Its proof arguments keep the raw model type, snapshot type and
checked Model witness distinct. The source test forwards the quantified
proof through a generic runtime function and a loop. Two implementations
with the same associated model still require proofs over their own
snapshot types. Public capture of abstract runtime values remains open.

Private runtime captures now use the selected Model receiver's snapshot
type for actual argument values, enum payloads, owned results and mutable
call finals. The proof can apply Model's operation to a named `snap!`
value or read `model!` directly. A quantified proof supplied to the
function can be instantiated with the captured snapshot or its model.
The selected type survives specialization without an extra carrier.
The proof still distinguishes entry snapshots from opaque results and
later mutable finals. Public contracts on those actual abstract values
and the associated equivalence bounds for the standard comparison
traits remain open.

Both typed Core proof checkers now handle an indirect call using the
function pointer's signature. The transition binds a fresh result and
fresh mutable finals, with no contract derived from the address. The
model tests reject proofs that infer a fixed result or reuse the mutable
argument's entry value. Closure captures remain open. The named-pointer
source work exposed the assertion example tracked in
[function-pointer-result-assertion.md](function-pointer-result-assertion.md).

Elaboration checks concrete type arguments before deciding whether an
aggregate field can be replaced without cleanup. A borrowed enum payload
can replace a field of type `Sample<Sample<u32>>`. Abstract parameters,
explicit linearity and custom `Drop` still prevent this no-cleanup path.
The existing Rust and Lean Core checkers validate the emitted operations.

A Boolean test on one enum payload field can coexist with a borrowed
binding of another field. The compiler uses the captured Boolean value
to select the candidates and preserves a failed guard's payload write.
A named shared pattern equation combines the outer constructor equation
with the Boolean branch proof. The tests reject an equation with the
opposite Boolean and a fact about the pre-write payload in the fallback.
Typed proofs for mutable multi-field payloads and patterns testing several
fields while binding another remain open.

Both Core proof checkers now retain each mutable enum payload field's
final value when its hold ends. The enclosing model becomes available
after the last release, with fields in declaration order. The model
covers both release orders and a released symbolic field carried under
a later branch binder. A source function proves its typed guarantee
about a two-field enum after editing both fields in a guard, and its
caller can use the restored model. Mutable payload holds in typed loop
certificates and multi-field accessor yields remain open.

Typed loop obligations and source replay now restore mutable enum payloads.
Loop effect analysis propagates changes through a bound payload to the
parent, including nested payloads. The source examples exercise a real
backedge and a typed return, and a break followed by a runtime read. The
post-break proof join still needs to connect an explicitly kept equation
about a mutable formal to its restored enum model.

A kept proof at a loop exit can retain its written template when every
actual break supplies a witness at the current place values. In particular,
`p === Parcel::Full(next, 42)` retains the constructor on the right even
when the models on both sides simplified to the same term before the
break. When a later write invalidates the template, the stored proof
retains its historical proposition. Anonymous body facts still end at
their lexical boundary.

The source regression executes in both profiles on C, Cranelift and LLVM.
Lean checks and executes its exact emitted Core. On the paired benchmarks,
elaboration used 200,335,995 then 201,124,361 instructions for the generic
kept-loop fixture, and 106,070,023 then 106,081,997 for the mixed corpus.
The diagnostics counts were unchanged in each measurement.

A runtime body can bind the logical value read by `model!(place)` and
reuse it in proofs. A named mutable enum arm can use its equation against
such an explicitly captured entry model. Reusing that equation for a
changed payload rejects, as does returning the logical binding as runtime
data. The generic regression carries a bound model through a branch join
and instantiates the function with a scalar and an enum.

Logical equality on a concrete declared model selects the model type's
checked `PartialEquiv` witness. The source regression compares the logical
enum models of two instances of a generic runtime record through a
function contract. A caller without the required relation rejects, as does
promising that the models are the same value from equivalence alone.
Contracts on an abstract instantiation of that generic record still
need to carry the type argument's snapshot. Evidence for the associated
model of an abstract `T: Model` still needs the trait's associated bound.

A typed runtime requirement can quantify over `Snap<T>` without a
`T: Model` bound. Both checkers quantify the requested type argument's
snapshot carrier. Calls substitute the carrier derived from their actual
type argument. A source regression discharges an opaque requirement at
`u32` and `u8`, forwards it through a generic function with a loop, and
rejects evidence for the wrong width. Quantifying over the carrier does
not supply a snapshot value for a particular runtime place. Public
contracts observing a `model!(place)` with an abstract component still
need that versioned value at function entry and at calls.

### 2026-12-08, save the explicit snapshot carrier checkpoint on #98

The generic snapshot carrier checkpoint and its paired measurements are
available in this draft. The focused source fixture is
[`generic-snapshot-contract.prvb`](../compiler/crates/elab/tests/generic-snapshot-contract.prvb).
The three fixed Core cases come from
`LogicalWitnessLitmus.runtimeSnapshotArgumentTests`, and the
`runtime-snapshot-argument` exporter drives the generated comparison.
Lean admitted the generic requirement and rejected both a missing
carrier and a proof for the wrong snapshot width. The previous source
run executed the positive case on C, Cranelift and LLVM in both profiles
and checked the emitted Core in Lean. On the recorded small Core
control, checking used 14,087,480 instructions before this change and
14,088,573 after.

This is the paused and still stacked checkpoint. Reconcile it with
current main before marking it ready. Preserve the newer resource and
lifetime work from #50 and #109 when resolving the overlap in typed
contracts and the logical witness machinery. Rerun the full model export
and source/backend comparisons on the reconciled branch. The next
feature here is to supply actual versioned snapshot values for abstract
components in public contracts, including their entry and call models.
