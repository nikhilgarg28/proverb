# What elaboration does

This is a description of `proverb-elab`. It translates a program that the
front end accepted into the core of chapter 13, as `elab.table` says, and
hands the result to the core checker. It covers ordinary runtime programs,
generic declarations and the typed logical-contract fragment described below.
Unsupported source forms report a diagnostic; they do not become unchecked core.

Primitive `Share<R>` helpers lower to typed Core charter contracts. Their
ordinary charter type determines the witness and kernel model. Their
asset and stake remain typed logical terms throughout lowering.
A direct call between these helpers can move or share a named share. An
owned share result can bind a local or flow directly into the caller's
return. A single logical result, including a proof, binds a fresh local
at its call site or flows directly into a return. The local has the
instantiated type from the signature. The call contributes no equality
with the callee's implementation. Named result tuples may combine a
asset, value, proof and owned share. The share's indices and a later
proof's type can refer to earlier logical results. Destructuring the
tuple creates those bindings at the call site. `Share::create(value, valid)`
checks `valid` against the selected `Charter` implementation and binds a
fresh asset together with its share. Share helpers can also split,
join and update owned shares, and borrow shares to prove the validity of
one stake or the join of two distinct stakes. The checker
tracks the current stake across calls, and checks the ledger before
erasing these operations.

Free runtime functions, inherent methods, and trait implementation
methods can call these operations in statements and bindings inside
blocks, branches, matches and loops. A method can use the Charter
evidence of its enclosing implementation. The logical inputs must be
available at the call. Implicit proof search uses facts from the current
source scope, and continuing paths must agree on live shares.
The same function can capture runtime snapshots and prove ordinary typed
obligations. A share action leaves the runtime model unchanged and the
share ledger still checks it at that point in control flow. A call to
a charter action can read `snap!(x)` for a scalar local. The ownership
checker validates the read and its type. Within the charter check, each
call observes the current version of the local and can reuse that
observation inside the call. The action must be valid for every value of
that snapshot type. A permission step call can also use an immutable
`let saved = snap!(x)` binding. Its read stays at the binding, so later
assignments to `x` preserve the value denoted by `saved`.
Proof facts from the runtime certificate, charter-produced proofs in
runtime certificates, trait defaults, and share ports on runtime
signatures remain outside this fragment.

## Input and output

The input is what name resolution made and what type checking kept with
`check_with_locals`: the signatures, and the type of every expression and
local of every body. The output is a core `Program` with runtime and generic
declarations and checked logical definitions/certificates where supported. `proverb elab
--core <dir>` prints it as JSON.

The legacy path declares the standard library functions without their
bodies (`mod.std.pending`). With the built-in library, the Chapter 13
driver loads the checked program and its elaboration environment as a
prefix. The type worker exports each client function before releasing
its expression tables.

The client environment indexes runtime structs and logical functions
separately. Model lookup uses both namespaces. Trait member lookup and
the dependency walk reuse the logical index. During a retry, only
functions missing a type or definition need another visit.

For a runtime function with proof parameters, the environment exports
the logical binder names and proposition patterns used for argument
inference and proof folding. The same routine builds the leading
`needs` entries when the function elaborates. Only the owner interns
its full signature and publishes its proof holes. Erased steps use
their own parameter slots because permissions can precede proofs.

In a live target with launch requests, that worker also compares the
typed tree against the previous input and prepares the matching raw
declaration. The result
travels with that revision's immutable export. Each slot belongs to one
snapshot. If the session advanced in the meantime or two functions used
the same slot, the reducer compares the trees again. Non-functions take
the same comparison path.

Every hit requires the same term store ancestry and declaration environment,
including built-in calls that substitute a prelude definition. Ordinary
logical calls name a declaration. Only the declaration itself and explicit
`unfold!` sites read its definition. These reads record the resolved path,
including implementation selection. Changing a definition or the request
for its unfolding equation invalidates the readers before the reducer
takes any prepared result. Fresh declarations then elaborate against the
current environment. The reducer
publishes both kinds of results in declaration order. Linking, proof
filling and admission still follow.

An immutable scalar static elaborates to one Core declaration. The
initializer and a literal in a runtime body share the same conversion.
Core checks the initializer against the declared type and verifies the
mode of each access to the static place.

## What is covered

| Surface | Core |
|---|---|
| Fixed-width 8/16/32/64/128-bit integers, `bool`, `()`; a struct or enum of the program with no generic parameters | `int(width)` or `sint(width)`, `bool`, `()`, the named type. A struct or enum is `plain` when it is not declared `!Discard`, does not implement `Drop`, and every part is plain |
| Borrowed str, ordinary and raw text literals, and text length | An unsized UTF-8 type with immutable literal storage. A shared text literal can be passed with or without an explicit borrow. Length counts bytes and is available to simple contracts |
| Character and byte literals, comparisons, and scalar-code conversions | Checked characters stored as four bytes. Conversion to u32 gives the scalar code. Construction from a code needs a scalar proof |
| Float literals and bit conversions on f32 and f64 | Opaque float values with bit-preserving conversions and integer storage internally. Float arithmetic, comparisons, and the float C ABI remain separate work |
| An extern declaration | Preserve private C versus unrestricted public export linkage. Extern structs retain qualification and publication. Resolved extern aliases publish target typedefs only when unrestricted public |
| A function, an associated function, a method | A core function. One in the root module of the first package keeps its name; any other is named by its module's path, `a::b::name`; a method by its type, `Type::name`. File-private duplicates and block-local functions have internal declaration suffixes so their identities survive removal of lexical scopes. Noncapturing block-local functions are collected before their bodies, so forward calls lower normally. A receiver is the parameter `self`, with its mode |
| `let x = e;`, `let x;` | `var x: T;` and, with a value, the statements computing `e` into `x` |
| Replacing an owned non-plain local | Save the right-hand side first, end the old binding, then initialize it again. An old linear value must already have been consumed, including when evaluating the right-hand side |
| A place in value position | `copy p` if its type is `Copy`, else `move p`. A place is a local, a field, or a supported element projection |
| A fixed array literal, including an annotated empty array, or a positive literal repetition | Array construction. A repeat evaluates the element once and needs `Copy` when the count exceeds one |
| Indexing a local array or borrowed slice, and borrowing a half-open range of one | Core element and range places. The checker proves the bounds and any required argument disjointness. An index uses the target's unsigned width, and a computed index is saved before later argument evaluation |
| Array and slice `len()`, or simple assignment to a plain element | A target-width length, or a scoped exclusive hold followed by a replacement through the hold. Mutable slice access preserves length |
| A value with no place | A temporary `_tN`, declared where it is computed, ended with its block |
| `x = e;`, `x += e;` | The new value computed first; a Copy or borrowed old value moved into a temporary; for an owned plain non-Copy local the old binding ends without reading it, so it may have been unavailable after a join; then `x := ..` |
| `p.f = e;`, `p.f += e;`, on a local or a parameter | The new value computed first; `unpack p` if `p` is whole; the old value moved into a temporary unless the field is moved out; then `p.f := ..` |
| A field moved out, `let y = p.f;` | `unpack p` if `p` is whole, then `move p.f` |
| `let S { f, g: y, .. } = e;` | A temporary holding `e`, opened with `destruct`; each field named moved or copied into a local of its own. A linear struct is consumed this way: its place is never packed again |
| A place used as a whole, by passing, borrowing, returning or replacing it, or read in a proposition | `pack p` first if it is open |
| `a + b`, `-`, `*`, `/`, `%`, `==`, `!=`, `<` on the represented scalar fragment | `add`, `sub`, `mul`, `div`, `mod`, `eq`, `ne`, `lt` |
| Integer `<<`, `>>`, `&`, `\|`, `^`, and their compound assignments | Width/sign-tagged core primitives; counts are `u32` and must be below the left operand width |
| Integer `!x`, signed `-x`; eager `bool` `&`, `\|`, `^` | XOR with all bits set, checked subtraction from zero; boolean primitives evaluate both operands |
| `a > b`, `a <= b`, `a >= b` | `lt` with the operands swapped, or `lt` or `eq` and a negation |
| `!c`, `a && b`, `a \|\| b` | A `case` on the operand; the right operand of `&&` and `\|\|` only in the branch that needs it |
| `if`, with or without a value | `case` on the condition, each branch a block; the value assigned to a temporary in each branch that reaches its end. If only one branch continues, the rest of the block stays under its case proof. A write still gives the place a new version |
| `match e { V(x, ..) => .. }` on an enum | `case` by value on the scrutinee, one arm per variant in the enum's order; `_` stands for each variant no arm names |
| `loop`, `while c` | `loop L { .. }` ending in `continue L`; `while` tests `c` at the top and breaks |
| `break`, `continue`, `return` | `release` for every alias of the scopes left, `end` for every local of them, then `break L`, `continue L`, or `return` |
| A call, a method call | The call, each argument with its parameter's mode |
| A struct literal, a variant | `S { f = o, .. }` in the order the struct declares its fields; `E::V(o..)` |
| `assert(c)`, the function of `std::ops` | `assert` |
| `needs(@(p))`, `gives(@(p))` | The function's `needs_p` and `gives_p`, one term for each part of `p` joined by `&&`. A named result is `result` |
| `prove(p)`, `prove(p) by _` | `prove` for each part of `p`; the core's search stands in for the hole |
| In a proposition: a literal, a parameter, a local, the result; `+ - * /`; `==` and `===`, `!=`, `<`, `>`, `<=`, `>=`; `!` | `Nat`, `Bool`, `Var`; `add`, `sub`, `mul`, `div`; `eq`, `ne`, `lt`, and `lt` swapped or negated; `not` |
| `p.f` in a proposition; `final(p)` of a `&mut` parameter | `.f` applied to `p`'s term; `final p` |
| `let x = &p;`, `let x = &mut p;`, `p` a local, a field of one, or a field of an alias | `hold x = & p` or `hold x = &mut p` (`core.check.alias`); for a field, `unpack` of what it is in first, unless that is held by `&` |
| The end of a block | `release x` for each alias bound in it, newest first; then `end x` for each local declared in it, newest first |

### Open places

Elaboration follows, on each path, which struct places are open and which
of their fields are moved out (`values.open`). A place is opened where a
field of it is first moved out or changed, and closed where it is next used
as a whole. Where paths meet, after an `if` or a `match`, at a loop's head
and after it, every open place whose fields all hold values is closed, so
the places still open there are those with a field moved out, and they must
be the same on every path. Before a return, the same is done, and a `&mut`
parameter must be whole.

### Aliases

An alias, `let x = &p;` or `let x = &mut p;`, names the place `p` from the
binding to the end of the block (`values.alias`). In the core it is a hold
of `p` that binds `x` (`core.check.hold`), released at the end of the block
and before every `return`, `break` or `continue` that leaves it
(`core.check.alias`, `core.check.hold.exit`). A use of `x`, or of a field of
it, is a use of the name the hold binds, so the core's rules for a hold are
those of `values.alias.meaning`, and an alias made through another is a hold
of a field of that one's name. A value that names an alias and leaves its
block, as the block's value or a returned one, is put in a temporary before
the alias is released.

A hold of a field of a place opens the place first, with `unpack`, so that
its other fields can be used while the hold lasts (`values.exclusive.fields`);
the place stays open while a field of it is held. A place held by `&`, by a
parameter or another alias, is not opened, and nothing changes it.

The core rejects a use of a place against a hold; so that the error has a
place in the source, these are checked here first:

- every use of a place, in runtime code and in propositions, against the
  aliases that last. While a `&mut` alias lasts, a place that overlaps its
  place is used only through it; while a `&` alias lasts, such a place is
  read and not changed. A local overlaps each of its fields; two fields of
  one place do not overlap;
- nothing is moved out through a `&` alias, as nothing is moved out of a
  parameter taken by `&`, which is checked here too;
- the place of a `&mut` alias holds a value where the alias is released
  (`values.alias.whole`). Its value may be moved out as a whole for a while,
  and then nothing is read through it until it is given a value again.

Assigning through a `&` alias, and borrowing through it by `&mut`, are type
checking's (P0210).

## What is checked here

| Rule | Code |
|---|---|
| a local declared with no value is assigned once, and not in a loop, unless `mut` (`values.local`) | P0302 |
| it is read only where every path has assigned it (`values.local`) | P0303 |
| a place is used as a whole only when no field of it is moved out (`values.open.close`) | P0304 |
| where paths meet, the same fields are moved out on each (`values.open.join`) | P0305 |
| a place held by `&mut` is whole when the function returns (`values.open.borrowed`) | P0306 |
| while an alias lasts, what overlaps its place is used only through it, or only read (`values.alias.exclusive`) | P0307 |
| nothing is moved out of a place held by `&`, a parameter or an alias (`values.alias.meaning`) | P0308 |
| the place of a `&mut` alias is whole where its block ends and where control leaves it (`values.alias.whole`) | P0309 |
| an alias whose value is moved out is not used until it is given one again | P0310 |

Whether a value is used after it is moved, and whether a linear value is
used, are not checked by the front end yet: the core checker finds them,
and they are reported as P0301 with its message and the function it names.

## Generic declarations

The declaration analysis in `from_typed/type_levels.rs` asks two separate
questions. Which arguments can raise the level of a value? Which arguments
may have a higher level in the first place? For example, a phantom parameter
can accept a record without making its container large. Conversely, a
parameter used only in a contract can still have an ordinary type requirement.

The field analysis starts with the record type and propagates contributions
from stored fields until they stop changing. The parameter analysis starts
with every mark allowed by the declaration and removes marks forced ordinary
by signatures, bounds and contracts. A body is checked against the resulting
signature. Editing that body cannot narrow the choices available to callers.
The table is part of the declaration information compared during replay.

Ordinary generic functions, structs/enums and trait implementations retain
source declaration identities, bounds, contracts and explicit or inferred type
arguments. Qualified trait calls and ordinary associated types reach core
validation. Defaults are checked under their declared evidence. Development
compilation uses shared bodies with dictionaries and layout callbacks; release
specializes checked instances and rechecks them. Integration tests execute
source composition and conditional associated outputs in both backends/profiles.
Concrete short associated paths and import aliases are also covered by source
execution in both profiles/backends. Transparent type aliases normalize during
runtime type checking, but ordinary `type Alias = ...` declarations still
require elaboration support; this coverage does not claim otherwise.
Logical members/laws, indexed types and generic accessor/memory paths are not
complete; a runtime identity example is not the full generic milestone.

`usize` and `isize` have a selected concrete width before core validation, but
retain their ordinary source identity with `TargetInt`. They cannot borrow the
implementation of a same-width `u32`/`u64` or `i32`/`i64`, or vice versa. Erasure
emits fixed-width values without runtime identity storage. Source checks and C
emission cover both target widths; native execution uses the host target.

## Not covered yet

Reported as P0300, the function or declaration left out:

- pointer-width integers without a chosen target, float arithmetic, comparisons and the float C ABI, nonempty tuples, `Ptr`, `Option` and `Result`;
- proof and permission fields in source structs (reported instead of silently erased);
- accessors, functions that return by `&` or `&mut`;
- a call of a function of the standard library other than `assert`;
- in a contract or a `prove`, a permission, a proof written out, and any
  proposition beyond those above (`||`, `==>`, quantifiers, `match`,
  calls of logic fns, `final`); logical forms outside the typed slice below;
  constants, statics, and logical trait forms outside the closed-interface slice below;
- an alias of an element, of a dereference or of a place an accessor
  yields; an alias with a tuple pattern (`values.alias.tuple`); a place
  taken apart through an alias; patterns in `let` other than a name and a
  struct's fields; mutable enum payload bindings and nested constructor
  tests on several sibling fields;
- a field of a field; a proposition about a place with a field moved out;
- a `Drop` type's fields dropped one by one when it goes out of scope open
  (`values.open.owned`), and every other drop of a value that is not plain;
- `let mut x;` with no value; `break` with a value; closures and `for`.

A value match on an enum place can inspect its tag without consuming the
place. A nested pattern such as `Packet(Ready(_))` can borrow the field to
read its tag and release the temporary holds before the guard. A guard can
then replace the parent. The later candidates still test the original tags.
Boolean, integer and character value matches can bind the captured scalar
in a catch-all arm. A mutable binding changed by a successful guard keeps
that value in its arm. A later arm receives a fresh binding of the captured
scalar after a guard fails.

When the first arm unconditionally binds the whole `&` or `&mut`
scrutinee, the name is a lexical alias. Writes through it reach the
original place, and early returns and loop exits release the hold.
Shared whole-local holds retain the current proof model for both names.
For a Boolean, integer or character local, later arms and guarded arms
can also bind the borrowed place. The literal test uses the match-time
value. A later alias reads the current contents, including writes made
through a preceding alias before its guard failed. Both modes can bind a
named field or an indexed element of a local. An element's index is saved
at match entry. A shared field hold of a whole record reads the field's
model. In a straight-line edit of an unpacked record, an exclusive hold
takes that field's value. Release puts its latest value back into the
same field. Multiple readers can hold one field while a writer updates a
disjoint sibling. A Boolean branch checks the open fields separately on
each path. Primitive comparisons in a guard read the current operand values,
including writes to disjoint fields. Releasing an unchanged field projection
can restore the original record model across a failed guard. Packing requires
every field to be available on that path.
Scalar implications in requirements, guarantees and local proofs use typed
certificates. A failed comparison can prove a conditional guarantee when
the implication's premise contradicts the observed result.
Typed element models, enum branches within an open edit and ordered binds
through temporary accessors remain open.

In a returning scalar match, several dispatch paths can reach the same
remaining source arms. The elaborator emits that suffix once, after those
paths meet. A selected earlier arm returns directly. A skipped guard
preserves its effects and the shared arm proves its statements at the join.

An explicit shared or mutable scrutinee with nested tag-only patterns follows
the same rule. A mutable scrutinee acquires an exclusive hold before the
field reads. Its hold ends before the guard. For a whole-local exclusive hold, typed proof checking makes the parent
unavailable and restores the last value of the alias on release. Nested
reborrows restore each immediate parent in reverse order. Projected
exclusive holds and carrying an exclusive hold around a loop remain open.
A binding arm can consume its payload under `values.match.move`. A guarded
move with a fallback that requires the same whole constructor still rejects.

Defined extern signatures and marked types are admitted by type checking
before elaboration. The core checker independently validates this metadata
before erasure. Source visibility is preserved separately from C linkage:
ordinary `pub` items remain internal to the foreign artifact, and restricted
extern visibility produces private C linkage. A source-to-C integration test
checks headers and separately compiled callers, including an explicit guard
that establishes an internal callee's precondition.

## Typed pure logical definitions

Standalone pure `logic fn` definitions with represented logical
parameters/results are lowered to typed terms: `Nat`, `Prop`, proof types,
function calls and logical arrow types, decimal natural literals, natural `+`, `-`, `*`, `<`, `>`, `<=`, `>=`, typed
sameness and propositional conjunction/disjunction. Bodies support explicit openings, immutable logical
lets, annotated nested value/proof blocks and a final expression. Its
semicolon discards the value and cannot silently become a return.

Logical `===` always denotes sameness. On the scalar carriers specified by
`logic.eq.equiv`, `==` has the same meaning. For a non-scalar comparison
the typed tree records a call to the selected `PartialEquiv::equiv` with
its implementation evidence. A chain records each selection at its own
operator. Logical `!=` negates that call. A generic caller can get the
witness from the model bound of `PartialEq`, including through a supertrait.
A proof of the resulting relation does not supply a constructor equation.

For structural models, the Chapter 13 implementation head keeps the
original carrier and its type arguments. The list relation uses the
slice carrier, whose model is the list of element models. The kernel
checks the dictionary against that model under the implementation's
bounds. It needs the same bounds when instantiating a method contract
that selects a conditional witness.

Current law checks for user-written relations recognize a restricted set
of expressions, including corresponding field comparisons. They do not
generate general proofs of the laws. Core checks the supplied operation
and its uses. It gains no axiom for converting equivalence to sameness.

The current generic logical slice accepts explicit `Logical + Copy` type
parameters and explicit type arguments, such as `Nat` and `Prop`. Type and
value arguments remain separate; a body is checked with its type parameters
abstract. Higher-order parameters retain their domain and result identities.
The `Copy` evidence keeps possibly linear charter permissions out of this
pure fragment. This is an implementation limit, not an additional language
restriction. Logical carriers combined with trait evidence, generic parameter defaults,
logical indices and inferred type arguments remain explicit gaps. Source universe-polymorphic declarations also
remain pending: this slice uses `Sort 1`, so a proof type such as `@p` as an
ordinary type argument reports P0300 rather than conflating Prop and Type.

The elaborator checks signatures and bodies with the independent kernel. Holes
are permitted only for proofs. The current proof producer handles known proof
parameters, reflexivity, represented computation and conjunction; full `linear`
is still pending. Failed proof holes report P0312, and nonproof holes report
P0200. Logical requirements and unsupported forms are diagnosed rather than
dropped. Recursive definitions and cyclic dependencies between logical files
remain unsupported by this source slice; the accepted totality rules are not
replaced by that limitation.

Chapter 13 preserves the named procedure on `prove!`, primitive operators
and casts, as well as element reads and writes. The typed tree distinguishes a written proof term from a
procedure and an ordinary hole. The latter two can require facts that
only exist after the operands have been evaluated. Elaboration uses
disjoint ranges of its opaque hole IDs for ordinary search, computation
and linear arithmetic. A change of procedure changes the unfilled body
used for live proof reuse. Core passes the ID back to search and checks
the resulting term in the same way as an explicit proof.

Named `linear` submits the obligation to the arithmetic prover alone.
Computation can construct reflexive proofs on open terms,
conjunctions, and certificates for closed comparisons with a prelude
decider. The kernel checks the result in the original context. A failed
computation cannot fall back to a local proof of the same proposition.

Named source logical definitions are opaque from their first admission.
Each definition and its checked pointwise equation form an opaque dependent
bundle with projection exports. `unfold!(f(args))` returns its exact instantiated
`===` proof, with no ambient comparison effect. Nested helper calls remain opaque.
Equation values may be bound, returned or passed to ordinary helpers. Source
`rewrite ... by` accepts an equation expression directly and uses checked
Eq.rec transport, in source order and within lexical scope. The standard names
sym, trans, congr and subst construct checked Eq.rec terms from ordinary equality
proofs; no bodyless theorem is admitted. Annotated logical closures supply
predicates/functions, and proof-valued blocks and prove expressions are supported.
Logical lets retain their checked values.
Calls through an import alias preserve the resolved source
identity. The core independently admits every emitted logical definition,
including unused ones; the definitions then erase in both profiles/backends.
Free helpers may open in their defining module or descendants. Members also
require the same canonical receiver constructor in the caller's implementation;
inherited defaults, abstract dispatch and indirect function-value calls cannot
open a body. P0319 reports this boundary. `diff-unfolding` compares the access
policy against an independent Lean model; it is not full source elaboration.
The ordinary frontend's separate type-only command does not yet check these
logical bodies, and the Lean frontend comparison does not yet elaborate them.

A runtime guarantee that contains a resolved pure logical call selects typed
contract elaboration for that whole guarantee. Ordinary scalar functions with
one named result can receive a certificate derived from their actual lowered
body. Entry snapshots retain their identity across reassignment. Boolean
branches contribute their test facts; direct calls use the exact typed guarantee
of the checked callee at its actual arguments. The proof producer introduces
the corresponding result/proof binders, including across opaque file boundaries.
Each emitted certificate is checked again against a core-derived obligation.

Exact source-member contract matching identifies a projection from a checked
implementation dictionary with that same supplied logical declaration. It
substitutes generated binders and these explicit selections only: logical
bodies stay opaque, arithmetic is not evaluated, and an equivalent guarantee
using another declaration still rejects. Written operators and separate
guarantee entries retain their source structure. Concrete calls expose the
trait's declared predicate, with the implementation proof rechecked against it.

Runtime predicates are checked before runtime body certificates. Calls, including
recursive and mutually recursive calls across files or through a trait default,
use the callee's declared condition; every present runtime body must independently
establish its own condition. A predicate declaration is a function returning a
proposition, never evidence for that proposition. Required trait methods have no
body certificate; implementations and defaults with bodies do. Pure logical
bodies, laws and witnesses still require checked dependencies and cannot justify
themselves through a cycle. Type-growing runtime recursion remains subject to
the separate finite-instantiation check. These certificates establish partial
correctness at returns, not termination. Failed elaboration restores prior
annotations rather than exposing temporary declarations or unfinished proofs.

Runtime proof bindings, explicit `prove`, equation values and rewrites can follow
locals, assignments and calls in represented lexical blocks and Boolean branches.
Private lowering metadata maps each proof to its actual runtime boundary. An
optional core plan supplies the current model values and declared call evidence;
its erased goal must equal the ordinary core obligation. Immutable equations keep
their earlier captures across subsequent binders and assignments, while fresh
reads of moved values fail. Checked lets retain unused proof expressions for core
admission. Functions without a guarantee use a constant-True internal predicate;
this does not supply a caller with a new fact. Unit uses genuine `PUnit.{1}`,
and an uncontracted call introduces only an unknown result of its model type.

Anonymous facts and rewrites expire at their lexical block boundary. Explicit
proof exports retain their captured values. Shared source statements after
continuing, nested and repeated Boolean branches check once under a joined
context, then transport to every actual predecessor. Branch-private guarantees
are not exposed as shared facts. Mutable proof bindings recheck their explicit
templates at current captures on assignment. Named proofs retain historical
captures even after the corresponding runtime places are overwritten on each
arm. A join introduces checked erased arguments for those old values and their
dependent models, retaining the proposition's structure and reusing identical
capture relationships. It transports the stored witness from every predecessor;
it does not reprove it from private facts or retarget current runtime places.
Mixed runtime/proof exports remain unsupported. Unreachable proof-bearing subtrees are explicitly
rejected rather than silently omitted. Closed static member
predicates and their supplied/default certificates are supported. Generic runtime
implementations retain the public trait condition while separately applying the
implementation's private certificate models and bounds. Value and shared receivers bind their
entry model before the ordinary parameters, including calls through a trait bound.
Unsupported conditional entries, mutable/charter contracts,
requirements and other unrepresented bodies report P0300. An unproved represented
postcondition reports P0312 at its guarantee. Failed typed checking never falls
back to legacy search. The remaining runtime contracts and proof statements
still use the legacy path. Parameterized/associated logical interfaces,
full runtime models and logical totality remain integration work.

Bare `===` guarantees over a whole generic or aggregate formal parameter,
receiver or named result also select this typed path. Selection follows resolved
declaration identity, including parenthesized captures; no explicit `prove` or
logical helper is required. Generic identity, struct reconstruction and enum
reconstruction therefore use their actual model types at the guarantee. A wrong
field value, tag or generic return value reports P0312. Automatic selection for
contracts mentioning only calculated/projected aggregate values remains pending;
the represented model, mutable/charter and requirement limits still apply.

Logical implication lowers to a checked function type. Proof search can eliminate
conjunction facts, apply an implication to an established premise, and derive a
contradiction from incompatible Boolean equalities using Eq.rec and Bool.rec.
Candidate filters reject only incompatible rigid type heads; non-rigid terms
still use kernel conversion, including proof irrelevance. More involved proof
chains can be supplied explicitly. This adds no kernel primitive or assumption.

Logical `if` expressions with Boolean conditions check both arms and return one
common result type, including generic logical values and proof values. Each arm
receives only its own condition equation; its facts and rewrite directives end
at that arm's block. An explicitly returned proof can be bound outside. The
checked term eliminates Bool and discharges the local equation, using ordinary
kernel terms. Inferred result types cannot retain a branch-local proof binder.
Nested conditionals, declared trait defaults and common struct-model provenance
are represented. Unfolding a logical selector exposes its expression as an
ordinary equality; runtime callers can explicitly rewrite their branch condition
to prove the selected result. Proposition-valued conditions, missing-result
arms and updates to outer logical proof bindings remain explicit unsupported
cases. These expressions do not change opacity or add runtime code.

The generic max fixtures prove both inputs are below the result using only the
declared comparison guarantee and reflexivity law. Static and shared-receiver
comparison calls both execute in both profiles/backends. Concrete Bool instances cover all four input pairs; a u32 instance covers equal,
increasing, decreasing and maximum-width inputs. Both prove the same abstract
guarantee. Primitive u32/Bool eq, ne and lt instructions introduce exact facts
about their captured operands and returned Boolean. These facts describe the old
values after an operand changes; a later comparison uses the replacement values.
Other integer widths and signed primitive comparison certificates remain pending.

Proof search can weaken natural strict order to non-strict order with a checked
Nat.le.rec term. Explicit rewrites apply to both the source and weakened fact.
Fixed type-constructor heads prune impossible candidates without comparing their
arguments or universe levels; proof irrelevance still uses kernel conversion.
No primitive theorem, runtime check or proof tracking is added.


Closed logical traits have typed interfaces and checked implementation witnesses.
Their members can take ordinary pure logical values and return values or proofs;
source implementation signatures retain the declaration's structure after
parameter renaming. `T: Trait` may pass erased evidence without a logical carrier
for T. The default Discard requirement still applies; explicit ?Discard permits
a linear instantiation when no carrier value is taken or duplicated.

Default bodies check once under the logical member evidence they use. An
implementation applies the checked template, preserving private-helper proofs
across module opacity. Trait defaults remain opaque; explicitly supplied
implementation bodies require an authorized explicit opening even locally.
Cycles through helpers and defaults cannot prove their own implementation.
Lookup checks visibility and keeps competing runtime and ordinary methods;
qualified closed-trait calls preserve the selected declaration identity.
The broader outside-module trait-import rule remains a frontend integration
gap, as do source type aliases, Self-dependent interfaces, trait/member generic
parameters, associated logical types and more general member applications.
The default dependency scan conservatively requests all fields when an abstract
Self witness is passed to a generic helper; interprocedural demand is unfinished.

Ordinary generic runtime functions can carry typed certificates over abstract
models. The represented `std::logical::ModelOf<T>` path retains the source type
parameter's declaration identity; imported aliases preserve that identity.
Concrete unsigned/Boolean model arguments and generic forwarding are supported.
This is a restricted bridge for the planned standard declaration, not general
source alias/Model-associated-type elaboration. Multiple parameters, call results,
branches and cleanup retain their binder positions. The source fixture
`tests/generic-proofs.prvb` executes through both profiles and backends, including
calls between generic functions. The separate generic max fixtures additionally use comparison contracts and
reflexivity laws; identity forwarding alone does not validate that path.

Generic implementations can supply logical operations and laws under their
ordinary type parameters and declared logical bounds. Their witness is a checked
function over abstract models followed by distinct declared evidence slots. A
wrapper may prove its own supplied operation from a parameter's law, and inherited
logical defaults instantiate checked templates. Qualified receiver applications
and aliases preserve the constructor and all represented type arguments.
Unused implementation bodies still check. Current source witnesses support
closed trait interfaces and scalar/abstract parameter models; associated/indexed
families and aggregate model arguments remain explicit gaps.

Repeated concrete witness dependencies use checked logical lets to share their
construction. Runtime dictionary fields and generated instructions do not contain
this evidence. The generic implementation law/default sources combine a certified
caller with generic runtime dispatch and execute in both profiles/backends.
Generic static runtime contracts use separate checked private proof arguments,
including renamed member type parameters and inherited runtime defaults. Exact
comparison resolves only generated projections to the selected opaque member;
another logical declaration or another parameter still fails conformance.
Unused model binders are removed only after checking their complete remaining
predicate, or both certificate and derived obligation. Aggregate model values,
mutable/charter receivers and indexed evidence still require further work.
Later-call equality transport uses the proof-site bridge described above.
Typed source `loop` and `while` bodies use the actual core loop trace. Source
checking selects explicit mutable proof templates, checks their stored witnesses
on entry and every backedge, and projects them at a shared loop head. A shared
exit retains the outer context, fresh current runtime values and explicitly
carried named evidence; historical captures stay distinct from current values.
The complete certificate checks against the ordinary independently derived loop
obligation. Proofs and source bookkeeping erase before runtime lowering.

Nested and sequential loops, prior Boolean joins, multiple breaks, continues
and early returns are represented for whole unsigned scalar, Boolean, Unit and
abstract generic values. Effect summaries distinguish returning paths from
continuing paths, so return cleanup cannot change a later loop-head signature.
The core trace and ordinary obligation traverse straight-line statements without
one host-stack frame per statement. Explicit template projection reduces its
own lambdas without opening named source definitions.

Proof-valued block initializers and kept-proof assignments lower their runtime
prefix before checking the explicit final proof value. Nested blocks, branch
joins, early returns and represented loops retain lexical scopes. Only the
explicit named value survives the initializer; other learned facts and rewrite
directives end with their block. Exported proofs can retain captures of runtime
locals that have left scope, without retargeting after a write. Discarded proof
blocks check their value and export no fact. These paths use the existing checked
proof-export event and ordinary final kernel certificates. Conditional proof
values whose branches themselves mix runtime code still require extension.

Richer runtime models and mutable-call/projected effects remain incomplete. The typed shared-exit bridge exports checked failed
conditions for represented Boolean tests, negation, scalar equality/inequality
and natural order. An explicit break belonging to the loop suppresses the
export; a break in a nested loop does not. The fact names current exit values,
ends with its enclosing block and becomes historical after mutation. Effectful
and other unrepresented condition expressions still require further support.
Historical named joins still require matching proposition structure; differing compound
capture expressions need further representation. These are P2/P3/P6 follow-ups,
not full source-to-core preservation claims.

### Basic integer operations

Runtime arithmetic, comparisons, remainder, shifts, bitwise operations and
compound assignments cover u8/u16/u32/u64/u128, i8/i16/i32/i64/i128, usize and isize.
Target integers retain their source identity while operations use the selected
32/64-bit width. Unary signed negation is checked subtraction from zero.
Addition, subtraction and multiplication abort on overflow in both profiles.

Division/remainder require nonzero divisors; signed division checks MIN / -1,
while signed remainder requires a proof excluding that pair. Signed division
and remainder truncate toward zero. Shift counts are u32 and must be below
the left operand's width. Left shifts discard high bits; signed right shifts
sign-extend, including for negative odd values. Boolean bitwise operations
remain eager. Library methods (rotations, counts, wrapping/saturating variants)
are not implemented here.

Core names encode width and sign for finite integer operations. Legacy u32
names are unchanged. Both erasure paths discard this encoding only after core
checking; verified IR operand types then select backend instructions.
Binary and compound operations capture the left operand before possible
right-operand effects. Source `!=` uses `ne`, preserving its fact.

P0312 identifies missing shift/remainder proofs. Multiple candidate sites are
labelled together until core retains statement-level source provenance.
Existing source-to-core proof/certificate limitations still apply; this does
not implement general logical bit functions or typed arithmetic certificates,
nor the draft RFC 0003 assurance migration.

### Diverging binding initializers

When both branches of a binding initializer return, its empty type reaches the
enclosing block even if the binding has a different annotated type. Such a
function needs no unreachable tail expression. Nested bindings and proof-valued
bindings preserve this control fact; returning from only one branch is not
enough. Statements after the initializer still undergo type checking. Generic
move-only returns are checked and executed in both compilation profiles through
C, Cranelift and LLVM, with the corresponding source typing covered independently
by the Lean frontend reference.

### Explicit model capture

The builtin `model(x)` and imports of that declaration select the same
current model as an implicit read of `x`. Typed proof expressions and
represented postconditions support locals, parameters, results and visible
struct fields, including abstract generic models. Scalar arithmetic contracts
also support explicit capture, including `model(final(x))` for their supported
mutable parameters. A capture does not consume its place. Proofs keep the
values they read, and a fresh capture requires a readable place.

The compiler diagnoses extra arguments and a computed value in place of a
binding. Other projections, standalone model bindings in runtime bodies,
custom models, and explicit snapshots still require implementation. A user
function named `model` follows ordinary call rules.

### Declared proposition proofs

A `prop` translates its logical parameters and witness
telescopes before checking every arm's condition. The kernel admits an opaque
bundle whose fields provide the predicate, introductions for source-selected
arms, and a proof-only cases operation. Different declarations have distinct
identities, including when their conditions coincide.

`Arm(witnesses) @ proof` checks the witness arguments in order, then checks
the proof or hole against the resulting condition. The expected
`@P(arguments)` supplies the parameter instantiation. Matches cover every
arm and check against one expected proof type. A single-arm `let` scopes the
witnesses and proof of the condition to the rest of the proof-producing block.
Proofs can be used in represented runtime certificates and erase completely.

Generic propositions currently support `Logical + Copy` carriers. A
self-recursive declaration may use its applied predicate directly in an arm
condition, through conjunction or disjunction, in an implication's consequent
or in a universal quantifier's body. The kernel checks the generated map
between families, the introduction from an arm, and proof-only observation.
A recursive premise retains its own arguments when a proof is matched.
Occurrences in implication hypotheses are rejected. Recursive witness domains,
recursive index arguments, mutual declarations and other condition forms are
outside the implemented subset.

Names of arms follow the visibility of their proposition. A client that can
name the proposition can match its proof, including through an import alias.
An arbitrary `Prop` parameter does not supply an arm declaration to match.
Generic trait bounds, `Seq` and other unmodeled logical types, inferred
proof-match result types, and witness destructuring directly in a runtime body
remain open. Automatic proposition-arm unfolding is a separate design.

### Logical value parameters and std source

A pure free function can explicitly bind a logical value parameter and apply
another pure free function to a named logical binding. Type parameters and
logical values occupy their own positions in the checked binder telescope.
Applications and proofs are checked by the kernel and erase in runtime code.
The implemented opaque logical struct shape has a private scalar representation
and a distinct sealed type in the kernel. The source declaration of
`std::lifetime::Lifetime` uses this shape. A client can bind a key and prove
equalities about it. Construction and observation of the private representation
through source fields require later elaboration.

Referenced std free functions with source bodies are selected by resolved
declaration identity, including transitive calls and pure proof helpers.
Imports alone introduce names. Unwritten std bodies are rejected when used,
and this path does not admit assumptions. Executable logical generics,
indexed layout checking, permission contracts and the lifetime operations
remain open.
