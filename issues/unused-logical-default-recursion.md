# Self calls in an unused logical default

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s choice to reject non-decreasing logical defaults at declaration, recorded below
- **Blocks:** complete source logical-default totality checking
- **Rules:** `logic.fn.total`, `gen.trait.default`, `core.check.generic-logic`

## Decision

The owner chose A: check logical defaults for recursion at declaration time,
including defaults no implementation selects. A self call to the same logical
trait member must demonstrably decrease under the ordinary structural/measure
recursion rules. The non-decreasing `Self::law(n)` example below is rejected at
the declaration; an override or absence of implementations does not exempt it.
Actual cyclic implementation witnesses remain rejected independently.

This closes the owner question, not the implementation task. P7 in
[generic-proof-completion](generic-proof-completion.md) tracks declaration-level
checking and structural/measure recursion support. No new recursion-depth limit,
mutual-recursion exception or trusted witness is authorized by this decision.

## Question

Is an abstract call to the same trait member in a logical default a recursive
call under `logic.fn.total`, even when no implementation selects that default?

For example:

```proverb
trait Bad {
    logic fn law(n: Nat) -> @(n === n + 1) { Self::law(n) }
}
```

The current source fragment checks a default as a function of its declared
member evidence. This unused template is the total function that returns its
argument; it establishes no implementation and no closed false proof. If an
implementation selects the default, the logical witness dependency is cyclic
and is rejected. Supplying an override does not select the template.

The source totality rule says every recursive call must decrease, but does not
explicitly settle whether abstract dispatch that an override could replace is
a recursive call at this declaration boundary. The accepted core rule rejects
self-assumed implementation witnesses; that protection remains required under
either option.

## Options

A. Reject a self call in a logical default at declaration time unless it meets
the normal structural/measure recursion rule. This gives the strongest local
signature/body check and rejects unusable templates early, but requires an
explicit declaration-level dispatch criterion. Recommended for this example,
subject to the owner's choice of the broader criterion.

B. Permit the unused abstract template, then require a well-founded checked
implementation witness for every actual instantiation. This preserves the
current fragment's behavior and can accommodate override-dependent defaults,
but a trait can contain defaults that no implementation can select. Define how
this interacts with the existing ban on mutual logical recursion before claiming
complete source totality support.

This is separate from whether a supplied implementation law may unfold its
own operation definitions. No acceptance boundary is changed while this question
is open. Structural/measure recursion remains an implementation gap, and the
current generic-core build is not described as providing full source totality.

## Log

### 2026-12-02, adversarial review during PR #59 implementation

Recorded while adding dependent logical signatures. Read-only review confirmed
that the unused template is not itself a false-proof admission, and that the
accepted rules do not explicitly settle the declaration-level recursion boundary.
The existing rejection for selecting a cyclic default remains in place.

### 2026-12-04, owner chooses declaration-level rejection

The owner answered “A — reject non-decreasing logical defaults at declaration.”
Recorded that choice and closed the decision. Implementation remains open in P7;
the independent cyclic-witness check remains required.

### 2026-12-04, direct-call implementation in the completion branch

The build now detects direct self-calls by resolved member identity while
checking an unused or overridden logical default. Without a declared measure,
repeating every source parameter (including the zero-argument case) reports
P0312 at the call and labels the declaration. Qualified and parenthesized calls
are covered; other required laws remain callable. Changed arguments, declared
measures and higher-order self references report the explicit P0300
implementation gap. Measure obligations need their actual path premises,
including unreachable paths, and are not decided from argument spelling.

Native and source mutations demonstrate that the direct rejection tests fail
when weakened. This is partial P7 implementation: helper-mediated and mutual
source declaration cycles, decreasing recursion and the remaining totality
obligations stay open in the completion task. The accepted decision is unchanged.

### 2026-12-04, direct mutual-default declaration cycles

The completion branch also builds a graph of direct resolved member references
between default bodies. Mutually dependent groups reject when unused or
overridden, with one source diagnostic per group; required members have no
body edge. References stored in local logical function values retain their
identity. The independent Lean graph model and Rust component checker agree
on all 64 three-member graphs. Helper-mediated declaration cycles and complete
decreasing recursion remain implementation work; this does not change the
owner's decision or claim full source totality.

Before publication, review distinguished definite calls from stored function
values. Only definite mutual-call cycles report P0312. A reference cycle through
function values remains P0300 pending higher-order call provenance; unused
references are not declared to violate totality. Acyclic function values remain
supported. This narrows the partial implementation claim, not the owner rule.

### 2026-12-04, represented helper-mediated declaration cycles

The completion branch now follows unchanged source type identity through ordinary
generic helper arguments, including permutations and imported declarations.
A cycle returning to a default on the same abstract Self rejects at declaration,
even without an implementation or with an override. Another nominal type does
not become Self because its runtime layout or logical model agrees. Native and
source identity-propagation mutations fail when weakened and pass after restoring
the checks. Higher-order calls, associated/indexed helper argument forms and
complete structural/measure recursion remain in P7; the accepted decision is
unchanged.
