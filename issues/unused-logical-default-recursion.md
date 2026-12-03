# Self calls in an unused logical default

- **Kind:** decision
- **Status:** open
- **Blocks:** complete source logical-default totality checking
- **Rules:** `logic.fn.total`, `gen.trait.default`, `core.check.generic-logic`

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
