# 94. Proposed optimization hints

[Proposed RFC 0094](../design/rfcs/0094-optimization-hints.md) proposes seven
functions in `std::hint` and three declaration attributes. All examples
in this chapter describe the proposal.

## Function definitions

r[hint.function]
After configuration, a runtime function or method with a Proverb body
may carry each of the following attributes once. This includes a generic
definition, a default method body and a defined extern function. Reject
other placements, repeated attributes, missing or extra fields and
unknown choices. The names and choices below are literal, case-sensitive
attribute tokens. They require no imports.

| Form | Request |
|---|---|
| `#[attr(Cold)]` | Expect few calls and favor space on this path. |
| `#[attr(Inline { mode: Prefer })]` | Bias the normal decision toward inlining. |
| `#[attr(Inline { mode: Always })]` | Attempt every eligible direct call even above the usual size budget. |
| `#[attr(Inline { mode: Never })]` | Request that the optimizer keep the function out of line. |
| `#[attr(Optimize { goal: Size })]` | Favor small code for this body. |

Absence leaves the decision to the build profile. Distinct attributes
compose. An explicit inline mode takes precedence over incidental inline
preferences from Cold or Size. Hints belong to the selected body, including
its specializations. An override inherits no hint from a default body.
All requests are advisory. A valid definition remains valid if the target,
profile or optimizer ignores a request. No request changes linkage, an ABI,
a proof obligation, a permission or the set of allowed observable behaviors.

## Ordinary calls

r[hint.condition]
The functions `likely`, `unlikely` and `unpredictable` in `std::hint` each
take one `bool` by value, evaluate the argument once and return it unchanged.
The first two request a bias toward true and false respectively. The third
signals difficulty predicting the outcome without assigning a probability.
All three can annotate an `if` condition or the first argument of `select`.
An `if` still evaluates only its taken arm. For a direct call to any of
these items, the facts available on the true and false paths are exactly
those of the wrapped condition, including short-circuit consequences.
Neither outcome is a fact before the branch. This transparency does not
extend the scope of names or the lifetime of an access.

r[hint.value]
`std::hint::select<T: Copy>(c: bool, a: T, b: T) -> T`
returns `a` when `c` is true and `b` otherwise. It requests value selection
without a prediction. Both candidates are ordinary
by-value arguments. All argument evaluations follow the normal call
order and abort rules. `std::hint::black_box<T: Copy>(x: T) -> T`
returns `x` and requests that optimization treat its input as consumed
and its result as opaque for benchmarking. Neither function promises
a particular instruction, evaluation time, synchronization or secrecy.

r[hint.prefetch]
`std::hint::prefetch_read<T: ?Discard>(x: &T)` and
`std::hint::prefetch_write<T: ?Discard>(x: &mut T)` return unit and
request preparation of the addressed storage for a future read or write.
Both require an ordinary valid loan for the call. Both leave the entire
place unchanged and restore its permissions. No initialization, logical
read or write of the payload, address escape, synchronization or extra
access is authorized. The absence of a hardware request never suppresses
argument evaluation or its checks.

## Public contracts

All seven functions require an import or qualification. Their public
declarations have no needs block. The following gives blocks are part
of the signatures. Here `r` names the result and `x` the sole input.

| Function | Postcondition |
|---|---|
| likely, unlikely, unpredictable, black_box | `gives(@(r === x))` |
| select | `gives(@((c ==> r === a) && (!c ==> r === b)))` |
| prefetch_read | No gives block |
| prefetch_write | `gives(@(final!(x) === x))` |

The ordinary function pointer rule (`fn.pointer.from`) excludes every
function with a gives block. An otherwise eligible indirect call, such
as a call to a contract-free wrapper, can lose the optimization.
