# A generic function's lifetime parameter can hide a key in a trait value

- **Kind:** soundness
- **Status:** closed
- **Closed by:** the owner, 2026-12-10, accepting RFC 0053 (PR #166), whose open-name rule replaces the key reading
- **Rules:** `gen.any.keys`, `gen.any.closed`

## What is accepted

`gen.any.keys` requires the trait value type to mention every dependency of
a witness, and defines the dependencies as the `using` keys and destructured
types the witness mentions. Inside a generic function, a lifetime parameter
`k` is neither, so this is accepted:

```
struct Keep<k: Lifetime> { r: Ref<k, Set<u32>>, n: u32 }
impl<k: Lifetime> Show for Keep<k> { fn show(&self) -> u32 { self.n } }
type AnyShow = Any<|S: Show| Box<S>>;

fn wrap<k: Lifetime>(r: Ref<k, Set<u32>>) -> AnyShow {
    AnyShow(Box::new(Keep { r, n: 0 }))          // accepted: k is not a using key
}

fn leak(v: &mut Vec<AnyShow>, set: &Set<u32>) {
    using r = set.lend();
    v.push(wrap(r));                              // the key of r is hidden in v
}
```

## Why it should not be

It is the decided rejection `litmus-packages/trait-values/key-through-signature.reject.json`
with the construction moved into a generic function. The Lean spike does not
cover it: `spikes/any-lean/AnyLean/Gen.lean` substitutes only type
parameters, and keys are atoms there.

## Impact

A value that depends on a lent borrow outlives the `using` scope inside a
trait value. Nothing is implemented yet, so no compiled program is affected.

## Log

### 2026-12-08, RFC 0022 review

Found by the independent review of RFC 0022 while stating `core.any.witness`.
RFC 0022 proposes counting lifetime parameters as keys (decision C4 in
[trait-values-core-shape](trait-values-core-shape.md)).

### 2026-12-10, RFC 0053 accepted

RFC 0053 revised `gen.any.keys` and `gen.any.closed`: a trait value type
mentions every open logical name its witnesses mention, and a function's
lifetime parameter is an open name unless bounded `Closed`. The program
above is rejected (`litmus-packages/trait-values/key-through-lifetime-parameter.reject.json`).
The rule is not implemented yet, so this issue stays open until a checker
rejects the program.
