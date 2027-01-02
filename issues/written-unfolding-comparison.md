# Proof search misses equalities with written openings

- **Kind:** compiler bug
- **Status:** open
- **Blocks:** nothing
- **Rules:** `logic.unfold.scope`, `logic.unfold.open`

The compiler reports P0312 for five valid proofs. A written opening
can stand for either its call or one instantiated layer of its body.
Each occurrence makes that choice independently, including inside
the arguments of a call.

```rust
logic fn id(x: bool) -> bool { x }
logic fn in_argument(a: bool) -> @(id(id(a)) === id(unfold!(id(a)))) { _ }
logic fn both_layers(a: bool) -> @(id(id(a)) === unfold!(id(unfold!(id(a))))) { _ }
logic fn turned(a: bool) -> @(id(a) === unfold!(id(a))) { prove!(unfold!(id(a)) === id(a)) }
logic fn twice(x: bool) -> bool { id(x) }
logic fn chain_in(a: bool) -> @(id(unfold!(twice(a))) === id(unfold!(id(a)))) { _ }
logic fn pick(x: bool, y: bool) -> bool { x }
logic fn mixed(a: bool, b: bool) -> @(pick(unfold!(pick(a, b)), pick(b, a)) === pick(a, unfold!(pick(b, a)))) { _ }
```

In `in_argument` and `both_layers`, keeping the calls gives
`id(id(a))` on both sides. In `turned`, the proof and its required type
both read as the reflexive equality of `id(a)`. In `chain_in`, expand
only `twice`. In `mixed`, expand the left opening and keep the right
call. Both sides then read as `pick(a, pick(b, a))`.

The compiler accepts the nearby example `id(id(a)) === unfold!(id(id(a)))`.
These examples require no implicit opening of a closed definition.

## Log

### 2027-01-02, PR #1354

[Review and examples](https://github.com/nikhilgarg28/proverb/pull/1354#issuecomment-8296807563).
