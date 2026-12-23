# Logical results from function bodies

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0077; std `Scope`/`Lending` (`enter` gives a fresh lifetime from a body)
- **Rules:** `fn.result.logical`, `fn.contract.return`, `core.check.call`, `core.check.return`

## Scope

[RFC 0077](../design/rfcs/0077-logical-results-from-bodies.md) lets a
function with a body give logical results (keys such as `Lifetime`), which
only trusted bodyless functions could give before.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| L1 | May any function have logical results, or only trusted bodyless ones? | (a) any function; (b) trusted bodyless only, as today | (a), decided |
| L2 | May a body return the result alone, leaving its keys to the value's type? | (a) yes, when the result's type names every key; the tuple form also stays; (b) no, always return every result as a tuple | (a) |
| L3 | Which named results are keys? | (a) those whose type is a logical struct with no type parameters, a private field and `Copy` (`Lifetime`, `AllocId`), decided by the declaration; other logical results stay parts of the result, as in RFC 0005; (b) those whose type carries an explicit key marker; (c) every named result of a logical type | (a) |
| L4 | How is the lending condition kept when a body may return `begin_shared`'s key? | (a) only a `Scope::enter` or `ScopeMut::enter` implementation may return it, stated in `life.lend` and reviewed in std (both functions are private to `std::lifetime`); (b) state the condition in their signatures (lending redesign) | (a) |
| L5 | Is a result of a trait's own logical type (`k: Self::Key`) a key in every implementation, whatever type it chooses? | (a) yes, so `type Key = Nat` can implement `Scope`; (b) no, only the types of L3 | (a) |

## Log

- 2026-12-13 02:25Z: owner chose L1 (a), "Yes, any fn (widen it)", in the thread "Bring resolution and type checking up to subset", after the Scope thread's `enter` met the trusted-only rule.
- 2026-12-13: decision card on L2 posted, recommending (a). RFC 0077 drafted; build on `claude/logical-results-types`.
- 2026-12-13: fresh adversarial review (4 high, 6 medium, 2 low). Fixed: key defined by declaration, inference once per value (arms must agree), unfixed keys and unheld permissions diagnosed, tuple patterns do not bind keys, reject examples added. Raised L4 (lending condition).
- 2026-12-23: merged current main; permissions spelled `Alive<k>` (RFC 0080). Raised L5 while writing a `Scope` outside `std`: with `type Key = Nat`, `enter` cannot match the trait's signature.
