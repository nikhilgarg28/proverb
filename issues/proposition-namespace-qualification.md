# Qualification when a proposition and a type share a name

- **Kind:** decision
- **Status:** open
- **Blocks:** Complete namespace resolution for qualified proposition constructors
- **Rules:** `mod.names.namespace`, `mod.names.module`, `logic.prop.build`

## Question

N1 separates type and value names. A proposition family evaluates to a
`Prop` (`logic.prop`) and is used in expressions and after `@`.
`logic.prop.build` also qualifies its proof constructors as `P::Arm`.
N12 specifies the type namespace for module/type prefixes, but the
accepted record does not classify this proposition-constructor prefix
when another type or module has the same spelling.

```
prop P { Arm => { true } }
struct P {}
// Does P::Arm name the proof constructor, a member of the struct,
// or require explicit disambiguation?
```

Options include resolving proposition constructors in a dedicated syntactic
context; reserving the family name in both namespaces; or requiring an
explicit alias/disambiguation when the two namespaces compete. These differ
on which declarations may coexist and which existing path wins. This is
not a request to reopen N1, N12 or the named-field struct decision.

The implementation retains unambiguous proposition expressions and
constructor paths. A competing type/proposition qualifier is explicitly
reported as unsupported (P0114), rather than choosing one language meaning.
This is an implementation boundary, not a decided rejection. Distinct
declaration names avoid the ambiguity; aliasing an import of a shared
spelling imports both namespaces and does not disambiguate it. Exact manifest
encoding remains the separate existing package-formats decision in PR #36.

## Log

### 2026-12-01, name-binding reconciliation

Raised while separating namespaces in both independent frontend resolvers.
The old resolver had one namespace, so it could not represent this new
combination. No owner choice is recorded here; unrelated namespace,
visibility and pipeline implementation proceeds.
