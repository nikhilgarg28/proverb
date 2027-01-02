# Two failures deriving PartialEquiv for generic models

- **Kind:** task
- **Status:** closed
- **Closed by:** shared implementation bounds and explicit premises for generated relation laws on the macro branch
- **Blocks:** using the library equality derive on these generic products
- **Rules:** `gen.std.logical`, `core.check.trait`

The two programs below use only the model derive. Neither asks for a
runtime equality implementation. Run each with `proverb run`. Both
should return 43. The controls isolate the type dependency that changes
the outcome. Keep the Core check and the generated proof obligations.

## A bound on the parameter

```proverb-loose
use std::logical::PartialEquiv;
#[derive(Model(derive(PartialEquiv)))]
struct Row<T: PartialEq> { a: T }
fn main() -> u32 { 43u32 }
```

P0907 reports a witness of PartialEquiv that does not have its
interface type. Removing `: PartialEq` gives 43. Check the evidence
chosen for the field relation when the parameter already supplies
model equivalence through the runtime trait.

## A field whose type applies another generic record

```proverb-loose
use std::logical::PartialEquiv;
#[derive(Model(derive(PartialEquiv)))]
struct Pair<A> { x: A }
#[derive(Model(derive(PartialEquiv)))]
struct Row<T> { value: Pair<T> }
fn main() -> u32 { 43u32 }
```

P0300 points at the second Model request and reports an unsupported
proof in the generated relation. Replacing the field type `Pair<T>`
with `T`, keeping the Pair declaration, gives 43.

## Log

### 2026-12-31, checking the macro port

Reproduced both reductions and controls with c129d36c4. Larger versions
also fail with the library equality derive installed and no equality
derive requested on either type.

### 2026-12-31, keeping one dictionary per resolved implementation bound

The model derive added PartialEq to a parameter that already required it.
Collecting each application once in first occurrence order for the
implementation and its members fixes the first example. The reduced
program, an additional Clone bound, a second explicit PartialEq bound
and the unbounded control all returned 43. The nested case still failed
with P0300 on this compiler.

### 2026-12-31, giving the field law its premises

The field law call used an untyped proof hole while the nested relation
signature was still unavailable. The generated proof now asks for each
field proposition explicitly. Its evidence still comes from the opened
relation. Both reductions returned 43 on the primary compiler. The
source runs model-repeated-bound and model-nested-generic cover both
failures. The latter also distinguishes changes to each nested field and
to the enclosing record.
