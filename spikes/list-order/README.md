# Can a list use the same predicate name as an executable slice?

Run `proverb check --std "$PWD/std" spikes/list-order/ordered.prvb`
from the repository root on the branch with the ordered slice API.

The [example](ordered.prvb) adds a local trait with the logical method
`xs.is_sorted()` for a list of partially ordered elements. A second
trait supplies the two proof directions for a slice of u32. The client
obtains the list proposition from a successful runtime check, then uses
it to satisfy the precondition of binary search without another scan.

`Snap<[T]>` carries an element list and a length bound. The compiler
rejects a direct assignment to `List<Snap<T>>`. The `snapshots`
projection extracts the list, and `project` applies the element model.
That second step matters because ordering on a runtime type is specified
on its model, which may omit some of the stored fields.

The names coexist because the receivers differ. The list method is
generic. The slice equivalence proof covers u32. This example changes
no standard library declarations.
