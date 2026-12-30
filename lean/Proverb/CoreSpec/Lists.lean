import Proverb.CoreSpec.Kernel
import Proverb.CoreSpec.Integers
import Proverb.CoreSpec.ListLemmas

/-!
# Lists, the logical twin of arrays and slices

An array or a slice snapshots to the list of its elements' snapshots
(RFC 0031), so the prelude has a list, as it has `Nat` for the unsigned
integers:

* `List T`, with constructors `List.Nil` and `List.Cons x rest`. `std`
  declares the same type in its own source (language item `list`), and
  elaboration checks that declaration is exactly this one, so `std`'s
  `List` is this type and nothing of `std` is trusted for it.
* `List.length T l`, the number of elements, by the recursor. An array's
  snapshot carries `List.length` of its list equal to its type's length.
  `std`'s own `len` is an ordinary logic fn; proof search, not Core, knows
  that the two agree.
* `List.get`, `List.modify`, `List.take`, `List.drop`, `List.replicate` and
  their length lemmas (`ListLemmas`), through which Core reads and writes
  the contents of arrays and slices.
-/
namespace Proverb.CoreSpec.Kernel.Lists
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Integers

def listInductive : ProofKernel.Inductive :=
  let ty : KTerm := .sort (.param 0)
  let L (t : KTerm) : KTerm := .app (.constant "List" [.param 0]) t
  let nil : ProofKernel.Ctor := { name := "List.Nil", type := .pi ty (L (.bound 0)) }
  let cons : ProofKernel.Ctor := { name := "List.Cons", type := .pi ty (.pi (.bound 0) (.pi (L (.bound 1)) (L (.bound 2)))) }
  { name := "List", levelParams? := some 1, params := 1, type := .pi ty ty, ctors := [nil, cons] }

/-- A program with the prelude's list. -/
def withLists (P : Program) : Program :=
  { P with inductives := listInductive :: P.inductives,
           definitions := Exported.merge P.definitions ListLemmas.definitions }

end Proverb.CoreSpec.Kernel.Lists
