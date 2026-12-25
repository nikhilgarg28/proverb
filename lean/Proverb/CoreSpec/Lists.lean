import Proverb.CoreSpec.Kernel
import Proverb.CoreSpec.Integers
import Proverb.CoreSpec.ListLemmas
import Proverb.CoreSpec.CertLemmas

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
  let ty : KTerm := .sort 1
  let L (t : KTerm) : KTerm := .app (.constant "List" []) t
  let nil : ProofKernel.Ctor := { name := "List.Nil", type := .pi ty (L (.bound 0)) }
  let cons : ProofKernel.Ctor := { name := "List.Cons", type := .pi ty (.pi (.bound 0) (.pi (L (.bound 1)) (L (.bound 2)))) }
  { name := "List", params := 1, type := .pi ty ty, ctors := [nil, cons] }

/-- `List.length T l`: `0`, and the length of the rest plus one. -/
def length : ProofKernel.Definition :=
  let L (t : N) : N := .app (.c "List") t
  defn "List.length" (.pi "T" (.sort 1) (.pi "_" (L (.v "T")) nat))
    (.lam "T" (.sort 1) (.lam "l" (L (.v "T"))
      (ap (.c "List.rec" [1]) [.v "T", .lam "_" (L (.v "T")) nat, .nat 0,
        .lam "x" (.v "T") (.lam "r" (L (.v "T")) (.lam "ih" nat (ap (.c "Nat.add") [.v "ih", .nat 1]))), .v "l"])))

/-- A program with the prelude's list. -/
def withLists (P : Program) : Program :=
  { P with inductives := listInductive :: (CertLemmas.inductives ++ P.inductives),
           definitions := Exported.merge (Exported.merge (P.definitions ++ [length]) ListLemmas.definitions) CertLemmas.definitions }

end Proverb.CoreSpec.Kernel.Lists
