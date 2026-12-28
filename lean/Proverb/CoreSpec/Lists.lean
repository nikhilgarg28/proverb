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

/-- The motive of a logical if carries its branch equality.
Use that motive so the step agrees even on a symbolic byte. -/
def textBelow : ProofKernel.Definition :=
  let test := nble (succ (.v "x")) (.v "limit")
  let motive := N.lam "c" bool (.pi "_" (eqT bool test (.v "c")) nat)
  let arm (v out : N) := N.lam "_" (eqT bool test v) out
  defn "Bytes.below" (.pi "_" nat (.pi "_" nat natFn2)) <|
    .lam "x" nat <| .lam "limit" nat <| .lam "a" nat <| .lam "b" nat <|
      ap (.c "Bool.rec" [1]) [motive, arm no (.v "b"), arm yes (.v "a"), test, reflT bool test]

/-- UTF-8 validation over a snapshot, using the states of Machine.ByteScalars.
State 0 is the boundary between code points, 1..3 count continuation
bytes, 4..7 restrict the first continuation, and 8 is failure. -/
def textStep : ProofKernel.Definition :=
  let below (x : N) (limit : Nat) (a b : N) :=
    ap (.c "Bytes.below") [x, .nat limit, a, b]
  let s := N.v "s"
  let b := N.v "b"
  let table (x : N) (entries : List (Nat × N)) : N :=
    entries.foldr (fun (n, v) acc => below x n v acc) (.nat 8)
  let first := table b [(128, .nat 0), (194, .nat 8), (224, .nat 1), (225, .nat 4),
    (237, .nat 2), (238, .nat 5), (240, .nat 2), (241, .nat 6),
    (244, .nat 3), (245, .nat 7)]
  let next := table s [(2, .nat 0), (3, .nat 1), (4, .nat 2),
    (5, below b 160 (.nat 8) (.nat 1)), (6, below b 160 (.nat 1) (.nat 8)),
    (7, below b 144 (.nat 8) (.nat 2)), (8, below b 144 (.nat 2) (.nat 8))]
  defn "Bytes.advance" natFn2 <| .lam "s" nat <| .lam "b" nat <|
    below s 1 first (below b 128 (.nat 8) (below b 192 next (.nat 8)))

/-- Carry the DFA state through a list and accept only a complete final code point. -/
def textState : ProofKernel.Definition :=
  let range := N.c (fitsName 8 false)
  let byte := ap (.c "PSigma" [1,0]) [nat, range]
  let bytes := N.app (.c "List") byte
  let predicate := N.pi "_" nat (.sort 0)
  let x := ap (.c "PSigma.fst" [1,0]) [nat, range, .v "x"]
  let endState := N.lam "s" nat (eqT nat (.v "s") (.nat 0))
  let step := N.lam "x" byte <| .lam "xs" bytes <| .lam "ih" predicate <|
    .lam "s" nat <| .app (.v "ih") (ap (.c "Bytes.advance") [.v "s", x])
  defn "Bytes.remaining" (.pi "_" bytes predicate) <| .lam "bs" bytes <|
    ap (.c "List.rec" [1]) [byte, .lam "_" bytes predicate, endState, step, .v "bs"]

/-- A program with the prelude's list. -/
def withLists (P : Program) : Program :=
  { P with inductives := listInductive :: P.inductives,
           definitions := Exported.merge (P.definitions ++ [length, textBelow, textStep, textState]) ListLemmas.definitions }

end Proverb.CoreSpec.Kernel.Lists
