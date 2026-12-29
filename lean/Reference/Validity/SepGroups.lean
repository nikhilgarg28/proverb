import Reference.Validity.SepSafety
import Reference.Validity.LoanErase

/-! Expanded components keep their resolved paths and modes.
Projecting to the underlying places commutes with comparing
all of them, including across argument boundaries. -/
namespace Reference.Validity.SepGroups
open LoanErase SepPair SepPairs

variable (resolveUse : Nat → Use)

-- spec: core.check.apart core.check.place-tuple.proofs values.place.tuple
def uses : Tree → List Use
  | .nil => []
  | .one i ps => resolveUse i :: uses ps
  | .node qs ps => uses qs ++ uses ps

-- spec: core.check.apart core.check.place-tuple.proofs values.place.tuple
theorem components (ok : (LoanCore.pipeline e xs).check s = .ok r) :
    uses resolveUse (erase r.core.parts) = uses resolveUse (original s) := by
  have h : Except.ok (ε := Unit) (erase r.core.parts) = .ok (original s) := compiled ok
  exact congrArg _ (Except.ok.inj h)

-- spec: core.check.apart core.check.place-tuple.proofs values.place.tuple
theorem expanded (ok : (LoanCore.pipeline e xs).check s = .ok r)
    (pre post : List Use) :
    pairs (pre ++ uses resolveUse (erase r.core.parts) ++ post) =
      pairs (pre ++ uses resolveUse (original s) ++ post) := by
  rw [components resolveUse ok]

-- spec: core.check.apart core.check.place-tuple.proofs values.place.tuple values.exclusive
theorem together (ok : (LoanCore.pipeline e xs).check s = .ok r)
    (k : SepProof.Kernel) (sound : SepProof.Correct k v)
    (perm : List.Perm (pairs (pre ++ uses resolveUse (erase r.core.parts) ++ post)) ps)
    (proof : (SepProof.stage k ts).check ps = .ok ()) :
    (pre ++ uses resolveUse (original s) ++ post).Pairwise (SepSafety.Compatible v) := by
  rw [expanded resolveUse ok] at perm
  exact SepSafety.call v k sound perm proof

end Reference.Validity.SepGroups
