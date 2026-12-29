import Reference.Validity.SepPairs

/-! The invariant for independent accesses. A reborrow through
a hold uses that hold's authority, so is not a second independent
access. Paths refer to the terms fixed at acquisition. -/
namespace Reference.Validity.SepSafety
open SepFootprint SepPair SepPairs

variable (v : Valuation) (k : SepProof.Kernel)

-- spec: core.check.apart core.check.call values.exclusive core.check.hold
def Compatible (x y : Use) := Share v x.place y.place → Shared (x,y)

-- spec: core.check.apart core.check.call values.exclusive core.check.hold
theorem symmetric (h : Compatible v x y) : Compatible v y x := by
  rintro ⟨eq,_,a,b⟩
  exact And.symm (h ⟨eq.symm,_,b,a⟩)

-- spec: core.check.apart core.check.call values.exclusive
theorem call (sound : SepProof.Correct k v) (perm : List.Perm (pairs xs) ps)
    (ok : (SepProof.stage k ts).check ps = .ok ()) : xs.Pairwise (Compatible v) := by
  apply (coverage ..).mp
  intro p m
  exact SepProof.safe k sound ok (perm.mem_iff.mp m)

-- spec: core.check.apart core.check.hold values.exclusive
theorem acquire (sound : SepProof.Correct k v) (perm : List.Perm (against x xs) ps)
    (ok : (SepProof.stage k ts).check ps = .ok ()) (old : xs.Pairwise (Compatible v)) :
    (xs ++ [x]).Pairwise (Compatible v) := by
  have h : ∀ y ∈ xs, Compatible v x y :=
    (holds ..).mp (fun _ m => SepProof.safe k sound ok (perm.mem_iff.mp m))
  rw [List.pairwise_append]
  refine ⟨old,by simp,?_⟩
  intro y m z eq
  rw [List.mem_singleton] at eq
  cases eq
  exact symmetric _ (h _ m)

-- spec: core.check.apart core.check.hold values.exclusive
theorem release (old : xs.Pairwise (Compatible v)) (remain : List.Sublist ys xs) :
    ys.Pairwise (Compatible v) :=
  List.Pairwise.sublist remain old

-- spec: core.check.apart core.check.call values.exclusive values.exclusive.elements elab.element
theorem inferred (s : SepHoles.Solver) (rechecks : SepHoles.Rechecks s k)
    (sound : SepProof.Correct k v) (perm : List.Perm (pairs xs) ps)
    (ok : (SepHoles.stage s).check ps = .ok ts) : xs.Pairwise (Compatible v) :=
  call v k sound perm (SepHoles.recheck s k rechecks ok)

-- spec: core.check.apart core.check.hold values.exclusive values.exclusive.elements elab.element
theorem hold (s : SepHoles.Solver) (rechecks : SepHoles.Rechecks s k)
    (sound : SepProof.Correct k v) (perm : List.Perm (against x xs) ps)
    (ok : (SepHoles.stage s).check ps = .ok ts) (old : xs.Pairwise (Compatible v)) :
    (xs ++ [x]).Pairwise (Compatible v) :=
  acquire v k sound perm (SepHoles.recheck s k rechecks ok) old

end Reference.Validity.SepSafety
