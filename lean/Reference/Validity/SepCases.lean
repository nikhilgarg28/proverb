import Reference.Validity.SepEvidence
import Reference.Validity.SepIndex
import Reference.Validity.SepSafety

/-! Project the litmus cases onto separation. Unknown index
terms need not have distinct denotations. Even in-bounds indices
can be equal in a model of the caller's precondition. -/
namespace Reference.Validity.SepCases
open SepPath SepPair SepFootprint SepEvidence

-- spec: core.check.apart values.exclusive.elements values.exclusive.fields
def root : Place := ⟨0,[]⟩

-- spec: core.check.apart values.exclusive.elements
def number : Goal → Nat
  | .different i j => 4 * i + j
  | .outside i _ _ => i
  | .disjoint _ b _ _ => b

-- spec: core.check.apart values.exclusive.elements
def solve := solver id number

-- spec: core.check.apart values.exclusive.elements
def check := kernel id number

-- spec: core.check.apart values.exclusive.elements
def item (i : Nat) : Use := ⟨SepIndex.element root i,.write⟩

-- spec: core.check.apart
def range (lo hi : Nat) : Use := ⟨⟨0,[.range lo hi]⟩,.write⟩

-- spec: core.check.apart values.exclusive.elements elab.element
theorem empty :
    (SepHoles.stage solve).check [(range 0 3,range 3 3)] = .ok [3] := by rfl

-- spec: core.check.apart
theorem empty_core :
    (SepProof.stage check [3]).check [(range 0 3,range 3 3)] = .ok () :=
  SepHoles.recheck _ _ (rechecks id number) empty

-- spec: core.check.apart
theorem shared :
    (SepHoles.stage solve).check
      [({range 0 3 with mode := .read},{item 0 with mode := .read})] = .ok [] := by rfl

-- spec: core.check.apart
theorem overlap :
    (SepHoles.stage solve).check [(range 0 3,{item 0 with mode := .read})] =
      .error (.inr ()) := by rfl

-- spec: core.check.apart
theorem reverse :
    (SepHoles.stage solve).check [(item 3,range 0 3)] = .ok [3] := by rfl

-- spec: core.check.apart
theorem intersect :
    (SepHoles.stage solve).check [(range 1 4,range 0 2)] = .error (.inr ()) := by rfl

-- spec: core.check.apart
theorem reflexive :
    (SepHoles.stage solve).check [(range 3 3,range 3 3)] = .error (.inl ()) := by rfl

-- spec: core.check.apart
theorem nested :
    (SepHoles.stage solve).check
      [(⟨⟨0,[.range 1 5,.elem 1]⟩,.write⟩,⟨⟨0,[.range 1 5,.elem 2]⟩,.write⟩)] =
      .ok [6] := by rfl

-- spec: core.check.apart values.exclusive.elements
theorem ends_goal (v : Valuation) (n : Nat) (h : 2 ≤ n) (l : v 0 = 0) (r : v 1 = n-1) :
    Holds v (.different 0 1) := by
  unfold Holds; omega

-- spec: core.check.apart values.exclusive.elements elab.element
theorem ends (v : Valuation) (n : Nat) (h : 2 ≤ n) (l : v 0 = 0) (r : v 1 = n-1) :
    (SepHoles.stage (solver v number)).check (SepIndex.swap root .slice 0 1) =
      .ok [1] :=
  (SepIndex.builtin _ _ _ (.inr rfl) ..).mpr
    ⟨by decide,1,⟨ends_goal v n h l r,rfl⟩,rfl⟩

-- spec: core.check.apart values.exclusive.elements elab.element
theorem any_index (s : SepHoles.Solver) (k : SepProof.Kernel)
    (ok : SepHoles.Rechecks s k) (sound : ∀ v : Valuation,
      v 0 < n → v 1 < n → SepProof.Correct k v) (nonempty : 0 < n) :
    (SepHoles.stage s).check (SepIndex.swap root .slice 0 1) = .error (.inr ()) :=
  SepHoles.impossible s k ok (sound (fun _ => 0) nonempty nonempty)
    (SepIndex.demand root (by decide : 0 ≠ 1)) (.head _) (fun ne => ne rfl)

-- spec: core.check.apart values.exclusive.elements
theorem vec (s : SepHoles.Solver) (v : Valuation) (_l : v i < n) (_r : v j < n)
    (_ne : v i ≠ v j) :
    (SepHoles.stage s).check (SepIndex.swap root .accessor i j) = .error (.inl ()) :=
  SepIndex.accessor ..

-- spec: core.check.apart values.exclusive.elements
theorem array :
    (SepHoles.stage solve).check (SepIndex.swap root .array 0 1) = .ok [1] := by rfl

end Reference.Validity.SepCases
