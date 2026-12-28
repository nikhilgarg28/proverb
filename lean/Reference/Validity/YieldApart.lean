import Reference.Validity.YieldNames

/-! Simultaneous loans at a return. The environment contains
the active reservations at the fixed paths that created them.
An access through a held name uses that name as its root. A direct
use of the underlying parent still meets the original reservation.
Already established pairs inside the environment need no new proof. -/
namespace Reference.Validity.YieldApart
open SepPair SepPairs SepFootprint YieldBase YieldColumns

-- spec: fn.accessor.one core.check.accessor-def core.check.hold
def access (p : Port) : Use := ⟨p.2,mode p.1⟩

-- spec: fn.accessor.one core.check.accessor-def core.check.hold
def uses (v : View) := v.places.map access

-- spec: fn.accessor.one core.check.accessor-def core.check.hold
def comparisons (live : List Use) : List Use → List Pair
  | [] => []
  | u :: us => against u (us ++ live) ++ comparisons live us

-- spec: fn.accessor.one core.check.accessor-def core.check.hold
theorem complete (live us : List Use) :
    comparisons live us ++ pairs live = pairs (us ++ live) := by
  induction us with
  | nil => rfl
  | cons x xs ih =>
    rw [comparisons,List.append_assoc,ih,List.cons_append,pairs]

-- spec: fn.accessor.one core.check.accessor-def core.check.hold
theorem coverage (live us : List Use) (R : Use → Use → Prop) :
    (∀ p ∈ comparisons live us, R p.1 p.2) ↔
      us.Pairwise R ∧ (∀ x ∈ us, ∀ y ∈ live, R x y) := by
  induction us with
  | nil => simp [comparisons]
  | cons x xs ih =>
    rw [comparisons,List.forall_mem_append,holds,ih,List.forall_mem_append,
      List.pairwise_cons,List.forall_mem_cons]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩⟩

variable (s : SepHoles.Solver) (live : List Use)

-- spec: fn.accessor.one core.check.accessor-def core.check.hold
def Separate (v : View) :=
  ∃ gs ts, SepPlan.Demands (comparisons live (uses v)) gs ∧ Each s.valid gs ts

-- spec: fn.accessor.one core.check.accessor-def core.check.hold
def test (v : View) : Except Unit View :=
  match (SepHoles.stage s).check (comparisons live (uses v)) with
  | .ok _ => .ok v
  | .error _ => .error ()

-- spec: fn.accessor.one core.check.accessor-def core.check.hold
theorem tested (v w : View) : test s live v = .ok w ↔ Separate s live v ∧ v = w := by
  constructor
  · unfold test
    split
    · rename_i ts eq
      obtain ⟨_,a,b⟩ := (SepHoles.accepted ..).mp eq
      exact fun h => ⟨⟨_,ts,a,b⟩,Except.ok.inj h⟩
    · intro h; cases h
  · rintro ⟨⟨_,_,a,b⟩,rfl⟩
    rw [test,(SepHoles.accepted ..).mpr ⟨_,a,b⟩]

-- spec: fn.accessor.one core.check.accessor-def core.check.hold
def stage := Stage.ofDecision (test s live) (fun v w => Separate s live v ∧ v = w) (tested s live)

-- spec: fn.accessor.one core.check.accessor-def core.check.apart core.check.hold values.alias.exclusive
theorem safe (k : SepProof.Kernel) (ok : SepHoles.Rechecks s k)
    (sound : SepProof.Correct k valuation) (h : Separate s live v) :
    (uses v).Pairwise (SepSafety.Compatible valuation) ∧
      (∀ u ∈ uses v, ∀ y ∈ live, SepSafety.Compatible valuation u y) := by
  obtain ⟨_,ts,a,b⟩ := h
  have out := (SepHoles.accepted ..).mpr ⟨_,a,b⟩
  exact (coverage ..).mp (fun _ mem => SepHoles.safe s k ok sound out mem)

-- spec: fn.accessor.one core.check.accessor-def core.check.apart core.check.hold values.alias.exclusive
theorem joined (k : SepProof.Kernel) (ok : SepHoles.Rechecks s k)
    (sound : SepProof.Correct k valuation) (old : live.Pairwise (SepSafety.Compatible valuation))
    (h : Separate s live v) : (uses v ++ live).Pairwise (SepSafety.Compatible valuation) :=
  let p := safe s live k ok sound h
  List.pairwise_append.mpr ⟨p.1,old,p.2⟩

end Reference.Validity.YieldApart
