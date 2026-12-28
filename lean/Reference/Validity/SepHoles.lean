import Reference.Validity.SepProof

/-! Each required source separation proof is a hole. Use the
ambient discharge judgment for that hole. Distinguish a conflict
before discharge from an unavailable proof. -/
namespace Reference.Validity.SepHoles
open SepPath SepPlan SepPair SepFootprint

-- spec: core.check.apart values.exclusive.elements elab.element
abbrev Solver := Stage Goal Nat Unit

variable (s : Solver)

-- spec: core.check.apart values.exclusive.elements elab.element
def fill (gs : List Goal) := gs.mapM s.check

-- spec: core.check.apart values.exclusive.elements elab.element
theorem filled (gs : List Goal) (ts : List Nat) :
    fill s gs = .ok ts ↔ Each s.valid gs ts :=
  traverse _ _ _ (fun g _ t => s.accepts g t) _

-- spec: core.check.apart values.exclusive.elements elab.element
def holes := Stage.ofDecision (fill s) (Each s.valid) (filled s)

-- spec: core.check.apart values.exclusive.elements elab.element
def stage := SepPlan.stage.thenDo (holes s)

-- spec: core.check.apart values.exclusive.elements elab.element
theorem accepted (ps : List Pair) (ts : List Nat) :
    (stage s).check ps = .ok ts ↔ ∃ gs, Demands ps gs ∧ Each s.valid gs ts :=
  Stage.accepts ..

-- spec: core.check.apart values.exclusive.elements elab.element
theorem conflict (ps : List Pair) :
    (stage s).check ps = .error (.inl ()) ↔ ¬∃ gs, Demands ps gs :=
  Stage.errors ..

-- spec: core.check.apart values.exclusive.elements elab.element
theorem unsolved (ps : List Pair) :
    (stage s).check ps = .error (.inr ()) ↔
      ∃ gs, Demands ps gs ∧ ¬∃ ts, Each s.valid gs ts :=
  Stage.errors ..

variable (k : SepProof.Kernel)

-- spec: core.check.apart values.exclusive.elements elab.element
def Rechecks := ∀ g t, s.valid g t → SepProof.Proves k g t

-- spec: core.check.apart values.exclusive.elements elab.element
theorem recheck (ok : Rechecks s k) (h : (stage s).check ps = .ok ts) :
    (SepProof.stage k ts).check ps = .ok () := by
  obtain ⟨gs,a,b⟩ := (accepted ..).mp h
  apply (SepProof.accepted ..).mpr
  refine ⟨_,a,?_⟩
  clear a h
  induction b with
  | nil => exact .nil
  | cons a _ ih => exact .cons (ok _ _ a) ih

-- spec: core.check.apart values.exclusive.elements values.exclusive elab.element
theorem safe (ok : Rechecks s k) (sound : SepProof.Correct k v)
    (h : (stage s).check ps = .ok ts) (m : p ∈ ps)
    (touch : Share v p.1.place p.2.place) : Shared p :=
  SepProof.safe k sound (recheck s k ok h) m touch

-- spec: core.check.apart values.exclusive.elements elab.element
theorem impossible (ok : Rechecks s k) (sound : SepProof.Correct k v)
    (plan : Demands ps gs) (m : g ∈ gs) (bad : ¬Holds v g) :
    (stage s).check ps = .error (.inr ()) := by
  apply (unsolved ..).mpr
  refine ⟨_,plan,?_⟩
  rintro ⟨ts,h⟩
  have yes := recheck s k ok ((accepted ..).mpr ⟨_,plan,h⟩)
  rw [SepProof.impossible k sound plan m bad ts] at yes
  cases yes

end Reference.Validity.SepHoles
