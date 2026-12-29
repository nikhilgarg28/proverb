import Reference.Validity.SepPlan

/-! Core checks each explicit term at the corresponding
proposition. The term checker is the ordinary kernel judgment at
the ambient context. Soundness means that this judgement preserves
truth in a model of that context. -/
namespace Reference.Validity.SepProof
open SepPath SepPair SepPlan SepFootprint

-- spec: core.check.apart
abbrev Kernel := Stage (Goal × Nat) Unit Unit

variable (k : Kernel)

-- spec: core.check.apart
def Proves (g : Goal) (t : Nat) := k.valid (g,t) ()

-- spec: core.check.apart
def Correct (v : Valuation) := ∀ g t, Proves k g t → Holds v g

-- spec: core.check.apart
def consume : List Goal → List Nat → Except Unit Unit
  | [],[] => .ok ()
  | g :: gs,t :: ts => do
    k.check (g,t)
    consume gs ts
  | _,_ => .error ()

-- spec: core.check.apart
theorem consumed (gs : List Goal) (ts : List Nat) :
    consume k gs ts = .ok () ↔ Each (Proves k) gs ts := by
  constructor
  · induction gs generalizing ts with
    | nil => cases ts <;> intro h <;> cases h; exact .nil
    | cons g gs ih =>
      cases ts with
      | nil => intro h; cases h
      | cons t ts =>
        rw [consume,bind_ok]
        rintro ⟨⟨⟩,a,b⟩; exact .cons ((Stage.accepts ..).mp a) (ih _ b)
  · intro h
    induction h with
    | nil => rfl
    | cons a _ ih => rw [consume,bind_ok]; exact ⟨(),(Stage.accepts ..).mpr a,ih⟩

-- spec: core.check.apart
def explicit (ts : List Nat) :=
  Stage.ofDecision (fun gs => consume k gs ts) (fun gs _ => Each (Proves k) gs ts)
    (by intro gs u; cases u; exact consumed ..)

-- spec: core.check.apart
def stage (ts : List Nat) := SepPlan.stage.thenDo (explicit k ts)

-- spec: core.check.apart
theorem accepted (ts : List Nat) (ps : List Pair) :
    (stage k ts).check ps = .ok () ↔ ∃ gs, Demands ps gs ∧ Each (Proves k) gs ts :=
  Stage.accepts ..

-- spec: core.check.apart
theorem missing (ts : List Nat) (ps : List Pair) :
    (stage k ts).check ps = .error (.inr ()) ↔
      ∃ gs, Demands ps gs ∧ ¬Each (Proves k) gs ts := by
  rw [Stage.errors]
  change (∃ gs, Demands ps gs ∧ ¬∃ _ : Unit, Each (Proves k) gs ts) ↔ _
  simp

-- spec: core.check.apart
theorem length (h : Each (Proves k) gs ts) : gs.length = ts.length := by
  induction h <;> simp_all

-- spec: core.check.apart
theorem position (h : Each (Proves k) gs ts) {i : Nat} (m : gs[i]? = some g) :
    ∃ t, ts[i]? = some t ∧ Proves k g t := by
  induction h generalizing i with
  | nil => cases m
  | cons a _ ih =>
    cases i with
    | zero => cases m; exact ⟨_,rfl,a⟩
    | succ i => exact ih (i := i) m

-- spec: core.check.apart
theorem true_goals (ok : Correct k v) (h : Each (Proves k) gs ts) :
    ∀ g ∈ gs, Holds v g := by
  induction h with
  | nil => simp
  | cons a _ ih => exact List.forall_mem_cons.mpr ⟨ok _ _ a,ih⟩

-- spec: core.check.apart values.exclusive.elements values.exclusive
theorem safe (ok : Correct k v) (h : (stage k ts).check ps = .ok ()) (m : p ∈ ps)
    (touch : Share v p.1.place p.2.place) : Shared p := by
  obtain ⟨_,a,b⟩ := (accepted ..).mp h
  exact SepPlan.safe v a (true_goals k ok b) m touch

-- spec: core.check.apart
theorem impossible (ok : Correct k v) (plan : Demands ps gs) (m : g ∈ gs)
    (bad : ¬Holds v g) (ts : List Nat) :
    (stage k ts).check ps = .error (.inr ()) :=
  (missing ..).mpr ⟨_,plan,fun h => bad (true_goals k ok h _ m)⟩

-- spec: core.check.apart
theorem mismatch (plan : Demands ps gs) (ne : gs.length ≠ ts.length) :
    (stage k ts).check ps = .error (.inr ()) :=
  (missing ..).mpr ⟨_,plan,fun h => ne (length k h)⟩

end Reference.Validity.SepProof
