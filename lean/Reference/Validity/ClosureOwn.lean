import Reference.Validity.UnitOperand

/-! The method-supplied fragment of a closure body environment, at
resolved parameter and fact identities after substitution. It is added
to the body alongside captures. Caller assumptions outside the method
are absent from this fragment. Associated permission slots are processed
after identifying these concrete requirements. -/
namespace Reference.Validity.ClosureOwn
open UnitOperand (Need)

-- spec: fn.closure.needs.method
inductive Entry where
  | fact (id : Nat)
  | permission (need : Need)

-- spec: fn.closure.needs.method
structure Context where
  parameters : List Nat
  facts : List Nat
  permissions : List Need

-- spec: fn.closure.needs.method
inductive Inherits (ps : List Nat) : List Entry → Context → Prop where
  | nil : Inherits ps [] ⟨ps,[],[]⟩
  | fact : Inherits ps es ⟨ps,fs,qs⟩ → Inherits ps (.fact p :: es) ⟨ps,p::fs,qs⟩
  | permission : Inherits ps es ⟨ps,fs,qs⟩ →
      Inherits ps (.permission q :: es) ⟨ps,fs,q::qs⟩

-- spec: fn.closure.needs.method
def inheritAll (ps : List Nat) : List Entry → Context
  | [] => ⟨ps,[],[]⟩
  | .fact p :: es =>
    let c := inheritAll ps es
    ⟨ps,p::c.facts,c.permissions⟩
  | .permission q :: es =>
    let c := inheritAll ps es
    ⟨ps,c.facts,q::c.permissions⟩

-- spec: fn.closure.needs.method
theorem formed (ps : List Nat) (es : List Entry) :
    Inherits ps es (inheritAll ps es) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    generalize h : inheritAll ps es = prior at ih
    obtain ⟨params,fs,qs⟩ := prior
    have p : params = ps := by
      have first : (inheritAll ps es).parameters = ps := by
        cases es with
        | nil => rfl
        | cons n _ => cases n <;> rfl
      rw [h] at first; exact first
    subst params
    cases e <;> rw [inheritAll,h]
    · exact .fact ih
    · exact .permission ih

-- spec: fn.closure.needs.method
theorem inherited (ps : List Nat) (es : List Entry) (c : Context) :
    inheritAll ps es = c ↔ Inherits ps es c := by
  constructor
  · rintro rfl; exact formed ..
  · intro h; induction h with
    | nil => rfl
    | fact _ ih | permission _ ih => rw [inheritAll,ih]

-- spec: fn.closure.needs.method
def stage (ps : List Nat) : Stage (List Entry) Context Unit :=
  Stage.ofDecision (fun es => Except.ok (ε := Unit) (inheritAll ps es)) (Inherits ps)
    (fun es c => by rw [Except.ok.injEq,inherited])

-- spec: fn.closure.needs.method
theorem exact_members (ok : Inherits ps es c) :
    c.parameters = ps ∧
    (∀ p, p ∈ c.facts ↔ Entry.fact p ∈ es) ∧
    (∀ q, q ∈ c.permissions ↔ Entry.permission q ∈ es) := by
  induction ok with
  | nil => simp
  | fact _ ih | permission _ ih =>
    obtain ⟨_,a,b⟩ := ih
    simp only at a b
    simp [a,b]

-- spec: fn.closure.needs.method
def Entails {α : Type} (meaning : Nat → α → Prop) (facts : List Nat) (p : Nat) :=
  ∀ v, (∀ f ∈ facts, meaning f v) → meaning p v

-- spec: fn.closure.needs.method
theorem usable (ok : Inherits ps es c) (p : Nat) (m : Entry.fact p ∈ es)
    {α : Type} (meaning : Nat → α → Prop) (captured : List Nat) :
    Entails meaning (c.facts ++ captured) p :=
  fun _ h => h p (List.mem_append_left _ (((exact_members ok).2.1 p).mpr m))

end Reference.Validity.ClosureOwn
