import Reference.Validity.RangeBound

/-! First select the bound. Only then ask for a decider of the rest
under that bound. A failure of this second check cannot cause the
first step to move on to a different candidate. -/
namespace Reference.Validity.RangePlan
open RangeBound

-- spec: logic.decide.range logic.decide.forms
inductive Binder where
  | nat (premise : Conjunction)
  | noImplication
  | otherType

-- spec: logic.decide.range logic.decide.forms
inductive Failure where
  | wrongType
  | noUpper

-- spec: logic.decide.range logic.decide.forms
def select : Binder → Except Failure Cut
  | .otherType => .error .wrongType
  | .noImplication => .error .noUpper
  | .nat c =>
    match RangeBound.find (flatten c) with
    | none => .error .noUpper
    | some cut => .ok cut

-- spec: logic.decide.range logic.decide.forms
theorem chosen (input : Binder) (cut : Cut) :
    select input = .ok cut ↔ ∃ c, input = .nat c ∧ First (flatten c) cut := by
  cases input with
  | nat c =>
    simp only [select,← selected]
    cases h : RangeBound.find (flatten c) <;> simp [h]
  | _ => simp [select]

-- spec: logic.decide.range logic.decide.forms
def Failed : Binder → Failure → Prop
  | .otherType,.wrongType | .noImplication,.noUpper => True
  | .nat c,.noUpper => ∀ p ∈ flatten c, ∀ n, ¬ Bounds p n
  | _,_ => False

-- spec: logic.decide.range logic.decide.forms
theorem failure (input : Binder) (f : Failure) : select input = .error f ↔ Failed input f := by
  cases input with
  | nat c =>
    cases f <;> simp only [select,Failed,← absent] <;> cases RangeBound.find (flatten c) <;> simp
  | _ => cases f <;> simp [select,Failed]

-- spec: logic.decide.range logic.decide.forms
def stage : Stage Binder Cut Failure :=
  ⟨fun input cut => ∃ c, input = .nat c ∧ First (flatten c) cut,Failed,select,chosen,failure⟩

-- spec: logic.decide.range
def rest (cut : Cut) (i : Nat) := Premise (cut.before ++ cut.after) i

-- spec: logic.decide.range
theorem remove (c : Conjunction) (cut : Cut) (h : First (flatten c) cut) (i : Nat) :
    c.holds i ↔ i < cut.size ∧ rest cut i := by
  rw [← flattened,h.1,split_at,rest,split_at,← interval _ _ h.2.1]
  have head : Premise (cut.chosen :: cut.after) i ↔
      cut.chosen.holds i ∧ Premise cut.after i := by simp [Premise]
  rw [head]
  exact ⟨fun ⟨l,b,r⟩ => ⟨b,l,r⟩, fun ⟨b,l,r⟩ => ⟨l,b,r⟩⟩

-- spec: logic.decide.range
def Universal (c : Conjunction) (q : Nat → Prop) := ∀ i, c.holds i → q i

-- spec: logic.decide.range
def Residual (cut : Cut) (q : Nat → Prop) (i : Nat) := rest cut i → q i

-- spec: logic.decide.range
theorem equivalent (c : Conjunction) (q : Nat → Prop) (cut : Cut) (h : First (flatten c) cut) :
    Universal c q ↔ ∀ i, i < cut.size → Residual cut q i :=
  ⟨fun yes i lt rem => yes i ((remove c cut h i).mpr ⟨lt,rem⟩),
   fun all i has =>
     let inside := (remove c cut h i).mp has
     all i inside.1 inside.2⟩

-- spec: logic.decide.range
theorem chain (a e : Nat) (q : Nat → Prop) :
    let c := Conjunction.chain (fun i => a ≤ i) (.upper .lt (.outer e))
    let cut := Cut.mk [.other (fun i => a ≤ i)] (.upper .lt (.outer e)) [] e
    select (.nat c) = .ok cut ∧
    (Universal c q ↔ ∀ i, i < e → a ≤ i → q i) := by
  refine ⟨rfl,?_⟩
  exact ⟨fun h i lt lo => h i ⟨lo,lt⟩,fun h i pair => h i pair.2 pair.1⟩

end Reference.Validity.RangePlan
