import Reference.Validity.RangePlan

/-! An explicit visit list witnesses evaluation at every index. The
decision supplied for the residual proposition sees an in-range index.
The order of visits is a convention of this model. -/
namespace Reference.Validity.RangeRun
open DecisionFact RangeBound RangePlan

variable {n : Nat} {P : Nat → Prop}

-- spec: logic.decide.range
abbrev Body (n : Nat) (P : Nat → Prop) := (i : Fin n) → Decision (P i.val)

-- spec: logic.decide.range
structure Result where
  visits : List (Nat × Bool)
  answer : Bool

-- spec: logic.decide.range
def evaluate (body : Body n P) : Result :=
  let visits := (List.finRange n).map fun i => (i.val,(body i).result)
  ⟨visits,visits.all Prod.snd⟩

-- spec: logic.decide.range
theorem indices (body : Body n P) :
    (evaluate body).visits.map Prod.fst = List.range n := by
  apply List.ext_getElem <;> simp [evaluate]

-- spec: logic.decide.range
theorem reads (body : Body n P) (i : Nat) (b : Bool) :
    (i,b) ∈ (evaluate body).visits ↔ i < n ∧ (b = true ↔ P i) := by
  simp only [evaluate,List.mem_map,List.mem_finRange,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨j,rfl,rfl⟩
    exact ⟨j.isLt,(body j).correct⟩
  · rintro ⟨lt,ok⟩
    exact ⟨⟨i,lt⟩,rfl,Bool.eq_iff_iff.mpr ((body ⟨i,lt⟩).correct.trans ok.symm)⟩

-- spec: logic.decide.range
theorem computes (body : Body n P) :
    (evaluate body).answer = true ↔ ∀ i, i < n → P i := by
  simp only [evaluate,List.all_eq_true,List.forall_mem_map,List.mem_finRange,true_implies]
  constructor
  · exact fun yes i lt => (body ⟨i,lt⟩).correct.mp (yes ⟨i,lt⟩)
  · exact fun h i => (body i).correct.mpr (h i i.isLt)

-- spec: logic.decide.range
def decideAll (body : Body n P) : Decision (∀ i, i < n → P i) :=
  ⟨(evaluate body).answer,computes body⟩

-- spec: logic.decide.range logic.decide.decider
def decideRange (c : Conjunction) (q : Nat → Prop) (cut : Cut) (first : First (flatten c) cut)
    (body : Body cut.size (Residual cut q)) : Decision (Universal c q) :=
  ⟨(evaluate body).answer,(computes body).trans (equivalent c q cut first).symm⟩

-- spec: logic.decide.range logic.decide.decider
theorem correct (c : Conjunction) (q : Nat → Prop) (cut : Cut) (first : First (flatten c) cut)
    (body : Body cut.size (Residual cut q)) :
    (evaluate body).answer = true ↔ Universal c q :=
  (decideRange c q cut first body).correct

-- spec: logic.decide.range
abbrev Evidence (q : Nat → Prop) := (cut : Cut) → Option (Body cut.size (Residual cut q))

-- spec: logic.decide.range
inductive Fault where
  | noBound
  | noBody (cut : Cut)

-- spec: logic.decide.range
def run (c : Conjunction) (q : Nat → Prop) (e : Evidence q) : Except Fault Result :=
  match RangeBound.find (flatten c) with
  | none => .error .noBound
  | some cut =>
    match e cut with
    | none => .error (.noBody cut)
    | some body => .ok (evaluate body)

-- spec: logic.decide.range
def Valid (c : Conjunction) (q : Nat → Prop) (e : Evidence q) (r : Result) :=
  ∃ cut, First (flatten c) cut ∧ ∃ body, e cut = some body ∧
    r.visits = (List.finRange cut.size).map (fun i => (i.val,(body i).result)) ∧
    (r.answer = true ↔ Universal c q)

-- spec: logic.decide.range
theorem executed (c : Conjunction) (q : Nat → Prop) (e : Evidence q) (r : Result) :
    run c q e = .ok r ↔ Valid c q e r := by
  constructor
  · unfold run
    split
    · simp
    · rename_i cut h
      split
      · simp
      · rename_i body k
        rintro yes
        obtain rfl := Except.ok.inj yes
        have first := (selected ..).mp h
        exact ⟨cut,first,body,k,rfl,correct c q cut first body⟩
  · rintro ⟨cut,h,body,k,visits,answer⟩
    unfold run
    rw [(selected ..).mpr h]
    simp only [k,Except.ok.injEq]
    have eq := Bool.eq_iff_iff.mpr ((correct c q cut h body).trans answer.symm)
    cases r
    exact (congrArg (fun vs => Result.mk vs _) visits.symm).trans (congrArg (Result.mk _) eq)

-- spec: logic.decide.range
def Rejects (c : Conjunction) (q : Nat → Prop) (e : Evidence q) : Fault → Prop
  | .noBound => ∀ p ∈ flatten c, ∀ n, ¬ Bounds p n
  | .noBody cut => First (flatten c) cut ∧ e cut = none

-- spec: logic.decide.range
theorem errors (c : Conjunction) (q : Nat → Prop) (e : Evidence q) (f : Fault) :
    run c q e = .error f ↔ Rejects c q e f := by
  cases f <;> simp only [run,Rejects,← absent,← selected] <;>
    cases RangeBound.find (flatten c) with
    | none => simp
    | some k => cases h : e k <;> simp [h] <;> rintro rfl <;> simp [h]

-- spec: logic.decide.range
def stage (c : Conjunction) (q : Nat → Prop) : Stage (Evidence q) Result Fault :=
  ⟨Valid c q,Rejects c q,run c q,executed c q,errors c q⟩

end Reference.Validity.RangeRun
