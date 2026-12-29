import Reference.Validity.TailDisputes

/-! A merge candidate must have an in-scope type at every position.
If not, the spec needs a policy. This is an audit result, not a
language rejection or an instruction to silently drop a proof. -/
namespace Reference.Validity.TailGate
open TailEntry TailCompare TailJoin VersionRead

-- spec: fn.contract.tail.branches
def holds (before : List Key) : Ref → Bool
  | .earlier k => !absent k before
  | _ => true

-- spec: fn.contract.tail.branches
def inScope (before : List Key) : List Entry → Bool
  | [] => true
  | e::es => (refs e.form.ty).all (holds before) && inScope (e.key::before) es

-- spec: fn.contract.tail.branches
inductive Scoped : List Key → List Entry → Prop where
  | done : Scoped before []
  | next : (∀ k, Ref.earlier k ∈ refs e.form.ty → k ∈ before) →
      Scoped (e.key::before) es → Scoped before (e::es)

-- spec: fn.contract.tail.branches
theorem scoped_iff (before : List Key) (es : List Entry) :
    inScope before es = true ↔ Scoped before es := by
  induction es generalizing before with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons e es ih =>
    rw [inScope,Bool.and_eq_true,List.all_eq_true,ih]
    have member (k : Key) : holds before (.earlier k) = true ↔ k ∈ before := by
      simp only [holds,absent,Bool.not_not,List.any_eq_true,decide_eq_true_eq,exists_eq_right]
    constructor
    · exact fun ⟨m,rest⟩ => .next (fun k h => (member _).mp (m _ h)) rest
    · intro ok
      cases ok with
      | next h rest =>
        refine ⟨?_,rest⟩
        intro r m
        cases r with
        | earlier k => exact (member _).mpr (h k m)
        | _ => rfl

-- spec: fn.contract.tail.branches
inductive Review where
  | ready (out : Option Plan)
  | unresolved (candidate : Plan)

-- spec: fn.contract.tail.branches
def audit (outer : Nat) (xs : List Arm) : Review :=
  match merge outer xs with
  | none => .ready none
  | some p => if inScope [] p.output then .ready (some p) else .unresolved p

-- spec: fn.contract.tail.branches
def Reviewed (outer : Nat) (xs : List Arm) : Review → Prop
  | .ready none => Valid outer xs none
  | .ready (some p) => Valid outer xs (some p) ∧ Scoped [] p.output
  | .unresolved p => Valid outer xs (some p) ∧ ¬Scoped [] p.output

-- spec: fn.contract.tail.branches
theorem audited (outer : Nat) (xs : List Arm) (r : Review) :
    audit outer xs = r ↔ Reviewed outer xs r := by
  cases r with
  | ready p =>
    cases p <;> simp only [audit,Reviewed,← merged,← scoped_iff] <;>
      cases merge outer xs with
      | none => simp
      | some q => cases h : inScope [] q.output <;> simp [h] <;> (rintro rfl; exact h)
  | unresolved p =>
    simp only [audit,Reviewed,← merged,← scoped_iff]
    cases merge outer xs with
    | none => simp
    | some q => cases h : inScope [] q.output <;> simp [h] <;> (rintro rfl; exact h)

-- spec: fn.contract.tail.branches
def stage (outer : Nat) : Stage (List Arm) Review Unit :=
  Stage.ofDecision (fun xs => Except.ok (ε := Unit) (audit outer xs)) (Reviewed outer)
    (by intro xs r; rw [Except.ok.injEq,audited])

open TailDisputes

-- spec: fn.contract.tail.branches
theorem disputed : audit 9 [left,right] =
    .unresolved (build 9 left [right] (agree 9 left [right])) := rfl

-- spec: fn.contract.tail.branches
theorem available : audit 9 [left,left] =
    .ready (some (build 9 left [left] (agree 9 left [left]))) := rfl

end Reference.Validity.TailGate
