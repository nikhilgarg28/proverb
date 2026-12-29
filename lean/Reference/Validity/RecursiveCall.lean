import Reference.Validity.CallMeasure

/-! One resolved self-recursive function, at least one self call.
A declared measure has an obligation at every call, including calls
that could independently have been structural. Cycles of distinct
declarations are governed by the separate group rule. -/
namespace Reference.Validity.RecursiveCall
open Smaller StructuralCalls CallTree CallMeasure

variable {B X V : Type} {n : Nat}

-- spec: logic.fn.total.prop logic.fn.total.nested logic.fn.total
inductive Method (arg : X → Fin n → V) (run : Invokes X) where
  | inferred
  | declared (m : Measure n V) (ev : Evidence m arg run)

-- spec: logic.fn.total.prop logic.fn.total.nested logic.fn.total
inductive Basis (n : Nat) where
  | positions (indices : List (Fin n))
  | measure
  deriving DecidableEq

variable {arg : X → Fin n → V} {run : Invokes X}

-- spec: logic.fn.total.prop logic.fn.total.nested logic.fn.total
def decideCalls (h : Header n) (c : Call n) (cs : List (Call n)) :
    Method arg run → Except Error (Basis n)
  | .inferred => (structural h (c :: cs)).map Basis.positions
  | .declared m ev =>
    if m.reads.all (fun i => allowed (h.parameters i)) && check ev (c :: cs)
    then .ok .measure else .error .P0312

-- spec: logic.fn.total.prop logic.fn.total.nested logic.fn.total
def Permitted (h : Header n) (calls : List (Call n)) (method : Method arg run)
    (out : Basis n) : Prop :=
  match method with
  | .inferred => ∃ indices, Valid h calls indices ∧ out = .positions indices
  | .declared m ev => Independent h m ∧ Checked ev calls ∧ out = .measure

-- spec: logic.fn.total.prop logic.fn.total.nested logic.fn.total
def Refused (h : Header n) (calls : List (Call n)) (method : Method arg run) : Prop :=
  match method with
  | .inferred => ∀ i, ¬ Common h calls i
  | .declared m ev => ¬ (Independent h m ∧ Checked ev calls)

-- spec: logic.fn.total.prop logic.fn.total.nested logic.fn.total
theorem decided (h : Header n) (c : Call n) (cs : List (Call n))
    (method : Method arg run) (out : Basis n) :
    decideCalls h c cs method = .ok out ↔ Permitted h (c :: cs) method out := by
  cases method with
  | inferred =>
    simp only [decideCalls,Permitted,← accepted]
    cases structural h (c :: cs) <;> simp [Except.map,eq_comm]
  | declared m ev =>
    rw [decideCalls,Permitted]
    split <;> rename_i cond <;> simp only [Bool.and_eq_true,independent,checked] at cond
    · simp [cond.1,cond.2,eq_comm]
    · exact ⟨fun h => (nomatch h),fun ⟨a,b,_⟩ => (cond ⟨a,b⟩).elim⟩

-- spec: logic.fn.total.prop logic.fn.total.nested logic.fn.total
theorem refused (h : Header n) (c : Call n) (cs : List (Call n))
    (method : Method arg run) :
    decideCalls h c cs method = .error .P0312 ↔ Refused h (c :: cs) method := by
  cases method with
  | inferred =>
    have eq := (rejected h (c :: cs)).trans (and_iff_right (by simp))
    rw [decideCalls,Refused,← eq]
    cases structural h (c :: cs) <;> simp [Except.map]
  | declared =>
    rw [decideCalls,Refused]
    split <;> rename_i cond <;> simp only [Bool.and_eq_true,independent,checked] at cond
    · exact ⟨fun h => (nomatch h),fun no => (no cond).elim⟩
    · exact ⟨fun _ => cond,fun _ => rfl⟩

-- spec: logic.fn.total.prop logic.fn.total.nested logic.fn.total
def stage (arg : X → Fin n → V) (run : Invokes X)
    (h : Header n) (c : Call n) (cs : List (Call n)) :
    Stage (Method arg run) (Basis n) Error :=
  ⟨Permitted h (c :: cs),fun m _ => Refused h (c :: cs) m,decideCalls h c cs,
    decided h c cs,fun m e => by cases e; exact refused h c cs m⟩

-- spec: logic.fn.total.prop logic.fn.total.nested logic.fn.total
theorem founded (h : Header n) (c : Call n) (cs : List (Call n)) (method : Method arg run)
    (out : Basis n) (ok : decideCalls h c cs method = .ok out)
    (projection : method = .inferred →
      ∃ tree : X → Fin n → Tree B, Projects h (c :: cs) run tree) :
    WellFounded (Next (c :: cs) run) := by
  have valid := (decided ..).mp ok
  cases method with
  | inferred =>
    obtain ⟨tree,faithful⟩ := projection rfl
    obtain ⟨indices,good,_⟩ := valid
    exact terminating h _ run tree faithful indices ((accepted ..).mpr good)
  | declared m ev => exact CallMeasure.founded ev _ valid.2.1

-- spec: logic.fn.total.prop logic.fn.total.nested logic.fn.total
theorem order (h : Header n) (c d : Call n) (cs ds : List (Call n))
    (perm : (c :: cs).Perm (d :: ds)) (method : Method arg run) :
    decideCalls h c cs method = decideCalls h d ds method := by
  cases method with
  | inferred =>
    have eq : structural h (c :: cs) = structural h (d :: ds) := by
      simp only [structural,reorder h _ _ perm,List.isEmpty_cons]
    rw [decideCalls,decideCalls,eq]
  | declared m ev =>
    have eq : check ev (c :: cs) = check ev (d :: ds) := by
      apply Bool.eq_iff_iff.mpr
      simp only [checked,Checked,perm.mem_iff]
    rw [decideCalls,decideCalls,eq]

end Reference.Validity.RecursiveCall
