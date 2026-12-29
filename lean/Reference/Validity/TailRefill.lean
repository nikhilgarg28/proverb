import Reference.Validity.TailEntry

/-! Empty places arrive innermost head first and left to right within
a head. A tail call supplies unnamed entries to this operation before
any binding outside the block. -/
namespace Reference.Validity.TailRefill
open TailEntry

-- spec: fn.contract.tail
abbrev Hole := Nat × Ty

-- spec: fn.contract.tail
def Fits (e : Entry) (h : Hole) :=
  e.key.1 = .other ∧ e.form.mode = .owned ∧ e.form.ty = h.2

-- spec: fn.contract.tail
def fits (e : Entry) (h : Hole) :=
  decide (e.key.1 = .other) && decide (e.form.mode = .owned) && decide (e.form.ty = h.2)

-- spec: fn.contract.tail
theorem fitting (e : Entry) (h : Hole) : fits e h = true ↔ Fits e h := by
  simp only [fits,Fits,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

-- spec: fn.contract.tail
inductive First (e : Entry) : List Hole → Option Nat → List Hole → Prop where
  | empty : First e [] none []
  | take : Fits e h → First e (h::hs) (some h.1) hs
  | skip : ¬Fits e h → First e hs i rest → First e (h::hs) i (h::rest)

-- spec: fn.contract.tail
def claim (e : Entry) : List Hole → Option Nat × List Hole
  | [] => (none,[])
  | h::hs =>
    if fits e h then (some h.1,hs)
    else let r := claim e hs; (r.1,h::r.2)

-- spec: fn.contract.tail
theorem claimed (e : Entry) (hs : List Hole) (i : Option Nat) (rest : List Hole) :
    claim e hs = (i,rest) ↔ First e hs i rest := by
  constructor
  · induction hs generalizing i rest with
    | nil => intro eq; cases eq; exact .empty
    | cons h hs ih =>
      rw [claim]; split
      · intro eq; cases eq; exact .take ((fitting ..).mp ‹_›)
      · next miss =>
        intro eq; cases eq
        exact .skip (fun h => miss ((fitting ..).mpr h)) (ih _ _ rfl)
  · intro h; induction h with
    | empty => rfl
    | take hit => rw [claim,ite_eq_left ((fitting ..).mpr hit)]
    | skip miss _ ih => rw [claim,ite_eq_right (fun m => miss ((fitting ..).mp m)),ih]

-- spec: fn.contract.tail
theorem none_left (h : First e hs none rest) :
    rest = hs ∧ ∀ v ∈ hs, ¬Fits e v := by
  have aux : ∀ i, First e hs i rest → i = none → rest = hs ∧ ∀ v ∈ hs, ¬Fits e v := by
    clear h
    intro i hi
    induction hi with
    | empty => exact fun _ => ⟨rfl,by simp⟩
    | take => intro eq; cases eq
    | skip miss _ ih =>
      intro eq
      obtain ⟨rfl,g⟩ := ih eq
      exact ⟨rfl,List.forall_mem_cons.mpr ⟨miss,g⟩⟩
  exact aux _ h rfl

-- spec: fn.contract.tail
theorem one_taken (h : First e hs dest rest) :
    ∀ i, dest = some i →
      ∃ before hole after, hs = before ++ hole :: after ∧ Fits e hole ∧
        hole.1 = i ∧ (∀ v ∈ before, ¬Fits e v) ∧ rest = before ++ after := by
  induction h with
  | empty => intro i eq; cases eq
  | take h => rintro _ ⟨⟩; exact ⟨[],_,_,rfl,h,rfl,by simp,rfl⟩
  | @skip h hs j tail miss _ ih =>
    intro i eq
    obtain ⟨xs,hole,ys,rfl,ok,rfl,early,rfl⟩ := ih i eq
    exact ⟨h::xs,hole,ys,rfl,ok,rfl,List.forall_mem_cons.mpr ⟨miss,early⟩,rfl⟩

-- spec: fn.contract.tail
def stage (e : Entry) : Stage (List Hole) (Option Nat × List Hole) Unit :=
  Stage.ofDecision (fun holes => Except.ok (ε := Unit) (claim e holes))
    (fun holes r => First e holes r.1 r.2)
    (by rintro hs ⟨i,rest⟩; rw [Except.ok.injEq,claimed])

end Reference.Validity.TailRefill
