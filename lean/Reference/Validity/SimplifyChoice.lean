import Reference.Validity.StrategyDecided

/-! Outer position wins before resolving ties at that position.
RFC 0101 leaves tie breaking and reflexive equations open. Keep
those choices visible to clients of this contract. -/
namespace Reference.Validity.SimplifyChoice
open StrategyTerm StrategySwap StrategyOpen StrategyDecided StrategyFind

-- spec: logic.strategy.steps
structure Policy where
  branchFirst : Bool
  skipSame : Bool

-- spec: logic.strategy.steps
def offer (skip : Bool) (t : Source) (f : Lookup) : Option Equation :=
  (f t).bind fun e => if skip = true ∧ e.left = e.right then none else some e

-- spec: logic.strategy.steps
theorem eligible (skip : Bool) (t : Source) (f : Lookup) (e : Equation) :
    offer skip t f = some e ↔ f t = some e ∧ (skip = true → e.left ≠ e.right) := by
  cases h : f t <;> simp only [offer,h,Option.bind_none,Option.bind_some]
  · simp
  · split <;> simp_all <;> rintro rfl
    · exact ‹_ ∧ _›.2
    · assumption

-- spec: logic.strategy.steps
def select (skip : Bool) (fs : List Lookup) (t : Source) : Option Equation :=
  match fs with
  | [] => none
  | f :: rest => StrategyFind.next (offer skip t f) (fun _ => select skip rest t)

-- spec: logic.strategy.steps
theorem selected (skip : Bool) (fs : List Lookup) (t : Source) (out : Option Equation) :
    select skip fs t = out ↔ First (offer skip t) fs out := by
  have yes : First (offer skip t) fs (select skip fs t) := by
    induction fs with
    | nil => exact .empty
    | cons f fs ih => rw [select]; exact root _ _ _ _ ih
  exact ⟨fun h => h ▸ yes,unique _ _ _ _ yes⟩

-- spec: logic.strategy.steps
theorem source (skip : Bool) (fs : List Lookup) (t : Source) (e : Equation)
    (h : select skip fs t = some e) :
    ∃ f ∈ fs, f t = some e ∧ (skip = true → e.left ≠ e.right) := by
  rw [selected] at h
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    cases h with
    | found hit => exact ⟨f,.head _,(eligible ..).mp hit⟩
    | skip _ more =>
      obtain ⟨g,mem,ok⟩ := ih more
      exact ⟨g,.tail _ mem,ok⟩

-- spec: logic.strategy.steps
theorem missing (skip : Bool) (fs : List Lookup) (t : Source) :
    select skip fs t = none ↔ ∀ f ∈ fs, offer skip t f = none := by
  induction fs with
  | nil => simp [select]
  | cons f fs ih => cases h : offer skip t f <;> simp [select,h,StrategyFind.next,ih]

-- spec: logic.strategy.steps
theorem agrees (skip : Bool) (fs gs : List Lookup) (t : Source)
    (same : ∀ f, f ∈ fs ↔ f ∈ gs)
    (compatible : ∀ f ∈ fs, ∀ g ∈ fs, ∀ a b, offer skip t f = some a →
      offer skip t g = some b → a = b) :
    select skip fs t = select skip gs t := by
  have no : select skip fs t = none ↔ select skip gs t = none := by
    simp only [missing,same]
  cases l : select skip fs t with
  | none => exact (no.mp l).symm
  | some a =>
    cases r : select skip gs t with
    | none => exact l.symm.trans (no.mpr r)
    | some b =>
      obtain ⟨f,hf,ok⟩ := source _ _ _ _ l
      obtain ⟨g,hg,ok'⟩ := source _ _ _ _ r
      exact congrArg some (compatible f hf g ((same _).mpr hg) a b
        ((eligible ..).mpr ok) ((eligible ..).mpr ok'))

-- spec: logic.strategy.steps
def options (p : Policy) (s : BranchGoals.Site) (answers : Answers) (names : List Lookup) :=
  if p.branchFirst then conditional s answers :: names else names ++ [conditional s answers]

-- spec: logic.strategy.steps
def choose (p : Policy) (s : BranchGoals.Site) (answers : Answers) (names : List Lookup) :
    Lookup := select p.skipSame (options p s answers names)

-- spec: logic.strategy.steps logic.eq.replace logic.if
theorem lawful (p : Policy) {s : BranchGoals.Site} (m : BranchGoals.Model s)
    (answers : Answers) (ok : Correct m answers) (names : List Lookup)
    (valid : ∀ f ∈ names, Lawful m.toMeaning f) :
    Lawful m.toMeaning (choose p s answers names) := by
  intro t e h
  obtain ⟨f,hf,applies,_⟩ := source p.skipSame (options p s answers names) t e h
  have mem : f = conditional s answers ∨ f ∈ names := by
    cases hb : p.branchFirst <;> simpa [options,hb,or_comm] using hf
  rcases mem with rfl | hn
  · exact reduction m answers ok t e applies
  · exact valid f hn t e applies

end Reference.Validity.SimplifyChoice
