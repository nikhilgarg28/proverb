import Reference.Validity.EntryStep

/-! Exact paths in the projection that erases all actions on other holds. A fresh alias can be released without entry. For an entered alias the only complete trace is the unique paired call shape, even when arbitrary work intervenes. -/
namespace Reference.Validity.EntryTrace
open EntryMethod EntryStep

variable (e : Env) (r : Receiver)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
inductive Path : Phase → List Action → Phase → Prop where
  | nil : Path s [] s
  | cons : Step e r s a u → Path u as t → Path s (a :: as) t

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
def run (s : Phase) : List Action → Except Unit Phase
  | [] => .ok s
  | a :: as => do run (← EntryStep.run e r s a) as

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem checked (s : Phase) (xs : List Action) (t : Phase) :
    run e r s xs = .ok t ↔ Path e r s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons a as ih =>
    rw [run,bind_ok]
    constructor
    · rintro ⟨_,h,g⟩; exact .cons ((EntryStep.checked ..).mp h) ((ih _).mp g)
    · rintro h; cases h with
      | cons step tail => exact ⟨_,(EntryStep.checked ..).mpr step,(ih _).mpr tail⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
def stage (s : Phase) := Stage.ofDecision (run e r s) (Path e r s) (checked e r s)

variable {e r}

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem split (xs ys : List Action) :
    Path e r s (xs ++ ys) t ↔ ∃ u, Path e r s xs u ∧ Path e r u ys t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · exact fun h => ⟨_,.nil,h⟩
    · rintro ⟨_,h,g⟩; cases h; exact g
  | cons a as ih =>
    constructor
    · intro h; cases h with
      | cons step tail =>
        obtain ⟨_,h,g⟩ := ih.mp tail
        exact ⟨_,.cons step h,g⟩
    · rintro ⟨_,h,g⟩; cases h with
      | cons step tail => exact .cons step (ih.mpr ⟨_,tail,g⟩)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem nothing_after (h : Path e r .released xs t) : xs = [] ∧ t = .released := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | cons step _ => cases step

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem last (h : Path e r (.exited p) xs .released) : xs = [.release] := by
  cases h with
  | cons step tail =>
    cases step
    rw [(nothing_after tail).1]

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem paid (h : Path e r (.active p) xs .released) :
    ∃ a rem, xs = [.leave a,.release] ∧ EntryClose.Valid e p a rem := by
  cases h with
  | cons step tail =>
    cases step with
    | leave v => exact ⟨_,_,by rw [last tail],v⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem complete (xs : List Action) :
    Path e r .fresh xs .released ↔ xs = [.release] ∨
      ∃ c i a o rem, xs = [.enter c i,.leave a,.release] ∧
        EntryOpen.Valid e r c i o ∧ EntryClose.Valid e o.pin a rem := by
  constructor
  · intro h; cases h with
    | cons step tail =>
      cases step with
      | bare => exact .inl (by rw [(nothing_after tail).1])
      | enter v =>
        obtain ⟨_,_,eq,w⟩ := paid tail
        exact .inr ⟨_,_,_,_,_,by rw [eq],v,w⟩
  · rintro (rfl|⟨_,_,_,_,_,rfl,v,w⟩)
    · exact .cons .bare .nil
    · exact .cons (.enter v) (.cons (.leave w) (.cons .release .nil))

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem acyclic (h : Path e r s xs s) : xs = [] := by
  cases h with
  | nil => rfl
  | cons step tail =>
    cases step with
    | bare | release => cases (nothing_after tail).2
    | leave =>
      cases tail with
      | cons a rest => cases a; cases (nothing_after rest).2
    | enter =>
      cases tail with
      | cons a rest =>
        cases a; cases rest with
        | cons b more => cases b; cases (nothing_after more).2

end Reference.Validity.EntryTrace
