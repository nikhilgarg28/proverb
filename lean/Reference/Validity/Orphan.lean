import Reference.Validity.Stage
import Reference.Organization.Modules

/-! The ordered orphan test over normalized ordinary heads. Establishing that
source resolution supplies those heads is a separate obligation. -/
namespace Reference.Validity
open Reference.Organization

/-- Stop at the first local nominal head. Crossing a bare parameter is forbidden. -/
-- spec: mod.coherence.orphan
inductive Anchored (home : String) : List OrdinaryHead → Prop where
  | localHead : Anchored home (.nominal home :: tail)
  | foreignHead : foreign ≠ home → Anchored home tail → Anchored home (.nominal foreign :: tail)
  | other : Anchored home tail → Anchored home (.other :: tail)

-- spec: mod.coherence.orphan
private def beforeLocal (home : String) (hs : List OrdinaryHead) :=
  hs.takeWhile (· != .nominal home)

-- spec: mod.coherence.orphan
private def parameter : OrdinaryHead → Option String
  | .parameter name => some name
  | _ => none

-- spec: mod.coherence.orphan
private theorem anchor (home : String) (hs : List OrdinaryHead) :
    (beforeLocal home hs).length ≠ hs.length ∧
    (beforeLocal home hs).findSome? parameter = none ↔ Anchored home hs := by
  induction hs with
  | nil => simp [beforeLocal]; intro h; cases h
  | cons a tail ih =>
    cases a with
    | parameter n =>
      have s : (OrdinaryHead.parameter n != .nominal home) = true := rfl
      simp [beforeLocal, s, List.findSome?_cons, parameter]
      intro h; cases h
    | other =>
      have s : (OrdinaryHead.other != .nominal home) = true := rfl
      simp only [beforeLocal, List.takeWhile_cons, s, ↓reduceIte, List.length_cons,
        ne_eq, Nat.add_right_cancel_iff, List.findSome?_cons, parameter] at *
      exact ⟨fun h => .other (ih.mp h), fun h => by cases h; apply ih.mpr; assumption⟩
    | nominal f =>
      have s : (OrdinaryHead.nominal f != .nominal home) = true ↔ f ≠ home := by
        change (f != home) = true ↔ _
        simp
      by_cases e : f = home
      · subst f
        simp [beforeLocal, s]
        exact .localHead
      · rw [show beforeLocal home (.nominal f :: tail) =
              .nominal f :: beforeLocal home tail by simp [beforeLocal, s, e]]
        simp only [List.length_cons, ne_eq, Nat.add_right_cancel_iff, List.findSome?_cons, parameter]
        exact ⟨fun h => .foreignHead e (ih.mp h), fun h => by
          cases h with
          | localHead => contradiction
          | foreignHead _ t => exact ih.mpr t⟩

-- All resolved ordinary heads, in order, including the receiver. No bound on arity.
-- spec: mod.coherence.orphan
theorem orphan (home owner : String) (self : OrdinaryHead) (args : List OrdinaryHead) :
    orphanCheck home owner self args = .ok () ↔
      home = owner ∨ Anchored home (self :: args) := by
  rw [← anchor]
  unfold orphanCheck beforeLocal parameter
  by_cases eq : home = owner
  · simp [eq]
  · simp only [beq_iff_eq, eq, ↓reduceIte, false_or, List.length_cons]
    split
    · simp_all
    · rename_i h
      generalize hx : List.findSome? _ _ = x
      cases x <;> simp [h, -List.findSome?_eq_none_iff]
      · exact hx
      · intro hn; cases hx.symm.trans hn

structure OrphanInput where
  home : String
  owner : String
  receiver : OrdinaryHead
  args : List OrdinaryHead

/-- The ordered head test in mod.coherence.orphan, after normalization.
    A diagnostic can describe the missing local head or the uncovered parameter. -/
-- spec: mod.coherence.orphan
def orphanStage : Stage OrphanInput Unit Unit :=
  Stage.ofDecision
    (fun q => orphanCheck q.home q.owner q.receiver q.args)
    (fun q _ => q.home = q.owner ∨ Anchored q.home (q.receiver :: q.args))
    (by intro q u; cases u; exact orphan ..)

#guard (orphanStage.check ⟨"app", "lib", .other, [.nominal "app", .parameter "T"]⟩).toOption.isSome
#guard (orphanStage.check ⟨"app", "lib", .other, [.parameter "T", .nominal "app"]⟩).toOption.isNone
#guard (orphanStage.check ⟨"app", "app", .parameter "T", []⟩).toOption.isSome
#guard (orphanStage.check ⟨"app", "lib", .nominal "lib", []⟩).toOption.isNone

end Reference.Validity
