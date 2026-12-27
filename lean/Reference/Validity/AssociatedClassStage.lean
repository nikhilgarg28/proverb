import Reference.Validity.Stage
import Proverb.CoreSpec.Kernel

namespace Reference.Validity.AssociatedClassStage
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

/-- Both guarantee lists refer to declared members. A member with a Copy
guarantee also has the default Discard guarantee. -/
-- spec: gen.assoc.copy gen.assoc.discard types.class.copy core.check.trait
def Valid (t : TraitDecl) : Prop :=
  (∀ n ∈ t.copyAssocs, n ∈ t.assocs) ∧
  (∀ n ∈ t.maybeLinearAssocs, n ∈ t.assocs) ∧
  ∀ n ∈ t.copyAssocs, n ∉ t.maybeLinearAssocs

open scoped Classical in
-- spec: gen.assoc.copy gen.assoc.discard types.class.copy core.check.trait
theorem verdict (t : TraitDecl) :
    t.checkAssociatedClasses.mapError (·.rule) =
      (if Valid t then .ok () else .error "core.check.trait") := by
  classical
  have clean : t.copyAssocs.find? t.maybeLinearAssocs.contains = none ↔
      ∀ n ∈ t.copyAssocs, n ∉ t.maybeLinearAssocs := by simp [List.find?_eq_none]
  have form : Valid t ↔
      t.copyAssocs.all t.assocs.contains = true ∧
      t.maybeLinearAssocs.all t.assocs.contains = true ∧
      t.copyAssocs.find? t.maybeLinearAssocs.contains = none := by
    simp [Valid, clean]
  rw [propext form]
  unfold TraitDecl.checkAssociatedClasses
  cases relaxed : t.maybeLinearAssocs.all t.assocs.contains <;>
    cases copied : t.copyAssocs.all t.assocs.contains <;>
    cases hit : t.copyAssocs.find? t.maybeLinearAssocs.contains <;>
    simp [Except.mapError, err] <;> rfl

-- spec: gen.assoc.copy gen.assoc.discard types.class.copy core.check.trait
def stage : Stage TraitDecl Unit String where
  valid t _ := Valid t
  rejects t code := ¬ Valid t ∧ code = "core.check.trait"
  check t := t.checkAssociatedClasses.mapError (·.rule)
  accepts t o := by cases o; rw [verdict]; split <;> simp_all
  errors t code := by rw [verdict]; split <;> simp_all [eq_comm]

-- spec: gen.assoc.copy gen.assoc.discard types.class.copy core.check.trait
theorem accepts (t : TraitDecl) : t.checkAssociatedClasses = .ok () ↔ Valid t := by
  have h := stage.accepts t ()
  change t.checkAssociatedClasses.mapError (·.rule) = .ok () ↔ Valid t at h
  cases hx : t.checkAssociatedClasses <;> simpa [hx, Except.mapError] using h

-- spec: gen.assoc.copy gen.assoc.discard types.class.copy core.check.trait
theorem errors (t : TraitDecl) (code : String) :
    t.checkAssociatedClasses.mapError (·.rule) = .error code ↔ ¬ Valid t ∧ code = "core.check.trait" :=
  stage.errors t code

/-- The guarantees available at an abstract member. A relaxed output may
still be instantiated with a discardable or copyable type. -/
-- spec: gen.assoc.copy gen.assoc.discard types.class.copy
inductive Guarantee where
  | relaxed | discardable | copyable
  deriving DecidableEq

/-- Every legal marking has one simultaneous interpretation for all members.
Conversely an interpretation rules out conflicting marks on a declared member. -/
-- spec: gen.assoc.copy gen.assoc.discard types.class.copy core.check.trait gen.assoc
theorem model (t : TraitDecl)
    (copyNames : ∀ n ∈ t.copyAssocs, n ∈ t.assocs)
    (relaxedNames : ∀ n ∈ t.maybeLinearAssocs, n ∈ t.assocs) :
    Valid t ↔ ∃ meaning : String → Guarantee, ∀ n ∈ t.assocs,
      (meaning n = .copyable ↔ n ∈ t.copyAssocs) ∧
      (meaning n = .relaxed ↔ n ∈ t.maybeLinearAssocs) := by
  constructor
  · intro legal
    refine ⟨fun n => if n ∈ t.copyAssocs then .copyable else
      if n ∈ t.maybeLinearAssocs then .relaxed else .discardable, ?_⟩
    intro n _
    by_cases c : n ∈ t.copyAssocs
    · simp [c, legal.2.2 n c]
    · by_cases r : n ∈ t.maybeLinearAssocs <;> simp [c, r]
  · rintro ⟨meaning, consistent⟩
    refine ⟨copyNames, relaxedNames, ?_⟩
    intro n c r
    obtain ⟨copy, relaxed⟩ := consistent n (copyNames n c)
    have impossible := (copy.mpr c).symm.trans (relaxed.mpr r)
    cases impossible

end Reference.Validity.AssociatedClassStage
