import Reference.Validity.CopyDiscard

/-! References to associated members in class lists must name a declaration.
This discharges the membership premise used by the generic class law. -/
namespace Reference.Validity.AssociatedAdmission
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- spec: gen.assoc.copy gen.assoc.discard
def Declared (P : Program) : Prop :=
  ∀ t ∈ P.traits, (∀ n ∈ t.copyAssocs, n ∈ t.assocs) ∧ (∀ n ∈ t.maybeLinearAssocs, n ∈ t.assocs)

-- spec: gen.assoc.copy gen.assoc.discard
theorem declarations (P : Program) (ok : P.implsOk = .ok ()) : Declared P := by
  unfold Program.implsOk at ok
  obtain ⟨_, traversed, _⟩ := (bind_ok _ _ _).mp ok
  intro t m
  have yes := visits P.traits _ (fun tr _ h => by
    cases relaxed : tr.maybeLinearAssocs.all (tr.assocs.contains ·) <;>
      cases copy : tr.copyAssocs.all (tr.assocs.contains ·)
    all_goals simp only [relaxed, copy, Bool.false_eq_true, ↓reduceIte] at h
    all_goals first
      | solve | cases h
      | obtain ⟨_, _, fail⟩ := (bind_ok _ _ _).mp h; cases fail) traversed t m
  cases relaxed : t.maybeLinearAssocs.all (t.assocs.contains ·) <;>
    cases copy : t.copyAssocs.all (t.assocs.contains ·)
  all_goals simp only [relaxed, copy, Bool.false_eq_true, ↓reduceIte] at yes
  all_goals first
    | solve | cases yes
    | exact ⟨by simpa using copy, by simpa using relaxed⟩

-- spec: gen.assoc.copy gen.assoc.discard
theorem definitions (P : Program) (ok : P.checkDefinitions = .ok ()) : Declared P := by
  unfold Program.checkDefinitions at ok
  simp only [bind_ok] at ok
  obtain ⟨_, _intrinsics, _, _models, _, _tuples, _, _fns, _, _statics, rest⟩ := ok
  obtain ⟨_, _erased, _, _bodies, _, _acyclic, _, impls, _⟩ := rest
  exact declarations P impls

-- spec: gen.assoc.copy gen.assoc.discard
theorem prepared {P Q : Program} (ready : P.prepareTypes = .ok Q) : Q.traits = P.traits := by
  unfold Program.prepareTypes at ready
  cases ds : P.snapshotDefinitions with
  | error e => simp [ds, Bind.bind, Except.bind] at ready
  | ok defs =>
    have eq : ({P with definitions := defs} : Program).withSnapshots = Q := by
      simpa [ds, Bind.bind, Except.bind, Pure.pure, Except.pure] using ready
    rw [← eq]
    unfold Program.withSnapshots
    split <;> rfl

-- spec: gen.assoc.copy gen.assoc.discard
theorem program (P : Program) (ok : P.check = .ok ()) : Declared P := by
  obtain ⟨Q, headers, defs, _⟩ := CopyParameters.checked_program P ok
  have clean := definitions Q defs
  unfold Program.checkHeaders at headers
  simp only [bind_ok] at headers
  obtain ⟨_, _, R, ready, _, _, out⟩ := headers
  have eq : R = Q := Except.ok.inj out
  simpa only [Declared, ← eq, prepared ready] using clean

-- spec: types.class.copy core.ctx.own.cell gen.assoc.copy gen.assoc.discard
theorem compatible (P : Program) (ok : P.check = .ok ()) :
    CopyDiscard.Associated P ↔ ∀ tr ∈ P.traits, ∀ name ∈ tr.copyAssocs, name ∉ tr.maybeLinearAssocs := by
  have known := program P ok
  exact ⟨fun h tr m n copy => (h tr m n copy).2,
    fun no tr m n cp => ⟨(known tr m).1 n cp, no tr m n cp⟩⟩

end Reference.Validity.AssociatedAdmission
