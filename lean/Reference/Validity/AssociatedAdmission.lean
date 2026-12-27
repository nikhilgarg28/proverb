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
theorem checked_impls (P : Program) (ok : P.checkDefinitions = .ok ()) : P.implsOk = .ok () := by
  unfold Program.checkDefinitions at ok
  simp only [bind_ok] at ok
  obtain ⟨_, _intrinsics, _, _models, _, _tuples, _, _fns, _, _statics, rest⟩ := ok
  obtain ⟨_, _erased, _, _bodies, _, _acyclic, _, impls, _⟩ := rest
  exact impls

-- spec: gen.assoc.copy gen.assoc.discard
theorem definitions (P : Program) (ok : P.checkDefinitions = .ok ()) : Declared P :=
  declarations P (checked_impls P ok)

-- spec: gen.assoc.copy gen.assoc.discard
theorem prepared {P Q : Program} (ready : P.prepareTypes = .ok Q) :
    Q.traits = P.traits ∧ Q.impls = P.impls := by
  unfold Program.prepareTypes at ready
  cases ds : P.snapshotDefinitions with
  | error e => simp [ds, Bind.bind, Except.bind] at ready
  | ok defs =>
    have eq : ({P with definitions := defs} : Program).withSnapshots = Q := by
      simpa [ds, Bind.bind, Except.bind, Pure.pure, Except.pure] using ready
    rw [← eq]
    unfold Program.withSnapshots
    split <;> exact ⟨rfl, rfl⟩

-- spec: gen.assoc.copy gen.assoc.discard
theorem program (P : Program) (ok : P.check = .ok ()) : Declared P := by
  obtain ⟨Q, headers, defs, _⟩ := CopyParameters.checked_program P ok
  have clean := definitions Q defs
  unfold Program.checkHeaders at headers
  simp only [bind_ok] at headers
  obtain ⟨_, _, R, ready, _, _, out⟩ := headers
  have eq : R = Q := Except.ok.inj out
  simpa only [Declared, ← eq, (prepared ready).1] using clean

/-- Classes of implementation outputs are queried in the prepared
environment. Both the trait and the implementation are original headers. -/
-- spec: gen.assoc.copy gen.assoc.discard
theorem environment (P : Program) (ok : P.check = .ok ()) :
    ∃ Q, P.prepareTypes = .ok Q ∧ Q.implsOk = .ok () ∧
      Q.traits = P.traits ∧ Q.impls = P.impls := by
  obtain ⟨Q, headers, defs, _⟩ := CopyParameters.checked_program P ok
  unfold Program.checkHeaders at headers
  simp only [bind_ok] at headers
  obtain ⟨_, _, R, ready, _, _, out⟩ := headers
  obtain rfl : R = Q := Except.ok.inj out
  exact ⟨R, ready, checked_impls R defs, prepared ready⟩

/-- Every required output is present. Its value passes the two actual
class queries in the implementation's parameter scope. -/
-- spec: gen.assoc.copy gen.assoc.discard
theorem outputs (P : Program) (ok : P.implsOk = .ok ()) (i : Impl) (registered : i ∈ P.impls) :
    ∃ tr, P.traits.find? (·.name == i.trait) = some tr ∧
      ∀ n ∈ tr.assocs, ∃ t, i.assocTys.lookup n = some t ∧
        (n ∈ tr.copyAssocs → isCopy {P with scope := i.typeParams} t = true) ∧
        (n ∉ tr.maybeLinearAssocs → isDiscardF {P with scope := i.typeParams} 64 t = true) := by
  unfold Program.implsOk at ok
  simp only [bind_ok] at ok
  obtain ⟨_, _defaults, _, _supers, _, checked, _⟩ := ok
  have step := visits P.impls _ (fun x _ h => by
    obtain ⟨_, _, fail⟩ := (bind_ok _ _ _).mp h
    cases fail) checked i registered
  obtain ⟨_, body, _⟩ := (bind_ok _ _ _).mp step
  rw [observed_ok] at body
  cases found : P.traits.find? (·.name == i.trait) with
  | none =>
    simp only [found] at body
    cases body
  | some tr =>
    refine ⟨tr, rfl, ?_⟩
    simp only [found] at body
    have body := (guard_success.mp body).2
    have body := (exclude_success.mp body).2
    have body := (guard_success.mp body).2
    have body := (exclude_success.mp body).2
    have body := (exclude_success.mp body).2
    have body := (exclude_success.mp body).2
    obtain ⟨_, _superEvidence, rest⟩ := (bind_ok _ _ _).mp body
    have rest := (exclude_success.mp rest).2
    obtain ⟨_, assoc, _⟩ := (bind_ok _ _ _).mp rest
    intro n m
    have single := visits tr.assocs _ (fun a _ no => by
      cases f : i.assocTys.lookup a with
      | none => simp only [f] at no; cases no
      | some v =>
        simp only [f] at no
        iterate 3 (split at no <;> try solve | cases no)
        obtain ⟨_, _, fail⟩ := (bind_ok _ _ _).mp no
        cases fail) assoc n m
    cases f : i.assocTys.lookup n with
    | none => simp only [f] at single; cases single
    | some v =>
      simp only [f] at single
      obtain ⟨discardGuard, rest⟩ := guard_success.mp single
      have copyGuard := (guard_success.mp rest).1
      refine ⟨v, rfl, ?_, ?_⟩
      · intro mCopy
        simpa [mCopy, isCopy] using copyGuard
      · intro notRelaxed
        simpa [notRelaxed] using discardGuard


-- spec: gen.assoc.copy gen.assoc.discard
theorem program_outputs (P : Program) (ok : P.check = .ok ()) :
    ∃ Q, P.prepareTypes = .ok Q ∧ ∀ i ∈ P.impls,
      ∃ tr, P.traits.find? (·.name == i.trait) = some tr ∧
        ∀ n ∈ tr.assocs, ∃ t, i.assocTys.lookup n = some t ∧
          (n ∈ tr.copyAssocs → isCopy {Q with scope := i.typeParams} t = true) ∧
          (n ∉ tr.maybeLinearAssocs → isDiscardF {Q with scope := i.typeParams} 64 t = true) := by
  obtain ⟨Q, ready, checked, traits, impls⟩ := environment P ok
  refine ⟨Q, ready, ?_⟩
  intro i member
  rw [← impls] at member
  simpa only [← traits] using outputs Q checked i member

-- spec: types.class.copy core.ctx.own.cell gen.assoc.copy gen.assoc.discard
theorem compatible (P : Program) (ok : P.check = .ok ()) :
    CopyDiscard.Associated P ↔ ∀ tr ∈ P.traits, ∀ name ∈ tr.copyAssocs, name ∉ tr.maybeLinearAssocs := by
  have known := program P ok
  exact ⟨fun h tr m n copy => (h tr m n copy).2,
    fun no tr m n cp => ⟨(known tr m).1 n cp, no tr m n cp⟩⟩

end Reference.Validity.AssociatedAdmission
