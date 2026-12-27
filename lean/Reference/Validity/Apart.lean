import Reference.Validity.Access
import Reference.Validity.Stage
import Proverb.CoreSpec.Kernel

/-! Explicit Core separation evidence, including the sequence and
multiplicity of the proof arguments. The context is that of the actual
kernel adapter. Its underlying type judgment is a parameter of the rule. -/
namespace Reference.Validity.Apart
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

-- spec: core.syntax.terms elab.hole
theorem unchanged (t : KTm) : t.fill [] = t := by
  revert t
  apply KTm.rec (motive_1 := fun t => t.fill [] = t)
    (motive_2 := fun ts => ts.fill [] = ts)
    (motive_3 := fun s => s.fill [] = s)
    (motive_4 := fun fs => fs.fill [] = fs) <;>
    intros <;> simp_all [KTm.fill, KTms.fill, Shape.fill, Fields.fill]

variable (P : Program) (S : State KTm KTy) (g : Gen KTm KTy)

-- spec: core.syntax.terms elab.hole
private theorem no_values : (nowsHere (logic P) S []).run g = .ok ([], g) := by
  change Except.ok ([], {g with fills := g.fills ++ []}) = _
  simp

-- spec: core.syntax.terms elab.hole core.check.apart
theorem explicit {t : KTm} (h : t.holes = []) (A : KTy) :
    (termHere (logic P) (oracle P) S t A).run g = .ok (t, g) := by
  have holes : (oracle P).holes t = [] := h
  have filled : (oracle P).fill [] t = t := unchanged t
  have plain : (oracle P).hole? t = none := by
    cases t <;> first | rfl | contradiction
  rw [termHere, StateT.run_bind, holes, no_values]
  simp only [Bind.bind, Except.bind, filled, plain]
  rfl

abbrev Use := RPlace KTm × Mode

-- spec: core.check.apart
def Clean (us : List KTm) : Prop := ∀ u ∈ us, u.holes = []

variable {a b : Use} {bs : List Use} {us vs : List KTm}

-- spec: core.check.apart
private theorem proved_pair (different : ¬ (a.2 = .shr ∧ b.2 = .shr))
    {A : KTy} (sep : placeSep (logic P) a.1 b.1 = some (.given A))
    {u : KTm} (proof : u.holes = []) :
    (apartFrom (logic P) (oracle P) S a (b :: bs) (u :: us)).run g =
      if (oracle P).hasType S.logic u A then
        (apartFrom (logic P) (oracle P) S a bs us).run g
      else .error (err "core.check.apart" "the proof does not show the places apart") := by
  rw [apartFrom.eq_def]
  simp only [Bool.and_eq_true, beq_iff_eq, different, ↓reduceIte, sep]
  simp only [StateT.run_bind, explicit P S g proof]
  simp [need]
  cases ht : (oracle P).hasType S.logic u A <;> simp [Bind.bind, Except.bind, ht] <;> rfl

-- spec: core.check.apart
theorem from_complete (h : ApartFrom (logic P) S.logic a bs us vs) (clean : Clean us) :
    (apartFrom (logic P) (oracle P) S a bs us).run g = .ok (vs, g) ∧ Clean vs := by
  induction h with
  | nil => exact ⟨rfl, clean⟩
  | shared l r _ ih =>
    rw [apartFrom.eq_def]
    simp only [Bool.and_eq_true, beq_iff_eq, l, r, and_self, ↓reduceIte]
    exact ih clean
  | disjoint d _ ih =>
    rw [apartFrom.eq_def]
    simp only
    split
    · exact ih clean
    · rw [(Access.separation _).mpr d]
      exact ih clean
  | proved diff sep ht _ ih =>
    rw [proved_pair P S g diff ((Access.separation _).mpr sep) (clean _ List.mem_cons_self),
      ite_eq_left (show (oracle P).hasType _ _ _ = true from ht)]
    exact ih (fun t h => clean t (List.mem_cons_of_mem _ h))

-- spec: core.check.apart
def Report {α : Type} (g : Gen KTm KTy) (ok : α → Prop) : Chk (α × Gen KTm KTy) → Prop
  | .error e => e.rule = "core.check.apart"
  | .ok (x, g') => ok x ∧ g' = g

-- spec: core.check.apart
private theorem lift {α : Type} {q r : α → Prop} {res : Chk (α × Gen KTm KTy)}
    (step : ∀ x, q x → r x) (h : Report g q res) : Report g r res := by
  cases res with
  | error => exact h
  | ok pair =>
    cases pair
    exact ⟨step _ h.1, h.2⟩

-- spec: core.check.apart
theorem from_sound (clean : Clean us) :
    Report g (fun vs => ApartFrom (logic P) S.logic a bs us vs ∧ Clean vs)
      ((apartFrom (logic P) (oracle P) S a bs us).run g) := by
  induction bs generalizing us with
  | nil => exact ⟨⟨.nil, clean⟩, rfl⟩
  | cons b bs ih =>
    by_cases both : a.2 = .shr ∧ b.2 = .shr
    · rw [apartFrom.eq_def]
      simp only [Bool.and_eq_true, beq_iff_eq, both]
      exact lift g (fun _ v => ⟨.shared both.1 both.2 v.1, v.2⟩) (ih clean)
    cases sep : placeSep (logic P) a.1 b.1 with
    | none =>
      rw [apartFrom.eq_def]
      simp only [Bool.and_eq_true, beq_iff_eq, both, ↓reduceIte, sep]
      rfl
    | some z =>
      cases z with
      | overlap =>
        rw [apartFrom.eq_def]
        simp only [Bool.and_eq_true, beq_iff_eq, both, ↓reduceIte, sep]
        rfl
      | disjoint =>
        rw [apartFrom.eq_def]
        simp only [Bool.and_eq_true, beq_iff_eq, both, ↓reduceIte, sep]
        have apart := (Access.separation _).mp sep
        exact lift g (fun _ v => ⟨.disjoint apart v.1, v.2⟩) (ih clean)
      | given A =>
        cases us with
        | nil =>
          rw [apartFrom.eq_def]
          simp only [Bool.and_eq_true, beq_iff_eq, both, ↓reduceIte, sep]
          rfl
        | cons u tail =>
          rw [proved_pair P S g both sep (clean u List.mem_cons_self)]
          split
          · rename_i ht
            have apart := (Access.separation _).mp sep
            have rest : Clean tail := fun x h => clean x (List.mem_cons_of_mem u h)
            exact lift g (fun _ v => ⟨.proved both apart ht v.1, v.2⟩) (ih rest)
          · rfl

-- spec: core.check.apart
theorem complete (h : ApartAll (logic P) S.logic bs us) (clean : Clean us) :
    (apartAll (logic P) (oracle P) S bs us).run g = .ok ((), g) := by
  induction h with
  | nil => rfl
  | cons front _ ih =>
    obtain ⟨run, ok⟩ := from_complete P S g front clean
    rw [apartAll, StateT.run_bind, run]
    exact ih ok

-- spec: core.check.apart
theorem sound (clean : Clean us) :
    Report g (fun _ => ApartAll (logic P) S.logic bs us)
      ((apartAll (logic P) (oracle P) S bs us).run g) := by
  induction bs generalizing us with
  | nil =>
    cases us with
    | nil => exact ⟨.nil, rfl⟩
    | cons => rfl
  | cons a bs ih =>
    rw [apartAll, StateT.run_bind]
    have front := from_sound P S g (a := a) (bs := bs) clean
    cases h : (apartFrom (logic P) (oracle P) S a bs us).run g with
    | error e =>
      rw [h] at front
      exact front
    | ok pair =>
      rcases pair with ⟨vs, g'⟩
      rw [h] at front
      obtain ⟨⟨step, ok⟩, rfl⟩ := front
      exact lift _ (fun _ valid => .cons step valid) (ih ok)

structure Input where
  uses : List Use
  proofs : List KTm
  supplied : Clean proofs

-- spec: core.check.apart
def check (i : Input) :=
  ((apartAll (logic P) (oracle P) S i.uses i.proofs).run g).mapError (·.rule)

-- spec: core.check.apart
theorem accepts (i : Input) (out : Unit × Gen KTm KTy) :
    check P S g i = .ok out ↔
      ApartAll (logic P) S.logic i.uses i.proofs ∧ out = ((), g) := by
  unfold check
  constructor
  · have h := sound P S g (bs := i.uses) i.supplied
    cases r : (apartAll (logic P) (oracle P) S i.uses i.proofs).run g with
    | error => intro eq; contradiction
    | ok result =>
      rcases result with ⟨⟨⟩, g'⟩
      rw [r] at h
      intro eq
      cases Except.ok.inj eq
      exact ⟨h.1, by rw [h.2]⟩
  · rintro ⟨ok, rfl⟩
    rw [complete P S g ok i.supplied]
    rfl

-- spec: core.check.apart
theorem errors (i : Input) (code : String) :
    check P S g i = .error code ↔
      ¬ ApartAll (logic P) S.logic i.uses i.proofs ∧ code = "core.check.apart" := by
  have bad (r : String) (eq : check P S g i = .error r) : r = "core.check.apart" := by
    have h := sound P S g (bs := i.uses) i.supplied
    unfold check at eq
    cases e : (apartAll (logic P) (oracle P) S i.uses i.proofs).run g with
    | ok => rw [e] at eq; contradiction
    | error =>
      rw [e] at h eq
      exact (Except.error.inj eq).symm.trans h
  constructor
  · intro err
    refine ⟨fun valid => ?_, bad code err⟩
    rw [(accepts P S g i ((), g)).mpr ⟨valid, rfl⟩] at err
    contradiction
  · rintro ⟨denied, rfl⟩
    cases h : check P S g i with
    | ok out => exact False.elim (denied ((accepts P S g i out).mp h).1)
    | error e => rw [bad e h]

-- spec: core.check.apart
def stage : Stage Input (Unit × Gen KTm KTy) String where
  check := check P S g
  valid i out := ApartAll (logic P) S.logic i.uses i.proofs ∧ out = ((), g)
  rejects i code := ¬ ApartAll (logic P) S.logic i.uses i.proofs ∧ code = "core.check.apart"
  accepts := accepts P S g
  errors := errors P S g

end Reference.Validity.Apart
