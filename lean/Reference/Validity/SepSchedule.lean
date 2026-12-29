import Reference.Validity.SepHoles

/-! Reordering obligations is safe if we move evidence with
its obligation. Existence of evidence and the kind of rejection
at source are independent of the order. -/
namespace Reference.Validity.SepSchedule
open SepPlan SepPair SepPath

-- spec: core.check.apart
theorem transport {R : Goal → Nat → Prop} (p : List.Perm gs hs) (h : Each R gs ts) :
    ∃ us, Each R hs us ∧ List.Perm ts us := by
  induction p generalizing ts with
  | nil => exact ⟨_,h,.refl _⟩
  | cons _ _ ih =>
    cases h with
    | cons a b =>
      obtain ⟨_,ok,q⟩ := ih b
      exact ⟨_,.cons a ok,.cons _ q⟩
  | swap =>
    cases h with
    | cons a b =>
      cases b with
      | cons c d => exact ⟨_,.cons c (.cons a d),.swap ..⟩
  | trans _ _ l r =>
    obtain ⟨_,a,b⟩ := l h
    obtain ⟨_,c,d⟩ := r a
    exact ⟨_,c,b.trans d⟩

-- spec: core.check.apart
theorem explicit (k : SepProof.Kernel) (p : List.Perm ps qs)
    (ok : (SepProof.stage k ts).check ps = .ok ()) :
    ∃ us, (SepProof.stage k us).check qs = .ok () ∧ List.Perm ts us := by
  obtain ⟨_,a,b⟩ := (SepProof.accepted ..).mp ok
  obtain ⟨_,c,d⟩ := reorder p a
  obtain ⟨_,e,f⟩ := transport d b
  exact ⟨_,(SepProof.accepted ..).mpr ⟨_,c,e⟩,f⟩

variable (s : SepHoles.Solver)

-- spec: core.check.apart elab.element
theorem inferred (p : List.Perm ps qs) (ok : (SepHoles.stage s).check ps = .ok ts) :
    ∃ us, (SepHoles.stage s).check qs = .ok us ∧ List.Perm ts us := by
  obtain ⟨_,a,b⟩ := (SepHoles.accepted ..).mp ok
  obtain ⟨_,c,d⟩ := reorder p a
  obtain ⟨_,e,f⟩ := transport d b
  exact ⟨_,(SepHoles.accepted ..).mpr ⟨_,c,e⟩,f⟩

-- spec: core.check.apart elab.element
theorem rejection (p : List.Perm ps qs) (bad : (SepHoles.stage s).check ps = .error e) :
    (SepHoles.stage s).check qs = .error e := by
  cases e with
  | inl u =>
    cases u
    rw [SepHoles.conflict] at *
    rintro ⟨_,a⟩
    obtain ⟨_,b,_⟩ := reorder p.symm a
    exact bad ⟨_,b⟩
  | inr u =>
    cases u
    obtain ⟨_,a,b⟩ := (SepHoles.unsolved ..).mp bad
    obtain ⟨_,c,d⟩ := reorder p a
    apply (SepHoles.unsolved ..).mpr
    refine ⟨_,c,?_⟩
    rintro ⟨_,ok⟩
    obtain ⟨_,q,_⟩ := transport d.symm ok
    exact b ⟨_,q⟩

end Reference.Validity.SepSchedule
