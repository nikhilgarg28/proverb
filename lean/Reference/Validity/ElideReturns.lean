import Reference.Validity.ElideGraph

/-! Finite derivations of silence for a loop-free body. A trusted leaf needs a grant. A user body must justify every action and every nested call. The premise ranges over all alternatives. Pure steps have already passed ordinary ownership and total logical evaluation. -/
namespace Reference.Validity.ElideReturns
open ElideBody ElideGraph ElideSlots

-- spec: fn.erase
inductive Returns (p : Policy) (ds : Program) : Nat → Prop where
  | trusted : d ∈ ds → d.marked = true → Invisible d.signature → d.body = .trusted →
      p.listed d.name = true → Returns p ds d.name
  | code : d ∈ ds → d.marked = true → Invisible d.signature → d.body = .code xs →
      (∀ a ∈ xs, Quiet ds a) →
      (∀ v n, Action.call v n ∈ xs → Returns p ds n) → Returns p ds d.name

variable (p : Policy) (ds : Program)

-- spec: fn.erase
theorem silent (good : Local p ds) (dec : Decreases ds r) (name : Nat)
    (m : Marked ds name) : Returns p ds name := by
  suffices ∀ k n, r n = k → Marked ds n → Returns p ds n from this _ _ rfl m
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro _ eq ⟨d,mem,rfl,mark⟩
    obtain ⟨sig,body⟩ := (good d mem).2 mark
    cases b : d.body with
    | trusted =>
      rw [b] at body
      exact .trusted mem mark sig b body
    | code xs =>
      rw [b] at body
      refine .code mem mark sig b body ?_
      intro via n call
      have edge : Calls d n := ⟨mark,xs,via,b,call⟩
      apply ih (r n) (eq ▸ dec d mem n edge) n rfl
      exact closed p.listed ds d n (good d mem).2 edge

-- spec: fn.erase
theorem justified (h : (ElideGraph.stage p).check ds = .ok out) (n : Nat) :
    marked ds n = true ↔ Returns p ds n := by
  rw [found]
  obtain ⟨_,good,r,dec⟩ := (accepts ..).mp h
  refine ⟨silent p ds good dec n,?_⟩
  intro ret
  cases ret with
  | trusted mem mark | code mem mark => exact ⟨_,mem,rfl,mark⟩

-- spec: fn.erase
theorem pure_call (ok : Valid p ds out) (mem : d ∈ ds) (mark : d.marked = true)
    (b : d.body = .code xs) (a : Action) (h : a ∈ xs) :
    a = .pureOp ∨ (∃ c, a = .drop (.supplied c)) ∨
      ∃ v n, a = .call v n ∧ permits v = true ∧ Returns p ds n := by
  obtain ⟨_,good,r,dec⟩ := ok
  have bound := ((good d mem).2 mark).2
  rw [b] at bound
  cases bound _ h with
  | pureOp => exact .inl rfl
  | fields => exact .inr (.inl ⟨_,rfl⟩)
  | member m | direct m =>
    exact .inr (.inr ⟨_,_,rfl,rfl,silent p ds good dec _ m⟩)

-- spec: fn.erase
theorem trusted_only (ok : Valid p ds out) (m : d ∈ ds) (mark : d.marked = true)
    (b : d.body = .trusted) : p.listed d.name = true := by
  have h := ((ok.2.1 d m).2 mark).2
  rw [b] at h
  exact h

-- spec: fn.erase
theorem assembly (m : d ∈ ds) (mark : d.marked = true) (b : d.body = .code xs)
    (mem : Action.assembly i ∈ xs) :
    (ElideGraph.stage p).check ds = .error () :=
  forbidden p m mark b mem (by intro h; cases h)

end Reference.Validity.ElideReturns
