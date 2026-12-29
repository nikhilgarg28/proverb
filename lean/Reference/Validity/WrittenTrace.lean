import Reference.Validity.WrittenStatus

/-! Whole path histories are independent of the proposition being
queried. This relation records actual effects in execution order, with
separate rules for a local break and a transfer leaving the loop. -/
namespace Reference.Validity.WrittenTrace
open WrittenRoute WrittenEffect WrittenRepeat WrittenBlock JoinFactFresh

-- spec: elab.loop.writes
inductive Trace : Block → Exit → List Effect → Prop where
  | action : Trace (.action es) .next es
  | jump : Trace (.jump e) e []
  | away : Trace x e es → e ≠ .next → Trace (.followed x y) e es
  | next : Trace x .next es → Trace y e fs → Trace (.followed x y) e (es ++ fs)
  | left : Trace x e es → Trace (.branch x y) e es
  | right : Trace y e es → Trace (.branch x y) e es
  | close : Trace x e es → Trace (.scope x fs) e (es ++ fs)
  | escape : Trace x e es → e ≠ .again l → e ≠ .leave l → Trace (.cycle l x) e es
  | stop : Trace x (.leave l) es → Trace (.cycle l x) .next es
  | lap : Trace x (.again l) es → Trace (.cycle l x) e fs → Trace (.cycle l x) e (es ++ fs)

variable (p : Fact)

-- spec: elab.loop.writes
theorem on_path (h : Trace x e es) : Runs p x ⟨e,safe p es⟩ := by
  induction h with
  | action => exact ⟨rfl,safe_iff ..⟩
  | jump => simp [Runs, show safe p [] = true from (safe_iff ..).mpr (by simp [Unchanged])]
  | away _ away ih => rw [Runs]; exact .away ih away
  | next _ _ ih jh => rw [Runs,WrittenEffect.append]; exact .next ih jh
  | left _ ih => rw [Runs]; exact .inl ih
  | right _ ih => rw [Runs]; exact .inr ih
  | close _ ih =>
    rw [Runs,WrittenEffect.append]
    exact ⟨_,ih,rfl,by simp [safe_iff]⟩
  | @escape _ e _ l _ a b ih =>
    rw [Runs]
    simpa [finish,b] using (ThroughLoop.last (l := l) ih a)
  | @stop _ l _ _ ih =>
    rw [Runs]
    simpa [finish] using (ThroughLoop.last (l := l) ih (by simp))
  | lap _ _ ih jh =>
    rw [Runs,WrittenEffect.append]
    rw [Runs] at jh
    exact .more ih jh

-- spec: elab.loop.writes
def Witness (x : Block) (r : Route) := ∃ es, Trace x r.exit es ∧ r.clean = safe p es

-- spec: elab.loop.writes
theorem laps (ih : ∀ r, Runs p x r → Witness p x r) (l : Nat)
    (h : ThroughLoop l (Runs p x) r) : Witness p (.cycle l x) r := by
  induction h with
  | @last u path a =>
    obtain ⟨es,t,eq⟩ := ih u path
    refine ⟨es,?_,(WrittenExit.unchanged ..).trans eq⟩
    rw [finish]
    split
    · next e => rw [e] at t; exact .stop t
    · next e => exact .escape t a e
  | more path _ prev =>
    obtain ⟨es,t,eq⟩ := ih _ path
    obtain ⟨fs,f,k⟩ := prev
    exact ⟨_,.lap t f,by rw [WrittenEffect.append,← eq,← k]; rfl⟩

-- spec: elab.loop.writes
theorem witness (x : Block) : ∀ r, Runs p x r → Witness p x r := by
  induction x with
  | action es =>
    intro r h
    rw [Runs] at h
    exact ⟨es,by rw [h.1]; exact .action,Bool.eq_iff_iff.mpr (h.2.trans (safe_iff ..).symm)⟩
  | jump =>
    intro r h
    rw [Runs] at h
    subst r
    exact ⟨[],.jump,((safe_iff ..).mpr (by simp [Unchanged])).symm⟩
  | dead => intro r h; rw [Runs] at h; contradiction
  | followed x y ih jh =>
    intro r h
    rw [Runs] at h
    cases h with
    | away path e =>
      obtain ⟨_,t,k⟩ := ih _ path
      exact ⟨_,.away t e,k⟩
    | next path rest =>
      obtain ⟨_,t,k⟩ := ih _ path
      obtain ⟨_,f,j⟩ := jh _ rest
      exact ⟨_,.next t f,by rw [WrittenEffect.append,← k,← j]; rfl⟩
  | branch x y ih jh =>
    intro r h
    rw [Runs] at h
    rcases h with h | h
    · obtain ⟨_,t,k⟩ := ih _ h; exact ⟨_,.left t,k⟩
    · obtain ⟨_,t,k⟩ := jh _ h; exact ⟨_,.right t,k⟩
  | scope x fs ih =>
    intro r h
    rw [Runs] at h
    obtain ⟨q,path,e,eq⟩ := h
    obtain ⟨es,t,k⟩ := ih q path
    refine ⟨es ++ fs,by rw [e]; exact .close t,?_⟩
    rw [WrittenEffect.append,← k,Bool.eq_iff_iff,Bool.and_eq_true,safe_iff]
    exact eq
  | cycle l x ih => intro r h; rw [Runs] at h; exact laps p ih l h

-- spec: elab.loop.writes
theorem recorded (x : Block) (e : Exit) (b : Bool) :
    ⟨e,b⟩ ∈ scan p x ↔ ∃ es, Trace x e es ∧ b = safe p es := by
  rw [paths p x _]
  exact ⟨witness p x _,fun ⟨_,h,eq⟩ => eq.symm ▸ on_path p h⟩

end Reference.Validity.WrittenTrace
