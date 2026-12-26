import AsmPlaces.Machine
/-!
# Registers as places

The ordinary borrow rule, used on the processor: a call that takes some places
by `&mut` may change those and nothing else. `call_rule` says the checker may
reason about one instruction this way. `inline_wp` and `inline_labels` say the
same for an `asm fn` that is expanded in place, whatever its body does.
-/
namespace Asm

/-- The places of a processor: registers, flags and bytes of memory. `writes`
lists what an instruction takes by `&mut`; `frame` is the promise that it
changes nothing else. -/
structure Places (A : Arch) where
  Place : Type
  Val : Place → Type
  get : A.S → (x : Place) → Val x
  writes : A.Op → Place → Prop
  frame : ∀ {o s s' x}, A.exec o s = some s' → ¬ writes o x → get s' x = get s x

variable {A : Arch} (L : Places A)

/-- Only places in `W` differ. -/
def Agree (W : L.Place → Prop) (s s' : A.S) : Prop := ∀ x, ¬ W x → L.get s' x = L.get s x

theorem Agree.refl {W} (s : A.S) : Agree L W s s := fun _ _ => rfl
theorem Agree.trans {W} {a b c : A.S} (h : Agree L W a b) (k : Agree L W b c) : Agree L W a c :=
  fun x hx => (k x hx).trans (h x hx)

def ops : Prog A → List A.Op
  | [] => []
  | .op o :: r => o :: ops r
  | _ :: r => ops r

/-- No calls or returns. A called function's effects come from its signature,
in `Calls.lean`. -/
def leaf : Prog A → Prop
  | [] => True
  | .call _ _ :: _ | .ret :: _ => False
  | _ :: r => leaf r

/-- Every instruction of the body writes only places the signature lends by `&mut`. -/
def Within (W : L.Place → Prop) (p : Prog A) : Prop :=
  leaf p ∧ ∀ o ∈ ops p, ∀ x, L.writes o x → W x

theorem leaf_tail {x : Line A} {p : Prog A} (h : leaf (x :: p)) : leaf p := by
  cases x <;> first | exact h | exact h.elim

theorem leaf_suffix {a b : Prog A} (h : leaf (a ++ b)) : leaf b := by
  induction a with
  | nil => exact h
  | cons x xs ih => exact ih (leaf_tail h)

theorem mem_ops {p : Prog A} {o : A.Op} (h : Line.op o ∈ p) : o ∈ ops p := by
  induction p with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.1 h with h | h
    · subst h; simp [ops]
    · have := ih h; cases x <;> simp [ops, this]

/-! ## A whole body leaves every other place alone -/

/-- So far only `W` has changed. -/
def Kept (W : L.Place → Prop) (s : A.S) : Cfg A → Prop
  | .run _ t => Agree L W s t
  | .done t => Agree L W s t
  | .fault => True

theorem frame_run {W} (p : Prog A) (hw : Within L W p) (s : A.S) :
    ∀ n c, Kept L W s c → Kept L W s (steps (link p) n c) := by
  have mem : ∀ {pc : Nat} {o : A.Op}, (link p)[pc]? = some (MI.op o) → o ∈ ops p := by
    intro pc o h
    obtain ⟨x, hx, he⟩ := List.mem_filterMap.1 (List.mem_of_getElem? h)
    cases x <;> simp [enc] at he
    subst he; exact mem_ops hx
  have nc : ∀ {pc : Nat} {m : MI A}, (link p)[pc]? = some m → (∀ t, m ≠ .call t) ∧ m ≠ .ret := by
    intro pc m h
    obtain ⟨x, hx, he⟩ := List.mem_filterMap.1 (List.mem_of_getElem? h)
    obtain ⟨a, b, e⟩ := List.append_of_mem hx
    have hl : leaf (x :: b) := leaf_suffix (a := a) (e ▸ hw.1)
    cases x <;> simp [enc] at he <;> first | exact hl.elim | (subst he; simp)
  intro n
  induction n with
  | zero => intro c h; exact h
  | succ n ih =>
    intro c h
    refine ih _ ?_
    cases c with
    | fault => trivial
    | done t => exact h
    | run pc t =>
      cases hc : (link p)[pc]? with
      | none => simp only [step, hc]; split <;> first | exact h | trivial
      | some m =>
        cases m with
        | op o =>
          simp only [step, hc]
          cases hx : A.exec o t with
          | none => trivial
          | some t' =>
            exact Agree.trans L h (fun x hx' => L.frame hx (fun hh => hx' (hw.2 o (mem hc) x hh)))
        | jcc c l => simp only [step, hc]; split <;> exact h
        | jmp l => simp only [step, hc]; exact h
        | jind e => simp only [step, hc]; exact h
        | call t => exact absurd rfl ((nc hc).1 t)
        | ret => exact absurd rfl (nc hc).2
        | exit => simp only [step, hc]; exact h

/-- Whatever the signature does not lend by `&mut` comes back unchanged. -/
theorem unchanged {W} {p : Prog A} (hw : Within L W p) {s s' : A.S} {n}
    (h : steps (link p) n (.run 0 s) = .done s') {x} (hx : ¬ W x) : L.get s' x = L.get s x := by
  have := frame_run L p hw s n (.run 0 s) (Agree.refl L s)
  rw [h] at this; exact this x hx

/-! ## Reasoning from signatures alone -/

/-- A signature: what it may change, what it needs, what it gives. -/
structure Sig where
  W : L.Place → Prop
  needs : A.S → Prop
  gives : A.S → A.S → Prop

variable {L}

/-- An instruction does what its signature says. -/
def Meets (o : A.Op) (c : Sig L) : Prop :=
  (∀ x, L.writes o x → c.W x) ∧ ∀ s, c.needs s → ∃ s', A.exec o s = some s' ∧ c.gives s s'

variable {f : Label → Nat} {dom : Label → Prop} {Γ : Label → A.S → Prop} {Q : A.S → Prop}

/-- The call rule: prove `needs`, forget the `&mut` places, assume `gives`. -/
theorem call_rule {o : A.Op} {c : Sig L} {r : Prog A} {s : A.S} (h : Meets o c) (hn : c.needs s)
    (hr : ∀ s', Agree L c.W s s' → c.gives s s' → wp f dom Γ Q r s') :
    wp f dom Γ Q (.op o :: r) s := by
  obtain ⟨s', hx, hg⟩ := h.2 s hn
  exact ⟨s', hx, hr s' (fun x hx' => L.frame hx (fun hh => hx' (h.1 x hh))) hg⟩

theorem wp_mono {Γ' : Label → A.S → Prop} {Q' : A.S → Prop} {p : Prog A} {s : A.S}
    (hΓ : ∀ l t, dom l → Γ l t → Γ' l t) (hΓ' : ∀ l t, defined p l → Γ l t → Γ' l t)
    (hQ : ∀ t, Q t → Q' t) (h : wp f dom Γ Q p s) : wp f dom Γ' Q' p s := by
  induction p generalizing s with
  | nil => exact hQ _ h
  | cons x xs ih =>
    have ih' := fun {s} => ih (s := s) (fun l t hd => hΓ' l t (by
      cases x <;> simp [defined, addr] at hd ⊢ <;> first | exact hd | (split <;> simp_all)))
    cases x with
    | op o => obtain ⟨s', hx, hw⟩ := h; exact ⟨s', hx, ih' hw⟩
    | label l => exact hΓ' l s (by simp [defined, addr]) h
    | jcc c l => exact ⟨fun hc => ⟨(h.1 hc).1, hΓ l s (h.1 hc).1 (h.1 hc).2⟩, fun hc => ih' (h.2 hc)⟩
    | jmp l => exact ⟨h.1, hΓ l s h.1 h.2⟩
    | jind e => obtain ⟨l, hd, ht, hg⟩ := h; exact ⟨l, hd, ht, hΓ l s hd hg⟩
    | call l k => obtain ⟨s', hx, hd, hg⟩ := h; exact ⟨s', hx, hd, hΓ l s' hd hg⟩
    | ret => obtain ⟨l, s', hx, hd, hg⟩ := h; exact ⟨l, s', hx, hd, hΓ l s' hd hg⟩
    | exit => exact hQ _ h

/-- The frame comes along for free. -/
theorem wp_frame {W : L.Place → Prop} {p : Prog A} (hw : Within L W p) {s0 s : A.S}
    (ha : Agree L W s0 s) (h : wp f dom Γ Q p s) :
    wp f dom (fun l t => Γ l t ∧ Agree L W s0 t) (fun t => Q t ∧ Agree L W s0 t) p s := by
  induction p generalizing s with
  | nil => exact ⟨h, ha⟩
  | cons x xs ih =>
    have hw' : Within L W xs := ⟨leaf_tail hw.1, fun o ho => hw.2 o (by cases x <;> simp [ops, ho])⟩
    cases x with
    | op o =>
      obtain ⟨s', hx, hr⟩ := h
      exact ⟨s', hx, ih hw' (ha.trans L (fun x hx' =>
        L.frame hx (fun hh => hx' (hw.2 o (by simp [ops]) x hh)))) hr⟩
    | label l => exact ⟨h, ha⟩
    | jcc c l => exact ⟨fun hc => ⟨(h.1 hc).1, (h.1 hc).2, ha⟩, fun hc => ih hw' ha (h.2 hc)⟩
    | jmp l => exact ⟨h.1, h.2, ha⟩
    | jind e => obtain ⟨l, hd, ht, hg⟩ := h; exact ⟨l, hd, ht, hg, ha⟩
    | call _ _ | ret => exact hw.1.elim
    | exit => exact ⟨h, ha⟩

def noExit : Prog A → Prop
  | [] => True
  | .exit :: _ => False
  | _ :: r => noExit r

theorem noExit_suffix {a b : Prog A} (h : noExit (a ++ b)) : noExit b := by
  induction a with
  | nil => exact h
  | cons y ys ih => cases y <;> simp [noExit] at h <;> exact ih h

theorem ops_append (a b : Prog A) : ops (a ++ b) = ops a ++ ops b := by
  induction a with
  | nil => rfl
  | cons y ys ih => cases y <;> simp [ops, ih]

theorem defined_mid (a b : Prog A) (l : Label) : defined (a ++ .label l :: b) l := by
  induction a with
  | nil => simp [defined, addr]
  | cons y ys ih =>
    cases y <;> simp [defined, addr] at ih ⊢ <;> first | exact ih | (split <;> simp_all)

theorem wp_append {a b : Prog A} {s : A.S} (hn : noExit a)
    (h : wp f dom Γ (wp f dom Γ Q b) a s) : wp f dom Γ Q (a ++ b) s := by
  induction a generalizing s with
  | nil => exact h
  | cons x xs ih =>
    cases x with
    | op o => obtain ⟨s', hx, hw⟩ := h; exact ⟨s', hx, ih hn hw⟩
    | label l => exact h
    | jcc c l => exact ⟨h.1, fun hc => ih hn (h.2 hc)⟩
    | jmp l => exact h
    | jind e | call _ _ | ret => exact h
    | exit => exact hn.elim

/-- An `asm fn` body meets its signature. Facts at its labels may mention the
state `s0` it was entered with. -/
structure FnOk (L : Places A) (b : Prog A) (c : Sig L) (Γb : A.S → Label → A.S → Prop) : Prop where
  ends : noExit b
  within : Within L c.W b
  entry : ∀ f dom, (∀ l, defined b l → dom l) → ∀ s0, c.needs s0 →
    wp f dom (fun l t => defined b l ∧ Γb s0 l t) (c.gives s0) b s0
  labels : ∀ f dom, (∀ l, defined b l → dom l) → ∀ s0, c.needs s0 →
    labelsOk f dom (fun l t => defined b l ∧ Γb s0 l t) (c.gives s0) b

/-- What a label inside an expanded body needs, seen from the caller: the body
was entered from some state in which the rest of the caller was ready for
whatever the signature allows. -/
def Inside (L : Places A) (b : Prog A) (c : Sig L) (Γb : A.S → Label → A.S → Prop)
    (K : A.S → Prop) (l : Label) (t : A.S) : Prop :=
  ∃ s0, c.needs s0 ∧ (∀ s', Agree L c.W s0 s' → c.gives s0 s' → K s') ∧
    (defined b l ∧ Γb s0 l t) ∧ Agree L c.W s0 t

/-- The same call rule for an expanded `asm fn`: the caller never looks at the body. -/
theorem inline_wp {b r : Prog A} {c : Sig L} {Γb} (h : FnOk L b c Γb)
    (hd : ∀ l, defined b l → dom l)
    (hΓ : ∀ l t, Inside L b c Γb (wp f dom Γ Q r) l t → Γ l t) {s : A.S} (hn : c.needs s)
    (hr : ∀ s', Agree L c.W s s' → c.gives s s' → wp f dom Γ Q r s') :
    wp f dom Γ Q (b ++ r) s := by
  refine wp_append h.ends (wp_mono ?_ ?_ ?_
    (wp_frame h.within (Agree.refl L s) (h.entry f dom hd s hn)))
  · exact fun l t _ hg => hΓ l t ⟨s, hn, hr, hg⟩
  · exact fun l t _ hg => hΓ l t ⟨s, hn, hr, hg⟩
  · exact fun t hq => hr t hq.2 hq.1

theorem inline_labels {b r : Prog A} {c : Sig L} {Γb} (h : FnOk L b c Γb)
    (hd : ∀ l, defined b l → dom l)
    (hΓ : ∀ l t, defined b l → (Inside L b c Γb (wp f dom Γ Q r) l t ↔ Γ l t))
    (hr : labelsOk f dom Γ Q r) : labelsOk f dom Γ Q (b ++ r) := by
  have key : ∀ a b' : Prog A, b = a ++ b' → labelsOk f dom Γ Q (b' ++ r) := by
    intro a b'
    induction b' generalizing a with
    | nil => intro _; exact hr
    | cons x xs ih =>
      intro e
      have ih' := ih (a ++ [x]) (by simp [e])
      cases x with
      | label l =>
        refine ⟨?_, ih'⟩
        intro t ht
        have dl : defined b l := e ▸ defined_mid a xs l
        obtain ⟨s0, hn, hk, hg, ha⟩ := (hΓ l t dl).2 ht
        have h1 := h.labels f dom hd s0 hn
        rw [e] at h1
        have h2 := (labelsOk_suffix (a := a) h1).1 t (e ▸ hg)
        have ne : noExit xs := noExit_suffix (a := a ++ [.label l]) (by simpa [e] using h.ends)
        have wi : Within L c.W xs := ⟨leaf_suffix (a := a ++ [.label l]) (by simpa [e] using h.within.1),
          fun o ho => h.within.2 o (by
            rw [e, ops_append]; exact List.mem_append.2 (Or.inr (by simpa [ops] using ho)))⟩
        have inn : ∀ l' t', (defined (a ++ .label l :: xs) l' ∧ Γb s0 l' t') ∧ Agree L c.W s0 t' → Γ l' t' := by
          intro l' t' hh
          rw [← e] at hh
          exact (hΓ l' t' hh.1.1).1 ⟨s0, hn, hk, hh⟩
        exact wp_append ne (wp_mono (fun l t _ hg => inn l t hg) (fun l t _ hg => inn l t hg)
          (fun t hq => hk t hq.2 hq.1) (wp_frame wi ha h2))
      | op _ | jcc _ _ | jmp _ | jind _ | call _ _ | ret | exit => exact ih'
  exact key [] b rfl

end Asm
