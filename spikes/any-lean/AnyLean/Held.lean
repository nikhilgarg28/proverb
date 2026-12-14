/-!
# Decision 13: `Held` of a trait value, and release by an erased walk

`mem.containers.release` lets an arena take back everything a value owns
by a resource step on its `Held`, with no code run. The step is checked
statically, generically over hidden types. This file models that check
(`Rel`) for a trait value type `Any<|S: B| Body>`, with three candidate
rules for what the check may do with a trait value's `Held`:

* `opaque` — the current text of `gen.any.model`: `Held` of a trait value is
  an opaque logical type. Nothing takes it apart.
* `dictDissolve` — the answer the issue leans to: when the bound includes
  `Dissolve<a>`, the trait value dissolves through the dictionary.
* `transparent` — `Held<Any<|S: B| Body>>` is the logical trait value
  `Any<|S: B| Held<Body>>`. The walk takes it apart like the runtime value,
  with a fresh `S` that has exactly what the bound gives.

What a runtime `Held` is: `HV`, a tree of block tokens (`blk`), obligations
of types declared `!Discard` with nothing to discharge them (`obl`), and
trait values carrying their witness (`pack`). Release frees one block per
`blk` and is stuck at an `obl`.

Results:

* `rel_sound`: under every rule, an accepted release never meets an
  obligation at run time, so it frees exactly `blocks v`: the `Dissolve`
  contract (`release_frees_blocks`).
* `opaque` and `dictDissolve` reject `Any<|S: Show| BoxIn<a, S>>`, though
  every runtime value of it releases cleanly (`showBox_*`).
* Every rule must reject `Any<|S: Job + ?Discard| BoxIn<a, S>>`: a value
  with an obligation inside exists (`lostBox_*`).
* `dictDissolve` accepts only what `transparent` accepts (`dict_le_transparent`).
-/

namespace AnyLean.Held

/-- What a bound says about its type name, as far as `Held` is concerned. -/
structure Bound where
  discard : Bool    -- `false` for `?Discard`
  dissolve : Bool   -- the bound includes `Dissolve<a>`
  deriving DecidableEq, Repr

inductive Ty where
  | word                         -- holds nothing; `Discard`
  | obl                          -- declared `!Discard`, no `Dissolve`
  | box (t : Ty)                 -- `BoxIn<a, t>`: a block of `a` and the content
  | bvar
  | sk (i : Nat)                 -- a type introduced by a destructure
  | any (β : Bound) (body : Ty)  -- `Any<|S: β| body>`
  deriving DecidableEq, Repr

namespace Ty

def «open» : Ty → Ty → Ty
  | .bvar, c => c
  | .box t, c => .box (t.open c)
  | t, _ => t

def substSk (ρ : Nat → Option Ty) : Ty → Ty
  | .sk i => match ρ i with
    | some c => c
    | none => .sk i
  | .box t => .box (t.substSk ρ)
  | .any β b => .any β (b.substSk ρ)
  | t => t

def HasSk (i : Nat) : Ty → Prop
  | .sk j => i = j
  | .box t => t.HasSk i
  | .any _ b => b.HasSk i
  | _ => False

def NoSk : Ty → Prop
  | .sk _ => False
  | .box t => t.NoSk
  | .any _ b => b.NoSk
  | _ => True

def NoBvar : Ty → Prop
  | .bvar => False
  | .box t => t.NoBvar
  | _ => True

end Ty

open Ty

abbrev Ctx := Nat → Option Bound

def ext (Γ : Ctx) (i : Nat) (β : Bound) : Ctx := fun j => if j = i then some β else Γ j

def SkIn (Γ : Ctx) : Ty → Prop
  | .sk j => Γ j ≠ none
  | .box t => SkIn Γ t
  | .any _ b => SkIn Γ b
  | _ => True

/-- `Held<t>` holds nothing linear: it may be dropped. -/
inductive Disc : Ctx → Ty → Prop
  | word : Disc Γ .word
  | sk : Γ i = some β → β.discard = true → Disc Γ (.sk i)
  | any : Γ i = none → Disc (ext Γ i β) (body.open (.sk i)) → Disc Γ (.any β body)

inductive Opt where
  | opaque
  | dictDissolve
  | transparent
  deriving DecidableEq

/-- The static check of a release: the erased walk can end `Held<t>`. -/
inductive Rel (o : Opt) : Ctx → Ty → Prop
  | disc : Disc Γ t → Rel o Γ t
  | box : Rel o Γ t → Rel o Γ (.box t)
  | sk : Γ i = some β → β.dissolve = true → Rel o Γ (.sk i)
  | anyDict : o = .dictDissolve → β.dissolve = true → Γ i = none →
      Rel o (ext Γ i β) (body.open (.sk i)) → Rel o Γ (.any β body)
  | anyTransparent : o = .transparent → Γ i = none →
      Rel o (ext Γ i β) (body.open (.sk i)) → Rel o Γ (.any β body)

def Closed (c : Ty) : Prop := c.NoSk ∧ c.NoBvar

/-- A closed witness satisfies a bound: `Discard` unless `?Discard`, and an
implementation of `Dissolve<a>` if the bound asks for one. An implementation
exists exactly when the type's own release checks. -/
def Sat (o : Opt) (β : Bound) (c : Ty) : Prop :=
  (β.discard = true → Disc (fun _ => none) c) ∧ (β.dissolve = true → Rel o (fun _ => none) c)

/-- Runtime `Held` values. -/
inductive HV where
  | unit
  | obl
  | blk (v : HV)
  | pack (c : Ty) (v : HV)

inductive HasH (o : Opt) : HV → Ty → Prop
  | word : HasH o .unit .word
  | obl : HasH o .obl .obl
  | box : HasH o v t → HasH o (.blk v) (.box t)
  | pack : Closed c → Sat o β c → HasH o v (body.open c) → HasH o (.pack c v) (.any β body)

def NoObl : HV → Prop
  | .obl => False
  | .blk v => NoObl v
  | .pack _ v => NoObl v
  | .unit => True

def Empty : HV → Prop
  | .unit => True
  | .pack _ v => Empty v
  | _ => False

def blocks : HV → Nat
  | .blk v => blocks v + 1
  | .pack _ v => blocks v
  | _ => 0

/-- The erased walk at run time: the number of blocks returned, or stuck. -/
def release : HV → Option Nat
  | .unit => some 0
  | .obl => none
  | .blk v => (release v).map (· + 1)
  | .pack _ v => release v

theorem release_frees_blocks : ∀ {v : HV}, NoObl v → release v = some (blocks v) := by
  intro v
  induction v with
  | unit => intro _; rfl
  | obl => intro h; exact h.elim
  | blk v ih => intro h; simp [release, blocks, ih h]
  | pack c v ih => intro h; simp [release, blocks, ih h]

theorem noObl_of_empty : ∀ {v : HV}, Empty v → NoObl v := by
  intro v
  induction v with
  | unit => intro _; trivial
  | obl => intro h; exact h.elim
  | blk _ _ => intro h; exact h.elim
  | pack _ _ ih => exact ih

/-! ## Substitution -/

def upd (ρ : Nat → Option Ty) (i : Nat) (c : Ty) : Nat → Option Ty :=
  fun j => if j = i then some c else ρ j

structure EnvOK (o : Opt) (Γ : Ctx) (ρ : Nat → Option Ty) : Prop where
  sks : ∀ i β, Γ i = some β → ∃ c, ρ i = some c ∧ Closed c ∧ Sat o β c
  rclosed : ∀ i c, ρ i = some c → c.NoBvar

theorem open_of_noBvar {c : Ty} (h : c.NoBvar) (x : Ty) : c.open x = c := by
  induction c with
  | box t ih => simp [Ty.open, ih h]
  | bvar => exact absurd h (by simp [Ty.NoBvar])
  | _ => rfl

theorem open_subst (ρ : Nat → Option Ty) (hρ : ∀ i c, ρ i = some c → c.NoBvar)
    (b c : Ty) : (b.open c).substSk ρ = (b.substSk ρ).open (c.substSk ρ) := by
  induction b with
  | box t ih => simp [Ty.open, Ty.substSk, ih]
  | sk j =>
    simp only [Ty.open, Ty.substSk]
    cases h : ρ j with
    | none => rfl
    | some c' => simp [open_of_noBvar (hρ j c' h)]
  | _ => rfl

theorem subst_upd_irrel (ρ : Nat → Option Ty) (i : Nat) (c : Ty) :
    ∀ {t : Ty}, ¬ t.HasSk i → t.substSk (upd ρ i c) = t.substSk ρ := by
  intro t
  induction t with
  | sk j =>
    intro h
    have hne : j ≠ i := fun e => h (by simp [Ty.HasSk, e])
    simp [Ty.substSk, upd, hne]
  | box t ih => intro h; simp [Ty.substSk, ih h]
  | any β b ih => intro h; simp [Ty.substSk, ih h]
  | _ => intro _; rfl

theorem not_hasSk {Γ : Ctx} {i : Nat} (hi : Γ i = none) :
    ∀ {t : Ty}, SkIn Γ t → ¬ t.HasSk i := by
  intro t
  induction t with
  | sk j => intro h hs; simp [Ty.HasSk] at hs; subst hs; exact h hi
  | box t ih => exact ih
  | any _ b ih => exact ih
  | _ => intro _ hs; exact hs

theorem skIn_ext {Γ : Ctx} (i : Nat) (β : Bound) : ∀ {t : Ty}, SkIn Γ t → SkIn (ext Γ i β) t := by
  intro t
  induction t with
  | sk j =>
    intro h
    simp only [SkIn, ext]
    split
    · simp
    · exact h
  | box t ih => exact ih
  | any _ b ih => exact ih
  | _ => intro _; trivial

theorem open_skIn {Γ : Ctx} {c : Ty} (hc : SkIn Γ c) :
    ∀ {b : Ty}, SkIn Γ b → SkIn Γ (b.open c) := by
  intro b
  induction b with
  | bvar => intro _; exact hc
  | box t ih => exact ih
  | _ => intro h; exact h

theorem noSk_skIn : ∀ {c : Ty}, c.NoSk → ∀ Γ, SkIn Γ c := by
  intro c
  induction c with
  | sk _ => intro h; exact h.elim
  | box t ih => exact ih
  | any _ b ih => exact ih
  | _ => intro _ _; trivial

theorem substSk_noSk (ρ : Nat → Option Ty) : ∀ {c : Ty}, c.NoSk → c.substSk ρ = c := by
  intro c
  induction c with
  | sk _ => intro h; exact h.elim
  | box t ih => intro h; simp [Ty.substSk, ih h]
  | any _ b ih => intro h; simp [Ty.substSk, ih h]
  | _ => intro _; rfl

theorem closedCtx : ∀ {o : Opt} (ρ : Nat → Option Ty) (hr : ∀ i c, ρ i = some c → c.NoBvar),
    EnvOK o (fun _ => none) ρ :=
  fun ρ hr => ⟨by intro i β h; simp at h, hr⟩

/-- Entering a trait value at run time: the fresh name stands for the witness. -/
theorem enter {o : Opt} {Γ : Ctx} {ρ : Nat → Option Ty} {i : Nat} {β : Bound} {c body : Ty}
    (he : EnvOK o Γ ρ) (hi : Γ i = none) (hs : SkIn Γ body) (hc : Closed c) (hsat : Sat o β c) :
    EnvOK o (ext Γ i β) (upd ρ i c) ∧
      (body.open (.sk i)).substSk (upd ρ i c) = (body.substSk ρ).open c ∧
      SkIn (ext Γ i β) (body.open (.sk i)) := by
  have hr' : ∀ j c', upd ρ i c j = some c' → c'.NoBvar := by
    intro j c' h
    simp only [upd] at h
    split at h
    · cases h; exact hc.2
    · exact he.rclosed j c' h
  refine ⟨⟨?_, hr'⟩, ?_, ?_⟩
  · intro j β' h
    simp only [ext] at h
    by_cases hj : j = i
    · subst hj; simp at h; subst h; exact ⟨c, by simp [upd], hc, hsat⟩
    · simp [hj] at h
      obtain ⟨c', h1, h2⟩ := he.sks j β' h
      exact ⟨c', by simp [upd, hj, h1], h2⟩
  · rw [open_subst _ hr', subst_upd_irrel ρ i c (not_hasSk hi hs)]
    simp [Ty.substSk, upd]
  · exact open_skIn (by simp [SkIn, ext]) (skIn_ext i β hs)

/-! ## Soundness of the static check -/

theorem disc_sound {o : Opt} : ∀ (v : HV) (Γ : Ctx) (ρ : Nat → Option Ty) (t : Ty),
    Disc Γ t → SkIn Γ t → EnvOK o Γ ρ → HasH o v (t.substSk ρ) → Empty v := by
  have he0 : EnvOK o (fun _ => none) (fun _ => none) :=
    closedCtx _ (by intro (i : Nat) (c : Ty) h; simp at h)
  intro v
  induction v with
  | unit => intros; trivial
  | obl =>
    intro Γ ρ t hd hs he hh
    cases hd with
    | word => cases hh
    | @sk _ β i hΓ hdisc =>
      obtain ⟨c, hc, _, hsat⟩ := he.sks i β hΓ
      simp only [Ty.substSk, hc] at hh
      have hdc := hsat.1 hdisc
      cases hh; cases hdc
    | any _ _ => cases hh
  | blk w _ =>
    intro Γ ρ t hd hs he hh
    cases hd with
    | word => cases hh
    | @sk _ β i hΓ hdisc =>
      obtain ⟨c, hc, _, hsat⟩ := he.sks i β hΓ
      simp only [Ty.substSk, hc] at hh
      have hdc := hsat.1 hdisc
      cases hh; cases hdc
    | any _ _ => cases hh
  | pack c w ih =>
    intro Γ ρ t hd hs he hh
    have step : ∀ (Γ : Ctx) (ρ : Nat → Option Ty) (j : Nat) (β : Bound) (body : Ty),
        EnvOK o Γ ρ → Γ j = none → SkIn Γ body → Disc (ext Γ j β) (body.open (.sk j)) →
        HasH o (.pack c w) (.any β (body.substSk ρ)) → Empty (.pack c w) := by
      intro Γ ρ j β body he hj hs hd hh
      cases hh with
      | pack hcl hsat hw =>
        obtain ⟨he', heq, hs'⟩ := enter he hj hs hcl hsat
        exact ih _ _ _ hd hs' he' (heq ▸ hw)
    cases hd with
    | word => cases hh
    | @sk _ β i hΓ hdisc =>
      obtain ⟨c0, hc0, hcl0, hsat0⟩ := he.sks i β hΓ
      simp only [Ty.substSk, hc0] at hh
      cases hsat0.1 hdisc with
      | word => cases hh
      | sk h _ => simp at h
      | @any _ j β' body hj hd' =>
        have hb : body.NoSk := hcl0.1
        refine step _ (fun _ => none) j β' body he0 hj (noSk_skIn hb _) hd' ?_
        rw [substSk_noSk _ hb]; exact hh
    | @any _ j β body hj hd' =>
      simp only [Ty.substSk] at hh
      exact step Γ ρ j β body he hj hs hd' hh

/-- An accepted release meets no obligation, under any of the three rules. -/
theorem rel_sound {o : Opt} : ∀ (v : HV) (Γ : Ctx) (ρ : Nat → Option Ty) (t : Ty),
    Rel o Γ t → SkIn Γ t → EnvOK o Γ ρ → HasH o v (t.substSk ρ) → NoObl v := by
  have he0 : EnvOK o (fun _ => none) (fun _ => none) :=
    closedCtx _ (by intro (i : Nat) (c : Ty) h; simp at h)
  intro v
  induction v with
  | unit => intros; trivial
  | obl =>
    intro Γ ρ t hr hs he hh
    cases hr with
    | disc hd => exact noObl_of_empty (disc_sound _ _ _ _ hd hs he hh)
    | box _ => cases hh
    | @sk _ β i hΓ hdis =>
      obtain ⟨c, hc, hcl, hsat⟩ := he.sks i β hΓ
      simp only [Ty.substSk, hc] at hh
      cases hh
      cases hsat.2 hdis with
      | disc hd => cases hd
    | anyDict _ _ _ _ => cases hh
    | anyTransparent _ _ _ => cases hh
  | blk w ih =>
    intro Γ ρ t hr hs he hh
    cases hr with
    | disc hd => exact noObl_of_empty (disc_sound _ _ _ _ hd hs he hh)
    | box hr' =>
      simp only [Ty.substSk] at hh
      cases hh with
      | box hw => exact ih _ _ _ hr' hs he hw
    | @sk _ β i hΓ hdis =>
      obtain ⟨c, hc, hcl, hsat⟩ := he.sks i β hΓ
      simp only [Ty.substSk, hc] at hh
      cases hh with
      | box hw =>
        cases hsat.2 hdis with
        | disc hd => cases hd
        | box hr' =>
          have hb : Ty.NoSk _ := hcl.1
          simp only [Ty.NoSk] at hb
          refine ih _ _ _ hr' (noSk_skIn hb _) he0 ?_
          rw [substSk_noSk _ hb]; exact hw
    | anyDict _ _ _ _ => cases hh
    | anyTransparent _ _ _ => cases hh
  | pack c w ih =>
    intro Γ ρ t hr hs he hh
    -- entering a trait value: the walk continues in the body, with the witness
    have step : ∀ (Γ : Ctx) (ρ : Nat → Option Ty) (i : Nat) (β : Bound) (body : Ty),
        EnvOK o Γ ρ → Γ i = none → SkIn Γ body →
        Rel o (ext Γ i β) (body.open (.sk i)) →
        HasH o (.pack c w) (.any β (body.substSk ρ)) → NoObl (.pack c w) := by
      intro Γ ρ i β body he hi hs hr hh
      cases hh with
      | pack hcl hsat hw =>
        obtain ⟨he', heq, hs'⟩ := enter he hi hs hcl hsat
        exact ih _ _ _ hr hs' he' (heq ▸ hw)
    cases hr with
    | disc hd => exact noObl_of_empty (disc_sound _ _ _ _ hd hs he hh)
    | box _ => cases hh
    | @sk _ β i hΓ hdis =>
      obtain ⟨c0, hc0, hcl0, hsat0⟩ := he.sks i β hΓ
      simp only [Ty.substSk, hc0] at hh
      cases hsat0.2 hdis with
      | disc hd =>
        refine noObl_of_empty (disc_sound _ (fun _ => none) (fun _ => none) c0 hd
          (noSk_skIn hcl0.1 _) he0 ?_)
        rw [substSk_noSk _ hcl0.1]; exact hh
      | box _ => cases hh
      | sk h _ => simp at h
      | @anyDict _ j β' body _ _ hj hr' =>
        have hb : body.NoSk := hcl0.1
        refine step _ (fun _ => none) j β' body he0 hj (noSk_skIn hb _) hr' ?_
        rw [substSk_noSk _ hb]; exact hh
      | @anyTransparent _ j β' body _ hj hr' =>
        have hb : body.NoSk := hcl0.1
        refine step _ (fun _ => none) j β' body he0 hj (noSk_skIn hb _) hr' ?_
        rw [substSk_noSk _ hb]; exact hh
    | @anyDict _ j β body _ _ hj hr' =>
      simp only [Ty.substSk] at hh
      exact step Γ ρ j β body he hj hs hr' hh
    | @anyTransparent _ j β body _ hj hr' =>
      simp only [Ty.substSk] at hh
      exact step Γ ρ j β body he hj hs hr' hh

/-- For a closed type: an accepted release of any of its runtime values
returns exactly the blocks the value holds. -/
theorem release_ok {o : Opt} {t : Ty} {v : HV} (ht : Closed t) (hr : Rel o (fun _ => none) t)
    (hv : HasH o v t) : release v = some (blocks v) := by
  have he0 : EnvOK o (fun _ => none) (fun _ => none) :=
    closedCtx _ (by intro i c h; simp at h)
  apply release_frees_blocks
  refine rel_sound v _ _ t hr (noSk_skIn ht.1 _) he0 ?_
  rw [substSk_noSk _ ht.1]; exact hv

/-- The rule that goes through the dictionary accepts no more than the
transparent rule. -/
theorem dict_le_transparent : ∀ {Γ : Ctx} {t : Ty}, Rel .dictDissolve Γ t → Rel .transparent Γ t := by
  intro Γ t h
  induction h with
  | disc hd => exact .disc hd
  | box _ ih => exact .box ih
  | sk h1 h2 => exact .sk h1 h2
  | anyDict _ _ hi _ ih => exact .anyTransparent rfl hi ih
  | anyTransparent ho _ _ _ => cases ho

/-- Under the opaque rule, a trait value is released only if its `Held` can
simply be dropped. -/
theorem opaque_only_drops : ∀ {Γ : Ctx} {β : Bound} {body : Ty},
    Rel .opaque Γ (.any β body) → Disc Γ (.any β body) := by
  intro Γ β body h
  cases h with
  | disc hd => exact hd
  | anyDict ho _ _ _ => cases ho
  | anyTransparent ho _ _ => cases ho

/-! ## The three cases from the arena -/

def showB : Bound := ⟨true, false⟩    -- `S: Show`
def jobB : Bound := ⟨false, true⟩     -- `S: Job + ?Discard + Dissolve<a>`
def lostB : Bound := ⟨false, false⟩   -- `S: Job + ?Discard`

def showBox : Ty := .any showB (.box .bvar)
def jobBox : Ty := .any jobB (.box .bvar)
def lostBox : Ty := .any lostB (.box .bvar)

theorem not_disc_box : ∀ {Γ : Ctx} {β : Bound}, ¬ Disc Γ (.any β (.box .bvar)) := by
  intro Γ β h
  cases h with
  | any _ hd => cases hd

/-- `Any<|S: Show| BoxIn<a, S>>`: every runtime value releases, returning
its box's block, under any rule. -/
theorem showBox_values_release {o : Opt} {v : HV} (hv : HasH o v showBox) :
    release v = some (blocks v) ∧ blocks v = 1 := by
  cases hv with
  | pack hcl hsat hw =>
    rename_i c w
    simp only [Ty.open] at hw
    cases hw with
    | box hx =>
      rename_i x
      have hd := hsat.1 rfl
      have hr0 : EnvOK o (fun _ => none) (fun _ => none) :=
        closedCtx _ (by intro i c h; simp at h)
      have he : Empty x := disc_sound x _ _ c hd (noSk_skIn hcl.1 _) hr0
        (by rw [substSk_noSk _ hcl.1]; exact hx)
      have hb : blocks x = 0 := by
        clear hx hd
        induction x with
        | unit => rfl
        | obl => exact he.elim
        | blk _ _ => exact he.elim
        | pack _ _ ih => exact ih he
      constructor
      · exact release_frees_blocks (by simp only [NoObl]; exact noObl_of_empty he)
      · simp [blocks, hb]


/-- The opaque rule (current text) keeps `Any<|S: Show| BoxIn<a, S>>` in the
arena, and so does the dictionary rule, since `Show` has no `Dissolve`. -/
theorem showBox_rejected_opaque : ¬ Rel .opaque (fun _ => none) showBox := by
  intro h
  exact not_disc_box (opaque_only_drops h)

theorem showBox_rejected_dict : ¬ Rel .dictDissolve (fun _ => none) showBox := by
  intro h
  cases h with
  | disc hd => exact not_disc_box hd
  | anyDict _ hdis _ _ => simp [showB] at hdis
  | anyTransparent ho _ _ => cases ho

theorem showBox_accepted_transparent : Rel .transparent (fun _ => none) showBox :=
  .anyTransparent (i := 0) rfl rfl (.box (.disc (.sk (β := showB) (by simp [ext]) rfl)))

/-- Yet it holds a block the arena must get back. -/
example : HasH .opaque (.pack .word (.blk .unit)) showBox ∧ blocks (.pack .word (.blk .unit)) = 1 :=
  ⟨.pack ⟨trivial, trivial⟩ ⟨fun _ => .word, fun h => by simp [showB] at h⟩ (.box .word), rfl⟩

/-- `Any<|S: Job + ?Discard + Dissolve<a>| BoxIn<a, S>>`: the dictionary rule
and the transparent rule accept it; the opaque rule does not. -/
theorem jobBox_rejected_opaque : ¬ Rel .opaque (fun _ => none) jobBox := by
  intro h
  exact not_disc_box (opaque_only_drops h)

theorem jobBox_accepted_dict : Rel .dictDissolve (fun _ => none) jobBox :=
  .anyDict (i := 0) rfl rfl rfl (.box (.sk (β := jobB) (by simp [ext]) rfl))

/-- A job that owns an allocation of its own is a valid witness; an
obligation with no `Dissolve` is not. -/
example : Sat .dictDissolve jobB (.box .word) :=
  ⟨fun h => by simp [jobB] at h, fun _ => .box (.disc .word)⟩

example (o : Opt) : ¬ Sat o jobB .obl := by
  intro h
  cases h.2 rfl with
  | disc hd => cases hd

/-- `Any<|S: Job + ?Discard| BoxIn<a, S>>` must be rejected by every rule:
a runtime value with an obligation inside exists, and the walk is stuck. -/
theorem lostBox_stuck (o : Opt) :
    HasH o (.pack .obl (.blk .obl)) lostBox ∧ release (.pack .obl (.blk .obl)) = none :=
  ⟨.pack ⟨trivial, trivial⟩ ⟨fun h => by simp [lostB] at h, fun h => by simp [lostB] at h⟩ (.box .obl),
   rfl⟩

theorem lostBox_rejected (o : Opt) : ¬ Rel o (fun _ => none) lostBox := by
  intro h
  have hv := (lostBox_stuck o).1
  have := release_ok (t := lostBox) ⟨trivial, trivial⟩ h hv
  simp [release] at this

end AnyLean.Held
