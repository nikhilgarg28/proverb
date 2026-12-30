import Proverb.CoreSpec.Rules

/-!
# Chapter 13 core, as specified: inversion of the place rules

What a derivation of `PlaceOk` for a given form of place must have been
built from. The examples use these to show that a planted mistake has no
derivation.
-/
namespace Proverb.CoreSpec

variable {Tm LT : Type} [DecidableEq Tm]
variable {K : Logic Tm LT} {D : Decls Tm LT}

/-- A local is the place of its own entry in `G`. -/
theorem PlaceOk.loc_inv {S : State Tm LT} {x : String} {rp : RPlace Tm} {T : CTy Tm LT}
    {c : Content Tm LT} (h : PlaceOk K D S (.loc x) rp T c) :
    rp = ⟨.loc x, []⟩ ∧ ∃ a, S.lookup x = some { ty := T, access := a, content := c } := by
  cases h with
  | loc hl => exact ⟨rfl, _, hl⟩

/-- A field is read in an open place at its own content, or in a whole
struct at the struct's content. -/
theorem PlaceOk.field_inv {S : State Tm LT} {p : Place Tm LT} {f : String} {rp : RPlace Tm}
    {T : CTy Tm LT} {c : Content Tm LT} (h : PlaceOk K D S (.field p f) rp T c) :
    ∃ rp0 T0 c0, PlaceOk K D S p rp0 T0 c0 ∧ rp = rp0.push (.field f) ∧
      ((∃ fs ob, c0 = .opened fs ob ∧ fs.lookup f = some (T, c)) ∨
       (∃ t fs U, c0 = .whole t ∧ D.fieldsOf T0 = some fs ∧ fs.lookup f = some U ∧
          T = K.substTy (K.siblings t fs) U ∧ c = .whole (K.part t (.field f)))) := by
  cases h with
  | openField hp hf => exact ⟨_, _, _, hp, rfl, .inl ⟨_, _, rfl, hf⟩⟩
  | wholeField hp hfs hf => exact ⟨_, _, _, hp, rfl, .inr ⟨_, _, _, rfl, hfs, hf, rfl, rfl⟩⟩

/-- An element is read in a whole array or slice, at an index that is an
operand evaluated without changing the state, with a proof that it is in
bounds (`core.check.element`). -/
theorem PlaceOk.elem_inv {S : State Tm LT} {p : Place Tm LT} {o : Operand Tm LT} {pr : Tm}
    {rp : RPlace Tm} {T : CTy Tm LT} {c : Content Tm LT}
    (h : PlaceOk K D S (.elem p o pr) rp T c) :
    ∃ rp0 T0 t n w z i, PlaceOk K D S p rp0 T0 (.whole t) ∧ K.elems T0 t = some (T, n) ∧
      OperandOk K D S o (.int w false z) i S ∧ K.hasType S.logic pr (K.inBounds (K.indexModel w i) n) ∧
      rp = rp0.push (.elem (K.indexModel w i)) ∧ c = .whole (K.elem T0 t (K.indexModel w i) pr) := by
  cases h with
  | elem hp he ho hpr => exact ⟨_, _, _, _, _, _, _, hp, he, ho, hpr, rfl, rfl⟩

/-- `copy p` reads a whole place and leaves the state (`core.check.copy`). -/
theorem OperandOk.copy_inv {S S' : State Tm LT} {p : Place Tm LT} {T : CTy Tm LT} {t : Tm}
    (h : OperandOk K D S (.copy p) T t S') :
    S' = S ∧ ∃ rp, PlaceOk K D S p rp T (.whole t) ∧ D.copy T ∧ S.canRead K rp := by
  cases h with
  | copy hp hc _ _ hr => exact ⟨rfl, _, hp, hc, hr⟩

omit [DecidableEq Tm] in
/-- Two paths that both begin at an element either go on from one index, or
are apart only given that the indices differ (`core.check.apart`). -/
theorem PathSep.elems_inv {i j : Tm} {p q : List (RProj Tm)} {s : Sep LT}
    (h : PathSep K (.elem i :: p) (.elem j :: q) s) :
    (i = j ∧ PathSep K p q s) ∨ (i ≠ j ∧ s = .given (K.ne i j)) := by
  cases h with
  | same h => exact .inl ⟨rfl, h⟩
  | elems hne => exact .inr ⟨hne, rfl⟩

omit [DecidableEq Tm] in
/-- A path through no side of a `Merged` has no other side
(`core.check.merged`). -/
theorem twins_nil {T : CTy Tm LT} {π : List (RProj Tm)} (h : ∀ f, .field f ∈ π → otherSide f = none) :
    ∀ {before qs}, twins D T before π = some qs → qs = [] := by
  induction π with
  | nil => intro _ _ hq; simp [twins] at hq; exact hq
  | cons j π ih =>
    intro before qs hq
    have ih := @ih fun f hf => h f (List.mem_cons_of_mem _ hf)
    unfold twins at hq
    cases hr : twins D T (before ++ [j]) π with
    | none => simp [hr] at hq
    | some rest =>
      cases j with
      | field f => simp [hr, h f List.mem_cons_self] at hq; exact hq ▸ ih hr
      | _ => simp [hr] at hq; exact hq ▸ ih hr

/-- A write through no payload and no side of a `Merged` changes its place
alone. -/
theorem Writes.here {S S' : State Tm LT} {p : RPlace Tm} {c : Content Tm LT} (h : Writes K D S p c S')
    (hp : S.payloadUnder p = none) (hs : ∀ f, .field f ∈ p.path → otherSide f = none) :
    WritesHere K D S p c S' := by
  obtain ⟨S1, x, l, qs, _, _, hq, hw, hu⟩ := h
  cases twins_nil hs hq
  cases hu
  simpa [hp] using hw

end Proverb.CoreSpec
