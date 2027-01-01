/-
A conversion loses no value that may not be lost (RFC 0247, RFC 0118): where
the claim that comes back is alone at each new value that may not be lost,
stored values still hold each other's claims in no circle.
-/
import Proverb.Machine.Convert
import Proverb.Machine.Owns

namespace Proverb.Machine
open Charter

/-- The records that a run puts in. -/
def Made {V : Values} (s d : V.Ty) : Loc → List (Option (V.V × V.V)) → Nat → Rec V → Prop
  | _, [], _, _ => False
  | a, none :: xs, i, r => Made s d (a.elem (V.size s) 1) xs i r
  | a, some (_, w) :: xs, i, r =>
    (i = a.addr.blk ∧ r = ⟨a.addr.off, a.cell, d, V.ghost w⟩) ∨
      Made s d (a.elem (V.size s) 1) xs i r

variable {S : Setting} {c : Nat} {s d : S.Vs.Ty}

theorem Steps.records {a : Loc} {xs} {m m' : Mem S.Vs} (r : Steps S c s d a xs m m')
    {t i : Nat} {q : Rec S.Vs} (h : Stored m' t i q) :
    (t = c ∧ Made s d a xs i q) ∨ Stored m t i q := by
  induction r with
  | nil => exact .inr h
  | skip _ ih => exact ih h
  | cell hl ht _ _ ih =>
    obtain ⟨_, lv⟩ := Mem.live_some hl
    rcases ih h with ⟨e, made⟩ | st
    · exact .inl ⟨e, .inr made⟩
    · rcases (stored_set hl (by exact lv) (by rfl)).mp st with ⟨rfl, e, hr⟩ | ⟨_, st⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact .inl ⟨e.symm.trans ht, .inl ⟨rfl, rfl⟩⟩
        · exact .inr ⟨_, hl, e, (List.mem_filter.mp (List.mem_filter.mp hr).1).1⟩
      · exact .inr st

/-- `corp.convert`, whole: the books of every Corp hold, no raw byte
    changes, and no value that may not be lost is out of reach. -/
theorem convert_rooted (O : ∀ t, Owning (S.C t)) {w : World S} (hw : Inv S w)
    (hr : Rooted O w.mem) {a : Loc} {xs} {x y : S.F.S c} {o : Holding S.F}
    (ho : w.own = join (Holding.single c x) o) (R : Relabels S c s d a xs x y)
    (K : ∀ i r, Made s d a xs i r → ¬ S.Vs.copyable r.g → (O c).Alone y (r.loc i)) :
    ∃ m', Steps S c s d a xs w.mem m' ∧ m'.raw = w.mem.raw ∧
      Inv S ⟨m', join (Holding.single c y) o⟩ ∧ Rooted O m' := by
  obtain ⟨m', run, raw, inv⟩ := convert_step hw ho R
  refine ⟨m', run, raw, inv, hr.step (fun i r => Made s d a xs i r ∧ Stored m' c i r) ?_ ?_⟩
  · intro t i r st _
    rcases run.records st with ⟨rfl, made⟩ | st
    · exact .inl ⟨made, st⟩
    · exact .inr st
  · rintro t i r ⟨made, st⟩ _ nc q
    exact alone_root O inv (o := o c)
      (by simp only [Holding.join_apply, Holding.single_same]) (K i r made nc) st q

end Proverb.Machine
