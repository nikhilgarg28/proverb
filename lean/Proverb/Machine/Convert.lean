/-
Changing the type of stored values for any Corp (RFC 0247 `corp.convert`).
Going through a run of cells in order, the record of each full one is
replaced by one at the new type. No byte changes, so the raw machine takes
no step. The Corp promises its books only for the memory at the end.
-/
import Proverb.Machine.Place

namespace Proverb.Machine
open Charter

/-- The block with the record at `a` taken out. -/
def Block.emptied {V : Values} (b : Block V) (a : Loc) : Block V :=
  { b with recs := b.unrec a.addr.off a.cell }

/-- The block where the cell at `a` holds a `d` with the logical part `g`.
    The record there goes, as for a take, and then those a store of a `d`
    would replace. The bytes stay. -/
def Block.retyped {V : Values} (b : Block V) (a : Loc) (d : V.Ty) (g : V.G) : Block V :=
  { b with recs := ⟨a.addr.off, a.cell, d, g⟩ :: (b.emptied a).kept a (V.size d) 1 }

/-- What one full cell needs. The cell holds `v`, its bytes read as a `d`
    are `w`, `w` holds what `v` held (`reinterprets`), and a store of a `d`
    would not fault after the take. -/
structure Converts (S : Setting) (b : Block S.Vs) (a : Loc) (s d : S.Vs.Ty) (v w : S.Vs.V) :
    Prop where
  old : b.observe s a = some v
  room : fits b d a.addr.off
  image : S.Vs.decode d (b.read a.addr.off (S.Vs.size d)) (S.Vs.ghost w) = some w
  held : S.gst (S.Vs.ghost w) = S.gst (S.Vs.ghost v)
  clear : (b.emptied a).clearable a (S.Vs.size d) 1

/-- The steps of a run of `s` cells from `a`. `none` is an empty cell. -/
inductive CellSteps (S : Setting) (c : Nat) (s d : S.Vs.Ty) :
    Loc → List (Option (S.Vs.V × S.Vs.V)) → Mem S.Vs → Mem S.Vs → Prop
  | nil a m : CellSteps S c s d a [] m m
  | skip {a xs m m'} : CellSteps S c s d (a.elem (S.Vs.size s) 1) xs m m' →
      CellSteps S c s d a (none :: xs) m m'
  | cell {a v w xs m m' b} : m.live a.addr.blk = some b → b.tag = c → Converts S b a s d v w →
      CellSteps S c s d (a.elem (S.Vs.size s) 1) xs
        (m.set a.addr.blk (b.retyped a d (S.Vs.ghost w))) m' →
      CellSteps S c s d a (some (v, w) :: xs) m m'

variable {S : Setting} {c : Nat} {s d : S.Vs.Ty}

/-- The records of the block hold as much as before. -/
theorem retyped_holds {b : Block S.Vs} {a : Loc} {v w : S.Vs.V} (nd : (b.recs.map Rec.key).Nodup)
    (h : Converts S b a s d v w) (t : Nat) :
    blockRec S (b.retyped a d (S.Vs.ghost w)) t = blockRec S b t := by
  obtain ⟨r, hf, hg⟩ := observe_rec h.old
  have one := big_split b.recs (Block.isAt a.addr.off a.cell) (fun r => S.gst r.g t)
  rw [filter_isAt nd hf] at one
  simp only [big_cons, big_nil, unit] at one
  have two := big_split (b.emptied a).recs (Block.hit a (S.Vs.size d) 1) (fun r => S.gst r.g t)
  rw [big_clearable h.clear, unit_left] at two
  show big (_ :: (b.emptied a).kept a (S.Vs.size d) 1) _ = big b.recs _
  rw [big_cons, one, h.held, hg]
  congr 1
  exact two.symm

theorem retyped_keys {b : Block S.Vs} (a : Loc) (d : S.Vs.Ty) (g : S.Vs.G)
    (nd : (b.recs.map Rec.key).Nodup) : ((b.retyped a d g).recs.map Rec.key).Nodup := by
  have nd' : ((b.emptied a).recs.map Rec.key).Nodup := nodup_filter_keys _ nd
  have := run_nodup (b := b.emptied a) (a := a) (sz := S.Vs.size d) (n := 1)
    (f := fun i => if i = 0 then some (⟨a.addr.off, a.cell, d, g⟩ : Rec S.Vs) else none)
    (by intro i r h
        split at h
        · rename_i e; cases h; subst e; simp
        · cases h) nd'
  exact this

/-- The cell reads as the new type. -/
theorem retyped_observe {b : Block S.Vs} {a : Loc} {v w : S.Vs.V} (h : Converts S b a s d v w) :
    (b.retyped a d (S.Vs.ghost w)).observe d a = some w := by
  have hf : (b.retyped a d (S.Vs.ghost w)).find a.addr.off a.cell =
      some ⟨a.addr.off, a.cell, d, S.Vs.ghost w⟩ := by
    simp [Block.find, Block.retyped, Block.isAt]
  have room : fits (b.retyped a d (S.Vs.ghost w)) d a.addr.off := h.room
  unfold Block.observe
  rw [ite_eq_left room, hf]
  simp only [ite_true]
  exact h.image

theorem view_retyped {m : Mem S.Vs} {i : Nat} {b : Block S.Vs} (hl : m.live i = some b)
    (a : Loc) (g : S.Vs.G) (t : Nat) (ne : t ≠ b.tag) :
    (m.set i (b.retyped a d g)).view t = m.view t := by
  obtain ⟨hb, lv⟩ := Mem.live_some hl
  funext j
  by_cases e : j = i
  · subst e
    simp [Mem.view, Mem.live, Mem.set_blocks, Block.retyped, hb, lv, Ne.symm ne]
  · simp [Mem.view, Mem.live, Mem.set_blocks, e]

/-- What a run keeps: memory stays well formed, no raw byte or block
    changes, no holding comes or goes, and no other Corp sees it. -/
theorem CellSteps.keeps {a : Loc} {xs} {m m' : Mem S.Vs} (r : CellSteps S c s d a xs m m') (hm : m.wf) :
    m'.wf ∧ m'.raw = m.raw ∧ (∀ t, recTotal S m' t = recTotal S m t) ∧
      (∀ t, t ≠ c → m'.view t = m.view t) := by
  induction r with
  | nil => exact ⟨hm, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | skip _ ih => exact ih hm
  | @cell a v w xs m m' b hl ht h _ ih =>
    obtain ⟨hb, lv⟩ := Mem.live_some hl
    have nd := (hm.2 _ _ hb).1
    have wf : (m.set a.addr.blk (b.retyped a d (S.Vs.ghost w))).wf := by
      refine ⟨fun j hj => ?_, fun j b' hj => ?_⟩
      · have : j ≠ a.addr.blk := by
          intro e; subst e; rw [hm.1 _ hj] at hb; cases hb
        simp [Mem.set_blocks, this, hm.1 j hj]
      · rw [Mem.set_blocks] at hj
        by_cases e : j = a.addr.blk
        · simp only [e, ite_true, Option.some.injEq] at hj
          subst hj
          exact ⟨retyped_keys a d _ nd, fun dead => by simp [Block.retyped, lv] at dead⟩
        · simp only [e, ite_false] at hj
          exact hm.2 j b' hj
    obtain ⟨wf', raw, held, apart⟩ := ih wf
    refine ⟨wf', ?_, fun t => ?_, fun t ne => ?_⟩
    · rw [raw, Mem.raw_set]
      show m.raw.set a.addr.blk b.toBlock = m.raw
      unfold Raw.Mem.set Mem.raw
      congr 1
      funext j
      by_cases e : j = a.addr.blk <;> simp [e, hb]
    · obtain ⟨E, e1, e2⟩ := recTotal_split (S := S) hm hb t
      rw [held, e1, e2, retyped_holds nd h]
    · rw [apart t ne, view_retyped hl a _ t (by rw [ht]; exact ne)]

/-- What the caller of `convert_at` proves about its Corp (`relabels`): in
    every memory the books allow with `x`, the whole run may be changed, and
    the books allow the memory at its end with `y`. -/
def Relabels (S : Setting) (c : Nat) (s d : S.Vs.Ty) (a : Loc)
    (xs : List (Option (S.Vs.V × S.Vs.V))) (x y : S.F.S c) : Prop :=
  ∀ m rest, m.wf → (S.C c).books (m.view c) (join x rest) →
    ∃ m', CellSteps S c s d a xs m m' ∧ (S.C c).books (m'.view c) (join y rest)

/-- `corp.convert`: every Corp's books hold after the call, and the raw
    memory is the same. -/
theorem convert_step {w : World S} (hw : Inv S w) {a : Loc} {xs} {x y : S.F.S c} {o : Holding S.F}
    (ho : w.own = join (Holding.single c x) o) (R : Relabels S c s d a xs x y) :
    ∃ m', CellSteps S c s d a xs w.mem m' ∧ m'.raw = w.mem.raw ∧
      Inv S ⟨m', join (Holding.single c y) o⟩ := by
  obtain ⟨hm, hb⟩ := hw
  have hc := hb c
  simp only [ho, Holding.join_apply, Holding.single_same] at hc
  rw [assoc] at hc
  obtain ⟨m', run, hc'⟩ := R w.mem _ hm hc
  obtain ⟨wf', raw, held, apart⟩ := run.keeps hm
  refine ⟨m', run, raw, wf', fun t => ?_⟩
  simp only [Holding.join_apply]
  rw [held t]
  by_cases e : c = t
  · subst e
    simp only [Holding.single_same]
    rw [assoc]
    exact hc'
  · have h := hb t
    simp only [ho, Holding.join_apply, Holding.single_ne _ e] at h
    rw [Holding.single_ne _ e, apart t (Ne.symm e)]
    exact h

/-- The steps leave one memory: a run has one result. -/
theorem CellSteps.det {a : Loc} {xs} {m m₁ m₂ : Mem S.Vs} (r₁ : CellSteps S c s d a xs m m₁)
    (r₂ : CellSteps S c s d a xs m m₂) : m₁ = m₂ := by
  induction r₁ with
  | nil => cases r₂; rfl
  | skip _ ih => cases r₂ with | skip r => exact ih r
  | cell hl _ _ _ ih =>
    cases r₂ with
    | cell hl' _ _ r =>
      rw [hl] at hl'
      cases hl'
      exact ih r

/-- Two runs, one after the other (`relabels_then`). The stake between them
    need not be anyone's. -/
theorem CellSteps.append {xs ys} {m₂ m₃ : Mem S.Vs} :
    ∀ {a : Loc} {m₁}, CellSteps S c s d a xs m₁ m₂ →
      CellSteps S c s d (a.elem (S.Vs.size s) xs.length) ys m₂ m₃ →
      CellSteps S c s d a (xs ++ ys) m₁ m₃ := by
  intro a m₁ r
  have shift : ∀ (a : Loc) n, (a.elem (S.Vs.size s) 1).elem (S.Vs.size s) n =
      a.elem (S.Vs.size s) (n + 1) := by
    intro a n
    simp only [Loc.elem, Nat.add_mul, Nat.one_mul, Loc.mk.injEq, Addr.mk.injEq, true_and]
    omega
  induction r with
  | nil a => intro q; simpa [Loc.elem] using q
  | skip _ ih =>
    intro q
    exact .skip (ih (by rw [shift]; simpa using q))
  | cell hl ht h _ ih =>
    intro q
    exact .cell hl ht h (ih (by rw [shift]; simpa using q))

theorem Relabels.append {a : Loc} {xs ys} {x y z : S.F.S c} (one : Relabels S c s d a xs x y)
    (two : Relabels S c s d (a.elem (S.Vs.size s) xs.length) ys y z) :
    Relabels S c s d a (xs ++ ys) x z := by
  intro m rest hm hb
  obtain ⟨m₁, r₁, h₁⟩ := one m rest hm hb
  obtain ⟨m₂, r₂, h₂⟩ := two m₁ rest (r₁.keeps hm).1 h₁
  exact ⟨m₂, r₁.append r₂, h₂⟩

end Proverb.Machine
