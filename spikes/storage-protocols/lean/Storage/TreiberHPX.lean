/-
A concrete execution of `TreiberHP`: the graph assumptions `TG` can all
hold, so the theorems are not vacuous.

One node (`A = 1`), two threads. Thread 0 initializes `head` and `L`.
Thread 1 runs the script push, pop, push: it allocates node 1, publishes
it, pops it (protect, fence, validate, read `next`, CAS, reset), scans
both hazard slots, frees node 1, then allocates node 1 again and
publishes it once more. The free and the reuse both happen.

Events: 0..1 are thread 0's, 2..20 thread 1's (event `e` is step `e - 2`).
-/
import Storage.TreiberHP

namespace Storage.TreiberHP.Concrete
open Storage.Graph Storage.Lend Storage.FenceLog Storage.TreiberHP

def cScr (t k : Nat) : Option Bool :=
  if t = 1 then [some true, some false, some true].getD k none else none

def cSt (e : Nat) : Ctl :=
  [.I0, .IL,
   .PA 0, .PH 0 1, .PW 0 1 0, .PC 0 1 0,
   .QH 1, .QC 1 1, .QF 1 1, .QV 1 1, .QN 1 1, .QX 1 1 0, .QZ 1 1 true,
   .RF 1 1, .RS 1 1 0, .RS 1 1 1, .RD 1 1,
   .PA 2, .PH 2 1, .PW 2 1 0, .PC 2 1 0].getD e .done

def cTh (e : Nat) : Nat := if e < 2 then 0 else 1

/-- What each read returns (0 for events that read nothing). -/
def cVal (e : Nat) : Nat := [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 2].getD e 0

/-- Reads-from. Event 14 (the scan of `hp[0]`) reads the initial 0. -/
def cRfL : List (Option Nat) :=
  [none, none, some 1, some 0, none, some 0, some 5, none, none, some 5, none, some 5, none,
   none, none, some 12, some 2, some 16, some 11, none, some 11]
def cRf (e : Nat) : Option Nat := cRfL.getD e none

def cX : Exec where
  nt := 2
  len t := if t = 0 then 2 else 19
  N := 21
  th := cTh
  ix e := if e < 2 then e else e - 2
  id t j := if t = 0 then j else j + 2
  acc e := accOf (cTh e) (cSt e)
  sw a b := cRf b = some a
  rank e := e

/-- Atomic writes, grouped by cell: `head` (1), `L` (2), `hp[1]` (3). -/
def grp (e : Nat) : Nat :=
  [1, 2, 2, 0, 0, 1, 0, 3, 0, 0, 0, 1, 3, 0, 0, 0, 2, 2, 0, 0, 1].getD e 0

def cMo (a b : Nat) : Prop := a < b ∧ b < 21 ∧ grp a ≠ 0 ∧ grp a = grp b
def cSc (a b : Nat) : Prop := a = 8 ∧ b = 13
/-- The plain write each plain read reads: event 10 reads event 4. -/
def cPl (_ : Nat) : Nat := 4

instance : DecidableRel cMo := fun a b => by unfold cMo; infer_instance

theorem twentyone {e : Nat} (h : e < 21) :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 ∨
    e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 14 ∨ e = 15 ∨ e = 16 ∨ e = 17 ∨ e = 18 ∨ e = 19 ∨ e = 20 := by
  omega

theorem cRf_big {e : Nat} (he : ¬ e < 21) : cRf e = none := by
  simp only [cRf, List.getD]
  rw [List.getElem?_eq_none (by simp [cRfL]; omega)]; rfl

theorem cX_ok : cX.ok where
  th_lt e h := by simp only [cX, cTh] at *; split <;> omega
  ix_lt e h := by simp only [cX, cTh] at *; by_cases h0 : e < 2 <;> simp [h0] <;> omega
  id_lt t j ht hj := by simp only [cX] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> omega
  th_id t j ht hj := by
    simp only [cX, cTh] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> (repeat' split) <;> omega
  ix_id t j ht hj := by
    simp only [cX] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> (repeat' split) <;> omega
  id_th e h := by simp only [cX, cTh] at *; by_cases h0 : e < 2 <;> simp [h0] <;> omega
  rank_po e e' h h' hp := by
    simp only [cX, cTh, Exec.po] at *
    by_cases h0 : e < 2 <;> by_cases h2 : e' < 2 <;> simp [h0, h2] at hp ⊢ <;> omega
  rank_sw a b h := by
    simp only [cX] at *
    have key : ∀ b, b < 21 → ∀ a, cRf b = some a → a < b := by decide
    by_cases hb : b < 21
    · exact key b hb a h
    · rw [cRf_big hb] at h; cases h

theorem cX_st {e : Nat} (he : e < 21) : stAt cX 1 cScr cVal e = cSt e := by
  rcases twentyone he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cSt_big {e : Nat} (he : ¬ e < 21) : cSt e = .done := by
  simp only [cSt, List.getD]
  rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- The cell of an event, from the concrete states. -/
def cCell (e : Nat) : Option (Nat × Nat) := (accOf (cTh e) (cSt e)).map fun a => (a.blk, a.off)

theorem cCell_eq {e : Nat} (he : e < 21) : cellAt cX 1 cScr cVal e = cCell e := by
  simp only [cellAt, cCell, cX_st he]; rfl

theorem cAW {e : Nat} : AW cX 1 cScr cVal e ↔ e < 21 ∧ isWr (cSt e) (cVal e) = true := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← cX_st h1]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [cX_st h1]; exact h2⟩

/-- Atomic writes of one cell are exactly one group. -/
theorem grp_okB : ∀ a, a < 21 → ∀ b, b < 21 →
    (isWr (cSt a) (cVal a) && isWr (cSt b) (cVal b) && cCell a == cCell b) = true →
    (grp a != 0 && grp a == grp b) = true := by
  intro a ha; rcases twentyone ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem grp_ok (a : Nat) (ha : a < 21) (b : Nat) (hb : b < 21) (wa : isWr (cSt a) (cVal a) = true)
    (wb : isWr (cSt b) (cVal b) = true) (hc : cCell a = cCell b) : grp a ≠ 0 ∧ grp a = grp b := by
  have := grp_okB a ha b hb (by simp [wa, wb, hc])
  simp at this; exact this

theorem grp_aw : ∀ a, a < 21 → grp a ≠ 0 → isWr (cSt a) (cVal a) = true := by decide

theorem grp_cellB : ∀ a, a < 21 → ∀ b, b < 21 → (grp a != 0 && grp a == grp b) = true →
    (cCell a == cCell b) = true := by
  intro a ha; rcases twentyone ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem grp_cell (a : Nat) (ha : a < 21) (b : Nat) (hb : b < 21) (g0 : grp a ≠ 0) (gab : grp a = grp b) :
    cCell a = cCell b := by
  have := grp_cellB a ha b hb (by simp only [gab] at g0 ⊢; simp [g0])
  simpa using this

/-- Every atomic read, checked: initial 0 or a write of its cell with the value. -/
theorem rd_ok : ∀ e, e < 21 → isRd (cSt e) = true →
    (cRf e = none ∧ cVal e = 0) ∨
    (∃ w, w < 21 ∧ cRf e = some w ∧ isWr (cSt w) (cVal w) = true ∧ cCell w = cCell e ∧
      cVal e = wvOf 1 (cSt w) (cVal w)) := by
  intro e he; rcases twentyone he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rmw_ok : ∀ e, e < 21 → isRd (cSt e) = true → isWr (cSt e) (cVal e) = true →
    ∃ w, w < 21 ∧ cRf e = some w ∧ cMo w e ∧ ∀ w', w' < 21 → ¬ (cMo w w' ∧ cMo w' e) := by
  intro e he; rcases twentyone he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem coh_ok : ∀ r, r < 21 → ∀ w', w' < r → ∀ w, cRf r = some w → ¬ cMo w w' := by
  intro r hr; rcases twentyone hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rf_lt' : ∀ e, e < 21 → ∀ w, cRf e = some w → w < 21 := by decide


/-- The fence rule, for the one fence pair (8 before 13): every atomic
    store before fence 8 is seen by every atomic load of its cell after
    fence 13. -/
theorem fence_ok : ∀ w, w < 21 → ∀ r, r < 21 → 2 ≤ w → w < 8 → 13 < r →
    (∀ x y, accOf (cTh w) (cSt w) = some x → x.write = true → x.atomic = true →
      accOf (cTh r) (cSt r) = some y → y.write = false → y.atomic = true →
      x.blk = y.blk → x.off = y.off →
      ∃ w', cRf r = some w' ∧ (w' = w ∨ cMo w w')) := by
  intro w hw r hr h2 h8 h13
  rcases twentyone hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try omega) <;>
  rcases twentyone hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try omega) <;>
  intro x y hx _ _ hy _ _ _ _ <;>
  simp [cTh, cSt, accOf, headA, LA, hpA, nextA] at hx hy <;> subst hx <;> subst hy <;>
  simp_all <;> decide

theorem plainW_lt {w : Nat} {k : Nat × Nat} (h : plainWrite cX w k) : w < 21 := by
  apply Classical.byContradiction; intro hw
  obtain ⟨a, ha, _⟩ := h
  simp [cX, cSt_big hw, accOf] at ha

theorem plain_cells : ∀ w, w < 21 → ∀ a, accOf (cTh w) (cSt w) = some a → a.write = true →
    a.atomic = false → (a.blk, a.off) = (1, 0) → w = 4 ∨ w = 19 := by
  intro w hw; rcases twentyone hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  intro a ha <;> simp [cTh, cSt, accOf, headA, LA, hpA, nextA] at ha <;> subst ha <;> simp

theorem cX_graph : TG cX 1 cScr cVal cRf cMo cSc cPl where
  hX := cX_ok
  acc e he := by show accOf (cTh e) (cSt e) = _; rw [cX_st he]; rfl
  rd e he hr := by
    have he' : e < 21 := he
    rw [cX_st he'] at hr
    rcases rd_ok e he' hr with h | ⟨w, hw, h1, h2, h3, h4⟩
    · exact Or.inl h
    · refine Or.inr ⟨w, h1, hw, ?_, ?_, ?_⟩
      · rw [cX_st hw]; exact h2
      · rw [cCell_eq hw, cCell_eq he']; exact h3
      · rw [cX_st hw]; exact h4
  rmw e he hr hw := by
    have he' : e < 21 := he
    rw [cX_st he'] at hr hw
    obtain ⟨w, _, h1, h2, h3⟩ := rmw_ok e he' hr hw
    exact ⟨w, h1, h2, fun w' ⟨m1, m2⟩ => h3 w' (by have := m2.1; have := m2.2.1; omega) ⟨m1, m2⟩⟩
  sw e w _ h := h
  rf_lt e w h := by
    by_cases he : e < 21
    · exact rf_lt' e he w h
    · rw [cRf_big he] at h; cases h
  mo_asym a b h h' := by unfold cMo at h h'; omega
  mo_trans a b c h h' := by unfold cMo at *; omega
  mo_dom a b h := by
    obtain ⟨ab, b21, g0, gab⟩ := h
    have a21 : a < 21 := by omega
    refine ⟨cAW.2 ⟨a21, grp_aw a a21 g0⟩, cAW.2 ⟨b21, grp_aw b b21 (gab ▸ g0)⟩, ?_⟩
    rw [cCell_eq a21, cCell_eq b21]; exact grp_cell a a21 b b21 g0 gab
  mo_total a b ha hb hc hne := by
    obtain ⟨a21, wa⟩ := cAW.1 ha
    obtain ⟨b21, wb⟩ := cAW.1 hb
    rw [cCell_eq a21, cCell_eq b21] at hc
    obtain ⟨g0, gab⟩ := grp_ok a a21 b b21 wa wb hc
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨h, b21, g0, gab⟩
    · exact Or.inr ⟨h, a21, gab ▸ g0, gab.symm⟩
  mo_po a b ha hb hc hp := by
    obtain ⟨a21, wa⟩ := cAW.1 ha
    obtain ⟨b21, wb⟩ := cAW.1 hb
    rw [cCell_eq a21, cCell_eq b21] at hc
    obtain ⟨g0, gab⟩ := grp_ok a a21 b b21 wa wb hc
    have : a < b := by
      simp only [Exec.po, cX, cTh] at hp
      by_cases h0 : a < 2 <;> by_cases h1 : b < 2 <;> simp [h0, h1] at hp <;> omega
    exact ⟨this, b21, g0, gab⟩
  fences := {
    total := fun f g hf hg ff fg ne => by
      rw [cX_st hf] at ff; rw [cX_st hg] at fg
      have hf' : f < 21 := hf
      have hg' : g < 21 := hg
      have key : ∀ f, f < 21 → isFence (cSt f) = true → f = 8 ∨ f = 13 := by decide
      unfold cSc
      rcases key f hf' ff with rfl | rfl <;> rcases key g hg' fg with rfl | rfl <;> simp at ne ⊢
    rule := fun w f g r hw _ _ hr hsl _ _ pwf hsc pgr => by
      obtain ⟨rfl, rfl⟩ := hsc
      have hw' : w < 21 := hw
      have hr' : r < 21 := hr
      simp only [Exec.po, cX, cTh] at pwf pgr
      have h2 : 2 ≤ w ∧ w < 8 := by by_cases h0 : w < 2 <;> simp [h0] at pwf <;> omega
      have h13 : 13 < r := by by_cases h0 : r < 2 <;> simp [h0] at pgr <;> omega
      obtain ⟨x, y, hx, xw, xa, hy, yw, ya, xb, xo⟩ := hsl
      exact fence_ok w hw' r hr' h2.1 h2.2 h13 x y hx xw xa hy yw ya xb xo }
  coh r w w' hr hrf hmo hhb := by
    have := rank_hb cX_ok hhb
    exact coh_ok r hr w' this w hrf hmo
  plain e he k h hs := by
    have he' : e < 21 := he
    rw [cX_st he'] at hs
    have key : ∀ e, e < 21 → ∀ k h, cSt e = .QN k h → e = 10 ∧ h = 1 := by
      intro e he; rcases twentyone he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cSt]
    obtain ⟨rfl, rfl⟩ := key e he' k h hs
    refine ⟨by decide, ⟨nextA 1 true, rfl, rfl, rfl, rfl⟩, by rw [cX_st (by decide)]; rfl,
      by decide, fun w hw ⟨h1, h2⟩ => ?_⟩
    have r1 := rank_hb cX_ok h1
    have r2 := rank_hb cX_ok h2
    have w21 := plainW_lt hw
    obtain ⟨a, ha, aw, aa, ac⟩ := hw
    rcases plain_cells w w21 a ha aw aa ac with rfl | rfl <;> simp [cX, cPl] at r1 r2

/-- The theorems apply to this execution: the free (event 16) holds the
    whole node, and the pop's CAS (event 11) installs the `next` recorded
    at the push. -/
example : Whole (inp cX 1 cScr cVal cRf 16) 1 :=
  treiberHP_free cX_graph (by decide) (cX_st (by decide))

example : ∃ w, cRf 11 = some w ∧
    Vals ((flow cX 1 cScr cVal cRf).dep (mainM cX w)) 1 (some 0) ∧ (0 : Nat) ≠ 1 :=
  treiberHP_pop cX_graph (by decide) (cX_st (by decide)) rfl

end Storage.TreiberHP.Concrete
