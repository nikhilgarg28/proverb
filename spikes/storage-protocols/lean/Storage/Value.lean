/-
Values under weak memory: Stakes that record what a cell holds.

A proof that uses the value a plain read returns (a Treiber pop reading
`node.next`, then CASing the head to it) needs a link between the Stakes
and memory. The link here is a record: a charter may say, of some Stakes,
"cell `k` holds `u`" (`rec x k = some u`). Records agree: a valid
combination keeps every record its parts make (`agree`).

Each event obeys two record laws (`Flow.recAt`):
  * a plain write of `k` leaves no other value recorded for `k`;
  * any other event creates no record of `k` (it may keep, move, copy or
    drop one, never invent one).

`rec_cut`: in every cut whose events are justified, a recorded value is the
value of the cut's last plain write to the cell, and every other plain
write to the cell in the cut happens before that one.

`value_read`: so a plain read whose own Stake records `u` returns `u`. The
read's source write must happen before it (race freedom, `drf_on`, for the
part of the graph already justified), and coherence rules out any write in
between, so the source is the cut's last write.

The graph facts used about plain reads are RC11's:
  * a plain read reads from a plain write of the same cell and returns its
    value (cells are accessed at one size and one mode);
  * the source is earlier in a rank order that also extends happens-before
    (RC11: `po ∪ rf` is acyclic, no load buffering);
  * coherence: no write to the cell happens between the source and the read.
-/
import Storage.Graph

namespace Storage.Graph
open Charter

/-- The cell an access names. -/
def cellOf (a : Access) : Nat × Nat := (a.blk, a.off)

/-- `e` writes cell `k` with a plain (non-atomic) store. -/
def plainWrite (X : Exec) (e : Nat) (k : Nat × Nat) : Prop :=
  ∃ a, X.acc e = some a ∧ a.write = true ∧ a.atomic = false ∧ cellOf a = k

section
variable {R : Type} [Charter R]

/-- What an event consumes and produces, as in its exchange. -/
def Flow.inS (X : Exec) (Φ : Flow R) (e : Nat) : R :=
  join (join (Φ.pre X e) (big (Φ.wd e) Φ.dep)) (big (Φ.cp e) (fun w => Φ.pers (Φ.dep w)))

def Flow.outS (Φ : Flow R) (e : Nat) : R := join (Φ.post e) (Φ.out e)

/-- The record laws of one event, against every frame. -/
def Flow.recAt (X : Exec) (Φ : Flow R) (rec : R → Nat × Nat → Option Nat) (wv : Nat → Nat)
    (e : Nat) : Prop :=
  (∀ k, plainWrite X e k → ∀ f u, valid (join (Φ.outS e) f) →
      rec (join (Φ.outS e) f) k = some u → u = wv e) ∧
  (∀ k, ¬ plainWrite X e k → ∀ f u, valid (join (Φ.inS X e) f) →
      rec (join (Φ.outS e) f) k = some u → rec (join (Φ.inS X e) f) k = some u)

/-- An event is justified: its exchange is valid, it obeys the record laws,
    and its Stake permits its access. -/
def Flow.good (X : Exec) (P : Perm R) (Φ : Flow R) (rec : R → Nat × Nat → Option Nat)
    (wv : Nat → Nat) (e : Nat) : Prop :=
  Φ.exchAt X e ∧ Φ.recAt X rec wv e ∧ ∀ a, X.acc e = some a → P.perm (Φ.pre X e) a

end

theorem overlap_of_cell {a b : Access} (h : cellOf a = cellOf b) (ha : 0 < a.size) (hb : 0 < b.size) :
    overlap a b := by
  simp only [cellOf, Prod.mk.injEq] at h
  exact ⟨h.1, a.off, Nat.le_refl _, by omega, by omega, by omega⟩

/-- Two events of one thread are ordered by program order. -/
theorem po_total {X : Exec} (hX : X.ok) {x y : Nat} (hx : x < X.N) (hy : y < X.N)
    (ht : X.th x = X.th y) (hne : x ≠ y) : X.step x y ∨ X.step y x := by
  have hi : X.ix x ≠ X.ix y := fun h => hne (by
    rw [← hX.id_th x hx, ← hX.id_th y hy, ht, h])
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · exact Or.inl ⟨hx, hy, Or.inl ⟨ht, h⟩⟩
  · exact Or.inr ⟨hy, hx, Or.inl ⟨ht.symm, h⟩⟩

/-- Conflicting accesses whose events are justified, together with all
    that happens before them, are ordered by happens-before. -/
theorem ordered {R : Type} [Charter R] {X : Exec} (hX : X.ok) {P : Perm R} {Φ : Flow R}
    (hW : Φ.wf X) {e1 e2 : Nat} (h1 : e1 < X.N) (h2 : e2 < X.N) (hne : e1 ≠ e2)
    (hgood : ∀ x, x < X.N → (X.hb x e1 ∨ X.hb x e2) → Φ.exchAt X x)
    {a1 a2 : Access} (p1 : P.perm (Φ.pre X e1) a1) (p2 : P.perm (Φ.pre X e2) a2)
    (hc : conflict a1 a2) : X.hb e1 e2 ∨ X.hb e2 e1 := by
  by_cases ht : X.th e1 = X.th e2
  · rcases po_total hX h1 h2 ht hne with h | h
    · exact Or.inl (Relation.TransGen.single h)
    · exact Or.inr (Relation.TransGen.single h)
  by_cases n12 : X.hb e1 e2
  · exact Or.inl n12
  by_cases n21 : X.hb e2 e1
  · exact Or.inr n21
  exact absurd hc (drf_on X hX P Φ hW e1 e2 h1 h2 ht hgood a1 a2 p1 p2 n12 n21)

section Rec
variable {R : Type} [Charter R] {X : Exec} {P : Perm R} {Φ : Flow R}
  {rec : R → Nat × Nat → Option Nat} {wv : Nat → Nat}

/-- In every justified cut, a recorded value is the value of the cut's last
    plain write to the cell: every other plain write to it in the cut
    happens before that one. -/
theorem rec_cut (hX : X.ok) (hW : Φ.wf X)
    (agree : ∀ x y k u, valid (join x y) → rec x k = some u → rec (join x y) k = some u)
    (pos : ∀ e a, e < X.N → X.acc e = some a → 0 < a.size)
    (init_rec : ∀ k, rec (big (List.range X.nt) Φ.init) k = none) :
    ∀ n c, csize X c = n → Closed X c → (∀ e, inCut X c e → Φ.good X P rec wv e) →
      ∀ k u, rec (total X Φ c) k = some u →
        ∃ w, inCut X c w ∧ plainWrite X w k ∧ wv w = u ∧
          ∀ w', inCut X c w' → plainWrite X w' k → w' = w ∨ X.hb w' w := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro c hn hc hg k u hr
  by_cases hz : n = 0
  · subst hz
    rw [total_empty hX hW c hc hn, init_rec] at hr
    exact absurd hr (by simp)
  obtain ⟨e, c', G, eIn, inCut', hc', hlt, noAfter, h', h⟩ := cut_step hX hW c hc (by omega)
  by_cases hwk : plainWrite X e k
  · -- `e` is the cut's last write to `k`
    have V := cut_valid hX hW _ c rfl hc (fun x hx => (hg x hx).1)
    rw [h] at V hr
    have hu := (hg e eIn).2.1.1 k hwk G u V hr
    refine ⟨e, eIn, hwk, hu.symm, fun w' hw' hpw' => ?_⟩
    by_cases hwe : w' = e
    · exact Or.inl hwe
    right
    obtain ⟨a', ha', hw1, hp1, hk1⟩ := hpw'
    obtain ⟨a, ha, _, hp, hk⟩ := hwk
    have conf : conflict a' a :=
      ⟨overlap_of_cell (hk1.trans hk.symm) (pos _ _ hw'.1 ha') (pos _ _ eIn.1 ha), Or.inl hw1,
        fun h => by rw [hp1] at h; exact Bool.false_ne_true h.1⟩
    have hgood : ∀ x, x < X.N → (X.hb x w' ∨ X.hb x e) → Φ.exchAt X x := by
      intro x _ hx
      rcases hx with hx | hx
      · exact (hg x (down_hb X hc hx hw')).1
      · exact (hg x (down_hb X hc hx eIn)).1
    rcases ordered hX hW hw'.1 eIn.1 hwe hgood ((hg w' hw').2.2 a' ha') ((hg e eIn).2.2 a ha) conf
      with h | h
    · exact h
    · exact absurd h (noAfter w' hw')
  · -- `e` makes no record of `k`: the record was already in the smaller cut
    have V' := cut_valid hX hW _ c' rfl hc' (fun x hx => (hg x ((inCut' x).mp hx).1).1)
    rw [h'] at V'
    rw [h] at hr
    have hr' : rec (total X Φ c') k = some u := by
      rw [h']; exact (hg e eIn).2.1.2 k hwk G u V' hr
    obtain ⟨w, hwc, hpw, hwv, hall⟩ :=
      ih _ (by omega) c' rfl hc' (fun x hx => hg x ((inCut' x).mp hx).1) k u hr'
    refine ⟨w, ((inCut' w).mp hwc).1, hpw, hwv, fun w' hw' hpw' => ?_⟩
    have hne : w' ≠ e := fun h => hwk (h ▸ hpw')
    exact hall w' ((inCut' w').mpr ⟨hw', hne⟩) hpw'

/-- A plain read whose Stake records `u` for its cell returns `u`, given
    that everything before it (in the rank order) is justified. -/
theorem value_read (hX : X.ok) (hW : Φ.wf X)
    (agree : ∀ x y k u, valid (join x y) → rec x k = some u → rec (join x y) k = some u)
    (pos : ∀ e a, e < X.N → X.acc e = some a → 0 < a.size)
    (init_rec : ∀ k, rec (big (List.range X.nt) Φ.init) k = none)
    (rv rf : Nat → Nat) {e : Nat} (he : e < X.N) {a : Access} (ha : X.acc e = some a)
    (hpl : a.atomic = false)
    (hg : ∀ x, x < X.N → X.rank x < X.rank e → Φ.good X P rec wv x)
    (pe : P.perm (Φ.pre X e) a)
    -- the graph facts about this read (RC11)
    (s_lt : rf e < X.N) (s_w : plainWrite X (rf e) (cellOf a)) (s_val : rv e = wv (rf e))
    (s_rank : X.rank (rf e) < X.rank e)
    (s_coh : ∀ w, plainWrite X w (cellOf a) → ¬ (X.hb (rf e) w ∧ X.hb w e))
    {u : Nat} (hu : rec (Φ.pre X e) (cellOf a) = some u) : rv e = u := by
  obtain ⟨c, hc, cin, fr, _⟩ := below_cut X hX e e he he
  have fe := fr (hb_irrefl hX e)
  have goodC : ∀ x, inCut X c x → Φ.good X P rec wv x := by
    intro x hx
    have hb : X.hb x e := by
      rcases ((cin x hx.1).mp hx).2 with h | h <;> exact h
    exact hg x hx.1 (rank_hb hX hb)
  have V := cut_valid hX hW _ c rfl hc (fun x hx => (goodC x hx).1)
  -- the read's own Stake is part of the cut's total
  have hold_e : hold X Φ c (X.th e) = Φ.pre X e := by simp only [hold, Flow.pre, fe]
  have m1 : X.th e ∈ List.range X.nt := List.mem_range.mpr (hX.th_lt e he)
  have split : total X Φ c = join (Φ.pre X e)
      (join (join (big ((List.range X.nt).erase (X.th e)) (hold X Φ c))
        (big (List.range Φ.M) (active X Φ c))) (big (List.range Φ.M) (sent X Φ c))) := by
    unfold total
    rw [big_erase _ _ _ m1 List.nodup_range, hold_e]
    ac_rfl
  have hr : rec (total X Φ c) (cellOf a) = some u := by
    rw [split] at V ⊢; exact agree _ _ _ _ V hu
  obtain ⟨w, hwc, hpw, hwv, hall⟩ := rec_cut hX hW agree pos init_rec _ c rfl hc goodC _ u hr
  -- the source write happens before the read
  have hse : X.hb (rf e) e := by
    obtain ⟨a', ha', hw1, _, hk1⟩ := s_w
    have conf : conflict a' a :=
      ⟨overlap_of_cell hk1 (pos _ _ s_lt ha') (pos _ _ he ha), Or.inl hw1,
        fun h => by rw [hpl] at h; exact Bool.false_ne_true h.2.1⟩
    have hne : rf e ≠ e := fun h => by rw [h] at s_rank; exact Nat.lt_irrefl _ s_rank
    have hgood : ∀ x, x < X.N → (X.hb x (rf e) ∨ X.hb x e) → Φ.exchAt X x := by
      intro x hx h
      rcases h with h | h
      · exact (hg x hx (Nat.lt_trans (rank_hb hX h) s_rank)).1
      · exact (hg x hx (rank_hb hX h)).1
    rcases ordered hX hW s_lt he hne hgood ((hg _ s_lt s_rank).2.2 a' ha') pe conf with h | h
    · exact h
    · exact absurd (Nat.lt_trans (rank_hb hX h) s_rank) (Nat.lt_irrefl _)
  have hsc : inCut X c (rf e) := (cin _ s_lt).mpr ⟨s_lt, Or.inl hse⟩
  -- so the source is the cut's last write, by coherence
  rcases hall _ hsc s_w with h | h
  · rw [s_val, h, hwv]
  · have hwe : X.hb w e := by
      rcases ((cin w hwc.1).mp hwc).2 with h | h <;> exact h
    exact absurd ⟨h, hwe⟩ (s_coh w hpw)

/-- What an event consumes (its holding, the messages it withdraws, the
    persistent parts it copies) is valid, once everything that happens
    before it is justified. -/
theorem inS_valid (hX : X.ok) (hW : Φ.wf X) {e : Nat} (he : e < X.N)
    (hgood : ∀ x, x < X.N → X.hb x e → Φ.exchAt X x) : valid (Φ.inS X e) := by
  obtain ⟨c, hc, cin, fr, _⟩ := below_cut X hX e e he he
  have fe := fr (hb_irrefl hX e)
  have hte := hX.th_lt e he
  have hie := hX.ix_lt e he
  -- the cut below `e`, plus `e`
  let c2 : Nat → Nat := fun t => if t = X.th e then X.ix e + 1 else c t
  have in2 : ∀ x, inCut X c2 x ↔ inCut X c x ∨ x = e := by
    intro x
    constructor
    · rintro ⟨hx, hix⟩
      by_cases ht : X.th x = X.th e
      · simp only [c2, ht, ite_true] at hix
        by_cases hi : X.ix x = X.ix e
        · right; rw [← hX.id_th x hx, ← hX.id_th e he, ht, hi]
        · left; exact ⟨hx, by rw [ht, fe]; omega⟩
      · simp only [c2, ht, ite_false] at hix
        exact Or.inl ⟨hx, hix⟩
    · rintro (⟨hx, hix⟩ | rfl)
      · refine ⟨hx, ?_⟩
        by_cases ht : X.th x = X.th e
        · simp only [c2, ht, ite_true]; rw [ht, fe] at hix; omega
        · simp only [c2, ht, ite_false]; exact hix
      · exact ⟨he, by simp [c2]⟩
  have hc2 : Closed X c2 := by
    refine ⟨fun t => ?_, fun t ht => ?_, fun x x' hs hx => ?_⟩
    · simp only [c2]; split
      · rename_i h; subst h; omega
      · exact hc.le t
    · have : t ≠ X.th e := by omega
      simp only [c2, this, ite_false]; exact hc.out t ht
    · rcases (in2 x).mp hx with h | h
      · exact (in2 x').mpr (Or.inl (hc.down x x' hs h))
      · subst h
        exact (in2 x').mpr (Or.inl ((cin x' hs.1).mpr ⟨hs.1, Or.inl (Relation.TransGen.single hs)⟩))
  have hz : csize X c2 ≠ 0 := by
    intro h0
    have := sum_zero h0 (X.th e) (List.mem_range.mpr hte)
    simp [c2] at this
  obtain ⟨e', c', G, eIn', inC', hc', _, noAfter, h', _⟩ := cut_step hX hW c2 hc2 hz
  -- the frontier event of greatest rank is `e`
  have ee : e' = e := by
    apply Classical.byContradiction; intro hne
    have hx : inCut X c e' := ((in2 e').mp eIn').resolve_right hne
    have hb : X.hb e' e := by
      rcases ((cin e' hx.1).mp hx).2 with h | h <;> exact h
    exact noAfter e ((in2 e).mpr (Or.inr rfl)) hb
  have V := cut_valid hX hW _ c' rfl hc' (fun x hx => by
    have h1 := (inC' x).mp hx
    have hxc : inCut X c x := ((in2 x).mp h1.1).resolve_right (by rw [← ee]; exact h1.2)
    have hb : X.hb x e := by
      rcases ((cin x hxc.1).mp hxc).2 with h | h <;> exact h
    exact hgood x hxc.1 hb)
  rw [h', ee] at V
  exact valid_part _ _ V

end Rec
end Storage.Graph
