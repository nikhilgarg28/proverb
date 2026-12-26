/-
Using the race-freedom theorem.

  * `reads_latest`: in a race-free execution a plain read reads the
    happens-before-latest write (from RC11's coherence axioms), so the
    value a Stake records is the value the read returns.
  * `ByteStake`: a per-byte Stake with plain reads (fractions), plain
    writes (whole), and atomic access at a fixed range. Its `separate` law
    is proved, so mixed-size atomics, atomic/plain mixing and per-byte
    atomic memcpy are covered by `drf` with no extra rule. Switching a
    byte range between plain and atomic is one Exchange (`mode_switch`).
  * Message passing: with release/acquire (an sw edge) a Stake flow
    exists (`mp_flow_ok`); with a relaxed flag (no sw edge) NO Stake flow
    exists for any Charter (`mp_relaxed_unprovable`).
  * Lock-style withdrawals: RMW atomicity gives `wd_once`.
-/
import Storage.Graph

namespace Storage.Graph
open Charter

/-! ### Plain reads see the latest write -/

/-- `wr` are the writes to one byte, `r` a plain read of it reading from
    `w`. Coherence: no read from an hb-later write; hb-ordered writes are
    mo-ordered; a read never reads a write mo-before an hb-earlier one. -/
theorem reads_latest (X : Exec) (mo rf : Nat → Nat → Prop) (wr : Nat → Prop) (r w : Nat)
    (hw : wr w) (hrf : rf w r)
    (drf_rw : ∀ w', wr w' → X.hb w' r ∨ X.hb r w')
    (drf_ww : ∀ w1 w2, wr w1 → wr w2 → w1 ≠ w2 → X.hb w1 w2 ∨ X.hb w2 w1)
    (coh_rf : ∀ w', rf w' r → ¬ X.hb r w')
    (coh_ww : ∀ w1 w2, wr w1 → wr w2 → X.hb w1 w2 → mo w1 w2)
    (coh_rd : ∀ w', wr w' → X.hb w' r → w' ≠ w → mo w' w)
    (mo_asym : ∀ a b, mo a b → ¬ mo b a) :
    X.hb w r ∧ ∀ w', wr w' → X.hb w' r → w' = w ∨ X.hb w' w := by
  refine ⟨?_, fun w' hw' h => ?_⟩
  · rcases drf_rw w hw with h | h
    · exact h
    · exact absurd h (coh_rf w hrf)
  · by_cases e : w' = w
    · exact Or.inl e
    · right
      have m1 := coh_rd w' hw' h e
      rcases drf_ww w' w hw' hw e with h2 | h2
      · exact h2
      · exact absurd m1 (mo_asym _ _ (coh_ww w w' hw hw' h2))

/-! ### Byte Stakes: plain, atomic, mixed sizes

One byte's Stake has three nonnegative parts: a plain-read fraction, a
plain-write fraction (writing needs all of it), and an atomic fraction for
each access range (o, s). Join adds pointwise. Valid: each part at most 1,
writing excludes reading, atomic excludes plain, and only one atomic range
may be in use at a time. -/

structure BS where
  rd : Rat
  wr : Rat
  atm : Nat → Nat → Rat
  rd0 : 0 ≤ rd
  wr0 : 0 ≤ wr
  atm0 : ∀ o s, 0 ≤ atm o s

namespace BS

theorem ext' {a b : BS} (h1 : a.rd = b.rd) (h2 : a.wr = b.wr) (h3 : a.atm = b.atm) : a = b := by
  cases a; cases b; simp_all

def join (a b : BS) : BS :=
  ⟨a.rd + b.rd, a.wr + b.wr, fun o s => a.atm o s + b.atm o s,
   by have := a.rd0; have := b.rd0; grind, by have := a.wr0; have := b.wr0; grind,
   fun o s => by have := a.atm0 o s; have := b.atm0 o s; grind⟩

def zero : BS := ⟨0, 0, fun _ _ => 0, by decide, by decide, fun _ _ => by decide⟩

def valid (x : BS) : Prop :=
  x.rd ≤ 1 ∧ x.wr ≤ 1 ∧ (0 < x.wr → x.rd = 0) ∧ (∀ o s, x.atm o s ≤ 1) ∧
  (∀ o s, 0 < x.atm o s → x.rd = 0 ∧ x.wr = 0) ∧
  (∀ o s o' s', 0 < x.atm o s → 0 < x.atm o' s' → o = o' ∧ s = s')

instance : Charter BS where
  join := join
  valid := valid
  empty := zero
  comm a b := ext' (Rat.add_comm _ _) (Rat.add_comm _ _) (funext fun o => funext fun s => Rat.add_comm _ _)
  assoc a b c := ext' (Rat.add_assoc _ _ _) (Rat.add_assoc _ _ _)
    (funext fun o => funext fun s => Rat.add_assoc _ _ _)
  unit a := ext' (Rat.add_zero _) (Rat.add_zero _) (funext fun o => funext fun s => Rat.add_zero _)
  valid_part a b h := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have := a.rd0; have := b.rd0; have := a.wr0; have := b.wr0
    simp only [join] at h1 h2 h3 h4 h5 h6
    refine ⟨by grind, by grind, fun hw => by have := h3 (by grind); grind, fun o s => by
      have := h4 o s; have := b.atm0 o s; grind, fun o s ha => by
      have := b.atm0 o s; have := h5 o s (by grind); grind, fun o s o' s' ha ha' => by
      have := b.atm0 o s; have := b.atm0 o' s'; exact h6 o s o' s' (by grind) (by grind)⟩
  valid_empty := by
    refine ⟨by decide, by decide, fun h => by simp [zero] at h, fun _ _ => by show (0:Rat) ≤ 1; decide,
      fun _ _ h => by simp [zero] at h, fun _ _ _ _ h => by simp [zero] at h⟩

end BS

/-- A holding: one byte Stake per (block, offset). -/
abbrev Bytes := Nat → Nat → BS

instance : Charter Bytes := funCharter

def permits (x : Bytes) (a : Access) : Prop :=
  ∀ k, a.off ≤ k → k < a.off + a.size →
    if a.atomic then 0 < (x a.blk k).atm a.off a.size
    else if a.write then (x a.blk k).wr = 1
    else 0 < (x a.blk k).rd ∨ (x a.blk k).wr = 1

/-- A plain access's permission gives a read or the whole write fraction. -/
theorem plain_some {x : Bytes} {a : Access} (h : permits x a) (na : a.atomic = false) (k : Nat)
    (k1 : a.off ≤ k) (k2 : k < a.off + a.size) : 0 < (x a.blk k).rd ∨ (x a.blk k).wr = 1 := by
  have := h k k1 k2
  simp only [na, Bool.false_eq_true, ite_false] at this
  split at this
  · exact Or.inr this
  · exact this

theorem plain_write {x : Bytes} {a : Access} (h : permits x a) (na : a.atomic = false)
    (wa : a.write = true) (k : Nat) (k1 : a.off ≤ k) (k2 : k < a.off + a.size) :
    (x a.blk k).wr = 1 := by
  have := h k k1 k2
  simp only [na, wa, Bool.false_eq_true, ite_false, ite_true] at this
  exact this

theorem atomic_pos {x : Bytes} {a : Access} (h : permits x a) (ha : a.atomic = true) (k : Nat)
    (k1 : a.off ≤ k) (k2 : k < a.off + a.size) : 0 < (x a.blk k).atm a.off a.size := by
  have := h k k1 k2
  simp only [ha, ite_true] at this
  exact this

/-- Validity of a joined byte, unpacked. -/
theorem joined (p q : BS) (v : BS.valid (BS.join p q)) :
    p.rd + q.rd ≤ 1 ∧ p.wr + q.wr ≤ 1 ∧ (0 < p.wr + q.wr → p.rd + q.rd = 0) ∧
    (∀ o s, 0 < p.atm o s + q.atm o s → p.rd + q.rd = 0 ∧ p.wr + q.wr = 0) ∧
    (∀ o s o' s', 0 < p.atm o s + q.atm o s → 0 < p.atm o' s' + q.atm o' s' → o = o' ∧ s = s') := by
  obtain ⟨v1, v2, v3, _, v5, v6⟩ := v
  exact ⟨v1, v2, v3, v5, v6⟩

/-- Plain against plain with a write: impossible in a valid join. -/
theorem pp (p q : BS) (v : BS.valid (BS.join p q)) (hp : p.wr = 1)
    (hq : 0 < q.rd ∨ q.wr = 1) : False := by
  obtain ⟨_, v2, v3, _, _⟩ := joined p q v
  have := p.rd0; have := q.rd0; have := q.wr0
  rcases hq with hq | hq
  · have := v3 (by grind); grind
  · grind

/-- Atomic against plain: impossible in a valid join. -/
theorem ap (p q : BS) (v : BS.valid (BS.join p q)) (o s : Nat) (hp : 0 < p.atm o s)
    (hq : 0 < q.rd ∨ q.wr = 1) : False := by
  obtain ⟨_, _, _, v5, _⟩ := joined p q v
  have := p.rd0; have := q.rd0; have := p.wr0; have := q.wr0; have := q.atm0 o s
  have := v5 o s (by grind)
  rcases hq with hq | hq <;> grind

theorem bytes_separate (x y : Bytes) (a b : Access) (v : valid (join x y))
    (px : permits x a) (py : permits y b) : ¬ conflict a b := by
  rintro ⟨⟨hblk, k, k1, k2, k3, k4⟩, hw, hnot⟩
  have vk : BS.valid (BS.join (x a.blk k) (y a.blk k)) := v a.blk k
  have vk' : BS.valid (BS.join (y a.blk k) (x a.blk k)) := by
    have e : BS.join (y a.blk k) (x a.blk k) = BS.join (x a.blk k) (y a.blk k) :=
      Charter.comm (y a.blk k) (x a.blk k)
    rw [e]; exact vk
  have pyk : permits y { b with blk := a.blk } := by rw [hblk]; exact py
  cases ha : a.atomic <;> cases hb : b.atomic
  · -- plain / plain
    have qa := plain_some px ha k k1 k2
    have qb := plain_some pyk hb k k3 k4
    rcases hw with wa | wb
    · exact pp _ _ vk (plain_write px ha wa k k1 k2) qb
    · exact pp _ _ vk' (plain_write pyk hb wb k k3 k4) qa
  · -- plain / atomic
    exact ap _ _ vk' b.off b.size (atomic_pos pyk hb k k3 k4) (plain_some px ha k k1 k2)
  · -- atomic / plain
    exact ap _ _ vk a.off a.size (atomic_pos px ha k k1 k2) (plain_some pyk hb k k3 k4)
  · -- atomic / atomic: two ranges in use at once must be the same range
    obtain ⟨_, _, _, _, v6⟩ := joined _ _ vk
    have pa := atomic_pos px ha k k1 k2
    have pb := atomic_pos pyk hb k k3 k4
    have := v6 a.off a.size b.off b.size
      (by have := (y a.blk k).atm0 a.off a.size; grind)
      (by have := (x a.blk k).atm0 b.off b.size; grind)
    exact hnot ⟨ha, hb, hblk, this.1, this.2⟩

def bytesPerm : Perm Bytes := ⟨permits, bytes_separate⟩

/-- The whole plain Stake of a byte, and the whole atomic Stake at (o, s). -/
def wholePlain : BS := ⟨0, 1, fun _ _ => 0, by decide, by decide, fun _ _ => by decide⟩
def wholeAtomic (o s : Nat) : BS :=
  ⟨0, 0, fun o' s' => if o' = o ∧ s' = s then 1 else 0, by decide, by decide,
   fun _ _ => by split <;> decide⟩

theorem whole_frame_zero_plain (f : BS) (h : BS.valid (BS.join wholePlain f)) : f = BS.zero := by
  obtain ⟨_, v2, v3, _, v5, _⟩ := h
  simp only [BS.join, wholePlain] at v2 v3 v5
  have := f.rd0; have := f.wr0
  apply BS.ext'
  · have := v3 (by grind); simp [BS.zero]; grind
  · simp [BS.zero]; grind
  · funext o s
    have := f.atm0 o s
    by_cases hp : 0 < f.atm o s
    · have := v5 o s (by grind); grind
    · simp [BS.zero]; grind

theorem whole_frame_zero_atomic (o s : Nat) (f : BS) (h : BS.valid (BS.join (wholeAtomic o s) f)) :
    f = BS.zero := by
  obtain ⟨_, _, _, v4, v5, v6⟩ := h
  simp only [BS.join, wholeAtomic] at v4 v5 v6
  have := f.rd0; have := f.wr0
  have z5 := v5 o s (by simp; have := f.atm0 o s; grind)
  apply BS.ext'
  · simp [BS.zero]; grind
  · simp [BS.zero]; grind
  · funext o' s'
    have := f.atm0 o' s'
    by_cases hp : 0 < f.atm o' s'
    · have e := v6 o s o' s' (by simp; have := f.atm0 o s; grind) (by split <;> grind)
      obtain ⟨rfl, rfl⟩ := e
      have := v4 o s; simp at this; grind
    · simp [BS.zero]; grind

theorem join_zero (p : BS) : BS.join p BS.zero = p := Charter.unit p

theorem wholePlain_valid : BS.valid wholePlain := by
  refine ⟨by show (0:Rat) ≤ 1; decide, by show (1:Rat) ≤ 1; decide, fun _ => rfl,
    fun _ _ => by show (0:Rat) ≤ 1; decide, fun _ _ h => ?_, fun _ _ _ _ h => ?_⟩ <;>
  exact absurd h (by show ¬ (0:Rat) < 0; decide)

theorem wholeAtomic_valid (o s : Nat) : BS.valid (wholeAtomic o s) := by
  refine ⟨by show (0:Rat) ≤ 1; decide, by show (0:Rat) ≤ 1; decide,
    fun h => absurd h (by show ¬ (0:Rat) < 0; decide), fun o' s' => ?_,
    fun _ _ _ => ⟨rfl, rfl⟩, fun o1 s1 o2 s2 h1 h2 => ?_⟩
  · show (if o' = o ∧ s' = s then (1:Rat) else 0) ≤ 1
    split <;> decide
  · change 0 < (if o1 = o ∧ s1 = s then (1:Rat) else 0) at h1
    change 0 < (if o2 = o ∧ s2 = s then (1:Rat) else 0) at h2
    split at h1 <;> split at h2
    · rename_i e1 e2; exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
    all_goals exact absurd ‹(0:Rat) < 0› (by decide)

/-- Switching a byte range between plain and atomic is an Exchange: with
the whole Stake in hand, whatever else is held is nothing, so the swap is
valid in every frame where the original was. -/
theorem mode_switch (o s : Nat) (f : BS) :
    BS.valid (BS.join wholePlain f) ↔ BS.valid (BS.join (wholeAtomic o s) f) := by
  constructor
  · intro h
    rw [whole_frame_zero_plain f h, join_zero]; exact wholeAtomic_valid o s
  · intro h
    rw [whole_frame_zero_atomic o s f h, join_zero]; exact wholePlain_valid

/-! ### Message passing

Thread 0 writes `data` (block 0) then stores `flag` (block 1); thread 1
loads `flag` then reads `data`. The Stake is a count of the `data` byte's
whole ownership (`Excl`): the flag store deposits it, the flag load
withdraws it. -/

/-- Whole ownership of one location, counted: valid when at most 1. -/
abbrev Excl := Nat

instance : Charter Excl where
  join a b := a + b
  valid x := x ≤ 1
  empty := 0
  comm := Nat.add_comm
  assoc := Nat.add_assoc
  unit := Nat.add_zero
  valid_part a b h := Nat.le_trans (Nat.le_add_right a b) h
  valid_empty := by show (0:Nat) ≤ 1; omega

/-- `data` (block 0) needs the whole Stake; `flag` (block 1) is free to
    access atomically at its one range. -/
def mpPerm : Perm Excl where
  perm x a := (a.blk = 0 → x = 1) ∧ (a.blk ≠ 0 → a.atomic = true ∧ a.off = 0 ∧ a.size = 1)
  separate x y a b v pa pb := by
    rintro ⟨⟨hblk, _⟩, _, hnot⟩
    have v' : x + y ≤ 1 := v
    by_cases h0 : a.blk = 0
    · have hx : (x : Nat) = 1 := pa.1 h0
      have hy : (y : Nat) = 1 := pb.1 (hblk ▸ h0)
      have v'' : (x : Nat) + y ≤ 1 := v'
      rw [hx, hy] at v''
      exact absurd v'' (by decide)
    · obtain ⟨aa, ao, as⟩ := pa.2 h0
      obtain ⟨ba, bo, bs⟩ := pb.2 (hblk ▸ h0)
      exact hnot ⟨aa, ba, hblk, ao.trans bo.symm, as.trans bs.symm⟩

/-- The execution, with `rel` saying whether the flag store/load pair
    synchronizes (release/acquire) or not (relaxed). -/
def mpExec (rel : Bool) : Exec where
  nt := 2
  len _ := 2
  N := 4
  th e := e / 2
  ix e := e % 2
  id t j := 2 * t + j
  acc e :=
    if e = 0 then some ⟨0, 0, 1, true, false⟩        -- data := 42
    else if e = 1 then some ⟨1, 0, 1, true, true⟩    -- flag.store(1)
    else if e = 2 then some ⟨1, 0, 1, false, true⟩   -- flag.load()
    else if e = 3 then some ⟨0, 0, 1, false, false⟩  -- read data
    else none
  sw e e' := rel = true ∧ e = 1 ∧ e' = 2
  rank e := e

theorem mpExec_ok (rel : Bool) : (mpExec rel).ok where
  th_lt e h := by simp [mpExec] at *; omega
  ix_lt e h := by simp [mpExec]; omega
  id_lt t j ht hj := by simp [mpExec] at *; omega
  th_id t j ht hj := by simp [mpExec] at *; omega
  ix_id t j ht hj := by simp [mpExec] at *; omega
  id_th e h := by simp [mpExec] at *; omega
  rank_po e e' _ _ h := by simp [mpExec, Exec.po] at *; omega
  rank_sw e e' h := by simp [mpExec] at h; simp [mpExec]; omega

def mpFlow : Flow Excl where
  init t := if t = 0 then 1 else 0
  post e := if e = 1 then 0 else 1
  M := 4
  dep e := if e = 1 then 1 else 0
  wd e := if e = 2 then [1] else []

/-- With release/acquire, the Stake flow exists, so by `drf` the program
    is race-free. -/
theorem mp_flow_ok : mpFlow.ok (mpExec true) mpPerm where
  pers_idem _ := Charter.unit _
  pers_core _ := Charter.unit_left _
  cp_hb _ _ _ h := by simp [mpFlow] at h
  cp_lt _ _ _ h := by simp [mpFlow] at h
  wd_lt e w _ hw := by
    simp only [mpFlow] at hw
    split at hw <;> simp at hw; subst hw; decide
  wd_nodup e := by
    show (if e = 2 then [1] else []).Nodup
    split <;> simp
  wd_hb e w _ hw := by
    simp only [mpFlow] at hw
    split at hw
    · simp at hw; subst hw; rename_i h; subst h
      exact Relation.TransGen.single ⟨by decide, by decide, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · simp at hw
  wd_once e e' w _ _ h h' := by
    simp only [mpFlow] at h h'
    split at h <;> split at h' <;> simp_all
  exch e he f hv := by
    have he' : e < 4 := he
    have hv' : _ := hv
    rw [Flow.out_id rfl (show e < 4 by omega)]
    simp only [Charter.join, Charter.valid, Flow.pre, mpFlow, mpExec, big] at hv' ⊢
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;>
      simp_all [Charter.empty]
  init_valid := (by decide : (1:Nat) + ((0:Nat) + 0) ≤ 1)
  permits e a he ha := by
    have he' : e < 4 := he
    simp only [mpExec] at ha
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;>
      simp at ha <;> subst ha <;> simp [mpPerm, Flow.pre, mpFlow, mpExec]

/-- Without synchronization, happens-before stays inside a thread. -/
theorem relaxed_hb_same_thread {e e' : Nat} (h : (mpExec false).hb e e') :
    (mpExec false).th e = (mpExec false).th e' := by
  induction h with
  | single h =>
    obtain ⟨_, _, h | h⟩ := h
    · exact h.1
    · simp [mpExec] at h
  | tail _ h ih =>
    obtain ⟨_, _, h | h⟩ := h
    · exact ih.trans h.1
    · simp [mpExec] at h

/-- With a relaxed flag, NO Stake flow exists, for ANY Charter and any
    permission rule that lets a holder write `data` and another read it:
    `drf` would make the write and the read hb-ordered, and they are not.
    So the language rejects relaxed message passing; no axiom says so. -/
theorem mp_relaxed_unprovable {R : Type} [Charter R] (P : Perm R) (Φ : Flow R) :
    ¬ Φ.ok (mpExec false) P := by
  intro hΦ
  have hc := drf (mpExec false) (mpExec_ok false) P Φ hΦ 0 3 (by decide) (by decide)
    (by decide) _ _ rfl rfl
    (fun h => absurd (relaxed_hb_same_thread h) (by decide))
    (fun h => absurd (relaxed_hb_same_thread h) (by decide))
  exact hc ⟨⟨rfl, 0, by decide, by decide, by decide, by decide⟩, Or.inl rfl, by simp⟩

/-! ### RMW atomicity gives once-only withdrawal

In RC11, an RMW reads from the write immediately before it in modification
order. So two RMWs never read from the same write, and a protocol that lets
only RMWs withdraw (a lock's CAS, a counter's fetch_add) satisfies
`wd_once`. -/

theorem rmw_once (mo rf : Nat → Nat → Prop) (rmw : Nat → Prop)
    (mo_total : ∀ a b, rmw a → rmw b → a ≠ b → mo a b ∨ mo b a)
    (atomic : ∀ w e, rmw e → rf w e → mo w e ∧ ¬ ∃ w', mo w w' ∧ mo w' e)
    (w e e' : Nat) (he : rmw e) (he' : rmw e') (h : rf w e) (h' : rf w e') : e = e' := by
  by_cases ne : e = e'
  · exact ne
  · exfalso
    rcases mo_total e e' he he' ne with m | m
    · exact (atomic w e' he' h').2 ⟨e, (atomic w e he h).1, m⟩
    · exact (atomic w e he h).2 ⟨e', (atomic w e' he' h').1, m⟩

/-- So a flow whose withdrawals are made only by RMWs, each from the write
    it reads, withdraws each message at most once. -/
theorem wd_once_of_rmw {R : Type} [Charter R] (X : Exec) (Φ : Flow R) (mo rf : Nat → Nat → Prop)
    (rmw : Nat → Prop)
    (mo_total : ∀ a b, rmw a → rmw b → a ≠ b → mo a b ∨ mo b a)
    (atomic : ∀ w e, rmw e → rf w e → mo w e ∧ ¬ ∃ w', mo w w' ∧ mo w' e)
    (only_rmw : ∀ e w, w ∈ Φ.wd e → rmw e ∧ rf w e) :
    ∀ e e' w, e < X.N → e' < X.N → w ∈ Φ.wd e → w ∈ Φ.wd e' → e = e' := by
  intro e e' w _ _ h h'
  obtain ⟨r1, f1⟩ := only_rmw e w h
  obtain ⟨r2, f2⟩ := only_rmw e' w h'
  exact rmw_once mo rf rmw mo_total atomic w e e' r1 r2 f1 f2

end Storage.Graph
