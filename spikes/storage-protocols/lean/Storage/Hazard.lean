/-
Hazard pointers, under weak memory with seq_cst fences.

Thread 0 is the reclaimer; threads 1.. are readers. One node `n`
(address 1, data cell in block 1) is published in `head`.

  reader t (loops):  hz[t] := n;  fence(sc);  v := head;
                     if v = n { read n.data };  hz[t] := null
  reclaimer:         write n.data;  head := n;  head := null (unlink);
                     loop { fence(sc); scan hz[1..]; if no slot holds n { free n; stop } }

All atomic stores are release and all atomic loads acquire. Freeing is a
plain write of `n.data`.

What we assume about executions (`HPGraph`), all standard RC11 facts:
reads-from (a load returns the value of a same-cell store, or the initial
0), release/acquire synchronization, modification order agreeing with
program order for one thread's stores, a total order on seq_cst fences,
and the seq_cst fence rule: if store W precedes fence F1 in program
order, F1 is before F2 in the fence order, and F2 precedes load R of the
same cell, then R reads W or a store after W (RC11's psc acyclicity).

The node's ownership is split into one piece per event number. The
publishing store deposits every piece as its own addressed message,
whatever happens later. A load that validates takes its piece and the
reader returns it at its next hazard store; the reclaimer's step before
its free takes every returned piece and every piece no load took. That
step needs each returned piece to happen before it: `fence_lemma`, whose
one cross-thread step is the generic `FenceLog.dekker`; the rest is about
one thread (`reader_side`, `hazard_cert`).

Results: `hp_drf` (no data race in any execution) and `hp_read_before_free`
(every validated read of the node happens before its free: no use after
free).
-/
import Storage.FenceLog

namespace Storage.Hazard
open Charter Classical Storage.Graph

/-! ### The Charter: counts per piece (piece `r` is lent to validating load `r`) -/

@[ext] structure Pc where
  f : Nat → Nat

instance : Charter Pc where
  join a b := ⟨fun i => a.f i + b.f i⟩
  valid a := ∀ i, a.f i ≤ 1
  empty := ⟨fun _ => 0⟩
  comm a b := by ext i; exact Nat.add_comm _ _
  assoc a b c := by ext i; exact Nat.add_assoc _ _ _
  unit a := by ext i; rfl
  valid_part a b h i := Nat.le_trans (Nat.le_add_right _ _) (h i)
  valid_empty _ := Nat.zero_le _

@[simp] theorem join_f (a b : Pc) (i : Nat) : (join a b).f i = a.f i + b.f i := rfl
@[simp] theorem empty_f (i : Nat) : (empty : Pc).f i = 0 := rfl
theorem valid_iff (a : Pc) : valid a ↔ ∀ i, a.f i ≤ 1 := Iff.rfl

theorem big_f {α : Type} (l : List α) (g : α → Pc) (i : Nat) :
    (big l g).f i = (l.map (fun a => (g a).f i)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [big_cons, ih]

theorem sum_zero_of {α : Type} (l : List α) (g : α → Nat) (h : ∀ a ∈ l, g a = 0) :
    (l.map g).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-- In a list without repeats, terms bounded by an indicator of one
    element sum to at most that element's bound. -/
theorem sum_le_single {α : Type} [DecidableEq α] (l : List α) (nd : l.Nodup) (g : α → Nat) (a : α)
    (x : Nat) (h : ∀ b ∈ l, g b ≤ if b = a then x else 0) : (l.map g).sum ≤ x := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    have nbl := (List.nodup_cons.mp nd).1
    by_cases hb : b = a
    · subst hb
      have : (l.map g).sum = 0 := sum_zero_of l g (fun c hc => by
        have := h c (by simp [hc]); rw [if_neg (fun e : c = b => nbl (by rw [← e]; exact hc))] at this; omega)
      have := h b (by simp); simp at this; omega
    · have h1 := h b (by simp); rw [if_neg hb] at h1
      have := ih (List.nodup_cons.mp nd).2 (fun c hc => h c (by simp [hc])); omega

theorem le_sum_mem {α : Type} (l : List α) (g : α → Nat) {a : α} (ha : a ∈ l) :
    g a ≤ (l.map g).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst h; omega
    · have := ih h; omega

/-! ### The program -/

inductive St
  | rP | rF | rL | rR | rC
  | b0 | b1 | b2 | b3 | b4 (j : Nat) (seen : Bool) | b5 | b6
  deriving DecidableEq

def start (t : Nat) : St := if t = 0 then .b0 else .rP

def next (nt : Nat) : St → Nat → St
  | .rP, _ => .rF
  | .rF, _ => .rL
  | .rL, v => if v = 1 then .rR else .rC
  | .rR, _ => .rC
  | .rC, _ => .rP
  | .b0, _ => .b1
  | .b1, _ => .b2
  | .b2, _ => .b3
  | .b3, _ => if 1 < nt then .b4 1 false else .b5
  | .b4 j s, v =>
    if j + 1 < nt then .b4 (j + 1) (s || decide (v = 1))
    else if (s || decide (v = 1)) then .b3 else .b5
  | .b5, _ => .b6
  | .b6, _ => .b6

def hzA (t : Nat) (w : Bool) : Access := ⟨0, t + 1, 1, w, true⟩
def headA (w : Bool) : Access := ⟨0, 0, 1, w, true⟩
def dataA (w : Bool) : Access := ⟨1, 0, 1, w, false⟩

def accOf (t : Nat) : St → Option Access
  | .rP => some (hzA t true)
  | .rF => none
  | .rL => some (headA false)
  | .rR => some (dataA false)
  | .rC => some (hzA t true)
  | .b0 => some (dataA true)
  | .b1 => some (headA true)
  | .b2 => some (headA true)
  | .b3 => none
  | .b4 j _ => some (hzA j false)
  | .b5 => some (dataA true)
  | .b6 => none

/-- The value an atomic store writes (the node's address is 1). -/
def wvOf : St → Nat
  | .rP => 1
  | .b1 => 1
  | _ => 0

def isFence : St → Bool
  | .rF => true
  | .b3 => true
  | _ => false

def isR : St → Bool
  | .rP | .rF | .rL | .rR | .rC => true
  | _ => false

section
variable (X : Exec) (val : Nat → Nat)

def ctl (t : Nat) : Nat → St
  | 0 => start t
  | j + 1 => next X.nt (ctl t j) (val (X.id t j))

def stAt (e : Nat) : St := ctl X val (X.th e) (X.ix e)

/-- The facts every RC11 execution graph of the program satisfies. -/
structure HPGraph (rf : Nat → Option Nat) (mo sc : Nat → Nat → Prop) : Prop where
  hX : X.ok
  acc : ∀ e, e < X.N → X.acc e = accOf (X.th e) (stAt X val e)
  rf_load : ∀ e a, e < X.N → X.acc e = some a → a.atomic = true → a.write = false →
    (rf e = none ∧ val e = 0) ∨
    ∃ w b, rf e = some w ∧ w < X.N ∧ X.acc w = some b ∧ b.write = true ∧ b.atomic = true ∧
      b.blk = a.blk ∧ b.off = a.off ∧ val e = wvOf (stAt X val w)
  sw : ∀ e w, e < X.N → rf e = some w → X.sw w e
  mo_asym : ∀ a b, mo a b → ¬ mo b a
  mo_po : ∀ a b x y, a < X.N → b < X.N → X.acc a = some x → X.acc b = some y →
    x.write = true → y.write = true → x.atomic = true → y.atomic = true →
    x.blk = y.blk → x.off = y.off → X.po a b → mo a b
  sc_total : ∀ f g, f < X.N → g < X.N → isFence (stAt X val f) = true →
    isFence (stAt X val g) = true → f ≠ g → sc f g ∨ sc g f
  fence : ∀ w f g r x y, w < X.N → f < X.N → g < X.N → r < X.N →
    X.acc w = some x → x.write = true → x.atomic = true →
    X.acc r = some y → y.write = false → y.atomic = true → x.blk = y.blk → x.off = y.off →
    isFence (stAt X val f) = true → isFence (stAt X val g) = true →
    X.po w f → sc f g → X.po g r → ∃ w', rf r = some w' ∧ (w' = w ∨ mo w w')
end

/-! ### The Stake flow's ingredients -/

section Defs
variable (X : Exec) (val : Nat → Nat)

/-- A validating load: a reader's load of `head` that returned `n`. -/
def V (r : Nat) : Prop := r < X.N ∧ X.th r ≠ 0 ∧ stAt X val r = .rL ∧ val r = 1

/-- The hazard reset two steps after a load, and the load two steps before a reset. -/
def Cof (r : Nat) : Nat := X.id (X.th r) (X.ix r + 2)
def Lof (c : Nat) : Nat := X.id (X.th c) (X.ix c - 2)

/-- A hazard reset right after a read of the node: it returns a piece. -/
def Cret (c : Nat) : Prop :=
  c < X.N ∧ X.th c ≠ 0 ∧ stAt X val c = .rC ∧ 1 ≤ X.ix c ∧
    stAt X val (X.id (X.th c) (X.ix c - 1)) = .rR

/-- The reclaimer's step right before its free. -/
def isW (e : Nat) : Prop :=
  e < X.N ∧ X.th e = 0 ∧ X.ix e + 1 < X.len 0 ∧ ctl X val 0 (X.ix e + 1) = .b5

/-- The reclaimer has collected every piece (it is at or past the step before its free). -/
def done (e : Nat) : Prop := ∃ k, k ≤ X.ix e + 1 ∧ k < X.len 0 ∧ ctl X val 0 k = .b5
end Defs

def piece (r : Nat) : Pc := ⟨fun i => if i = r then 1 else 0⟩
def full : Pc := ⟨fun _ => 1⟩

section Defs2
variable (X : Exec) (val : Nat → Nat)

/-- The publishing store exists. -/
def hasB1 : Prop := 0 < X.nt ∧ 1 < X.len 0

/-- The publishing store hands out one piece per possible key (every
    event number), whatever happens later: the deposit does not depend on
    which loads will validate. -/
def stat (i : Nat) : Nat := if i < X.N then 1 else 0
def rest : Pc := ⟨fun i => 1 - stat X i⟩

/-- Where piece `i` reaches the reclaimer's step before its free: through
    the validating load's reset, or straight from the publishing store. -/
noncomputable def wTarget (i : Nat) : Nat := if V X val i then Cof X i else X.N + i

/-- What the reclaimer's step before its free withdraws: every returned
    piece, and every piece of the publishing store whose load did not
    validate. -/
def wW (m : Nat) : Prop := if m < X.N then Cret X val m else ¬ V X val (m - X.N)
noncomputable def Cdep (c : Nat) : Pc := if Cret X val c then piece (Lof X c) else empty

/-- The Stake flow. Messages `0..N-1` are the events' own (a hazard reset
    returns its piece); message `N + r` is piece `r` of the publishing
    store, deposited for every `r` whatever happens later. A load that
    validates withdraws its piece; the reclaimer's step before its free
    withdraws every returned piece and every piece no load took. -/
noncomputable def hpFlow : Flow Pc where
  init t := if t = 0 then full else empty
  post e := if X.th e = 0 then (if X.ix e = 0 ∨ done X val e then full else rest X)
    else if stAt X val e = .rL ∧ val e = 1 then piece e
    else if stAt X val e = .rR then piece (X.id (X.th e) (X.ix e - 1)) else empty
  M := X.N + X.N
  msrc m := if m < X.N then m else X.id 0 1
  dep m := if m < X.N then Cdep X val m else if hasB1 X then piece (m - X.N) else empty
  wd e := if V X val e then [X.N + e]
    else if isW X val e then (List.range (X.N + X.N)).filter (fun m => decide (wW X val m)) else []

/-- Data accesses need a piece to read and every piece to write; atomics are free. -/
def hpPerm : Perm Pc where
  perm x a := a.size = 1 ∧
    (if a.atomic then a.blk = 0 else
      (a.blk = 1 ∧ a.off = 0 ∧ (if a.write then ∀ i, 1 ≤ x.f i else ∃ i, 1 ≤ x.f i)))
  separate x y a b hv pa pb hc := by
    obtain ⟨ov, wr, nat⟩ := hc
    obtain ⟨sa, pa⟩ := pa
    obtain ⟨sb, pb⟩ := pb
    obtain ⟨hblk, k, k1, k2, k3, k4⟩ := ov
    by_cases ha : a.atomic = true <;> by_cases hb : b.atomic = true <;>
      simp only [ha, hb, ite_true, ite_false, Bool.false_eq_true] at pa pb
    · exact nat ⟨ha, hb, hblk, by omega, by omega⟩
    · omega
    · omega
    · obtain ⟨_, _, pa⟩ := pa
      obtain ⟨_, _, pb⟩ := pb
      have hv' := hv
      rcases wr with w | w
      · rw [w] at pa; simp only [ite_true] at pa
        have : ∃ i, 1 ≤ y.f i := by
          by_cases wb : b.write = true
          · rw [wb] at pb; exact ⟨0, pb 0⟩
          · simp only [wb, ite_false, Bool.false_eq_true] at pb; exact pb
        obtain ⟨i, hi⟩ := this
        have := hv' i; simp at this; have := pa i; omega
      · rw [w] at pb; simp only [ite_true] at pb
        have : ∃ i, 1 ≤ x.f i := by
          by_cases wa : a.write = true
          · rw [wa] at pa; exact ⟨0, pa 0⟩
          · simp only [wa, ite_false, Bool.false_eq_true] at pa; exact pa
        obtain ⟨i, hi⟩ := this
        have := hv' i; simp at this; have := pb i; omega
end Defs2

/-! ### The control flow -/

theorem next_R (nt v : Nat) (s : St) (h : isR s = true) : isR (next nt s v) = true := by
  cases s <;> simp only [isR] at h <;> simp only [next] <;> (repeat' split) <;> first | rfl | exact absurd h (by decide)

theorem next_B (nt v : Nat) (s : St) (h : isR s = false) : isR (next nt s v) = false := by
  cases s <;> simp only [isR] at h <;> simp only [next] <;> (repeat' split) <;> first | rfl | exact absurd h (by decide)

theorem inv_rP {nt v : Nat} {s : St} (h : next nt s v = .rP) : s = .rC := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_rF {nt v : Nat} {s : St} (h : next nt s v = .rF) : s = .rP := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_rL {nt v : Nat} {s : St} (h : next nt s v = .rL) : s = .rF := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_rR {nt v : Nat} {s : St} (h : next nt s v = .rR) : s = .rL ∧ v = 1 := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_rC {nt v : Nat} {s : St} (h : next nt s v = .rC) : s = .rR ∨ (s = .rL ∧ v ≠ 1) := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_b0 {nt v : Nat} {s : St} (h : next nt s v = .b0) : False := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_b1 {nt v : Nat} {s : St} (h : next nt s v = .b1) : s = .b0 := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_b2 {nt v : Nat} {s : St} (h : next nt s v = .b2) : s = .b1 := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_b3 {nt v : Nat} {s : St} (h : next nt s v = .b3) :
    s = .b2 ∨ ∃ j sn, s = .b4 j sn ∧ ¬ j + 1 < nt := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_b4 {nt v j' : Nat} {sn' : Bool} {s : St} (h : next nt s v = .b4 j' sn') :
    (s = .b3 ∧ 1 < nt ∧ j' = 1 ∧ sn' = false) ∨
    ∃ j sn, s = .b4 j sn ∧ j + 1 < nt ∧ j' = j + 1 ∧ sn' = (sn || decide (v = 1)) := by
  cases s with
  | b4 j sn =>
    simp only [next] at h
    split at h
    · injection h with h1 h2
      exact Or.inr ⟨j, sn, rfl, by omega, h1.symm, h2.symm⟩
    · split at h <;> cases h
  | _ => simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_b5 {nt v : Nat} {s : St} (h : next nt s v = .b5) :
    (s = .b3 ∧ ¬ 1 < nt) ∨
    ∃ j sn, s = .b4 j sn ∧ ¬ j + 1 < nt ∧ sn = false ∧ v ≠ 1 := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all

section Ctl
variable {X : Exec} {val : Nat → Nat}

theorem ctl_succ (t k : Nat) : ctl X val t (k + 1) = next X.nt (ctl X val t k) (val (X.id t k)) := rfl

theorem ctl_R {t : Nat} (ht : t ≠ 0) : ∀ k, isR (ctl X val t k) = true := by
  intro k
  induction k with
  | zero => simp [ctl, start, ht, isR]
  | succ k ih => rw [ctl_succ]; exact next_R _ _ _ ih

theorem ctl_B : ∀ k, isR (ctl X val 0 k) = false := by
  intro k
  induction k with
  | zero => simp [ctl, start, isR]
  | succ k ih => rw [ctl_succ]; exact next_B _ _ _ ih

theorem ctl0_0 : ctl X val 0 0 = .b0 := by simp [ctl, start]

theorem ctl0_b1 {k : Nat} (h : ctl X val 0 k = .b1) : k = 1 := by
  rcases k with _ | _ | k
  · simp [ctl0_0] at h
  · rfl
  · rw [ctl_succ] at h; have := inv_b1 h; rw [ctl_succ] at this; exact (inv_b0 this).elim

theorem ctl0_b2 {k : Nat} (h : ctl X val 0 k = .b2) : k = 2 := by
  rcases k with _ | k
  · simp [ctl0_0] at h
  · rw [ctl_succ] at h; have := ctl0_b1 (inv_b2 h); omega

/-- Where the reclaimer's loop states can occur. -/
theorem ctl0_late : ∀ k, (ctl X val 0 k = .b3 → 3 ≤ k) ∧
    (∀ j sn, ctl X val 0 k = .b4 j sn → 4 ≤ k ∧ 1 ≤ j ∧ j < X.nt) ∧
    (ctl X val 0 k = .b5 → 4 ≤ k) := by
  intro k
  induction k with
  | zero => simp [ctl0_0]
  | succ k ih =>
    obtain ⟨i3, i4, _⟩ := ih
    rw [ctl_succ]
    refine ⟨fun h => ?_, fun j sn h => ?_, fun h => ?_⟩
    · rcases inv_b3 h with e | ⟨j, sn, e, _⟩
      · have := ctl0_b2 e; omega
      · have := (i4 j sn e).1; omega
    · rcases inv_b4 h with ⟨e, h1, hj, _⟩ | ⟨j0, sn0, e, h1, hj, _⟩
      · have := i3 e; omega
      · have := i4 j0 sn0 e; omega
    · rcases inv_b5 h with ⟨e, _⟩ | ⟨j0, sn0, e, _⟩
      · have := i3 e; omega
      · have := (i4 j0 sn0 e).1; omega

theorem ctl0_b4 {k j : Nat} {sn : Bool} (h : ctl X val 0 k = .b4 j sn) : 4 ≤ k ∧ 1 ≤ j ∧ j < X.nt :=
  (ctl0_late k).2.1 j sn h

/-- A scan load with nothing seen so far sits `j` steps after a fence, and
    every earlier load of its round read a value other than `n`. -/
theorem round_back : ∀ j k, 1 ≤ j → ctl X val 0 k = .b4 j false →
    j ≤ k ∧ ctl X val 0 (k - j) = .b3 ∧
    ∀ i, 1 ≤ i → i < j → ctl X val 0 (k - j + i) = .b4 i false ∧ val (X.id 0 (k - j + i)) ≠ 1 := by
  intro j
  induction j with
  | zero => intro _ _ h; omega
  | succ j ih =>
    intro k _ h
    have k4 := (ctl0_b4 h).1
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [ctl_succ] at h
    rcases inv_b4 h with ⟨e, _, hj, _⟩ | ⟨j0, sn0, e, _, hj, hsn⟩
    · have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨by omega, by simpa using e, fun i h1 h2 => by omega⟩
    · have hj0 : j0 = j := by omega
      subst hj0
      have hs : sn0 = false ∧ val (X.id 0 k') ≠ 1 := by
        cases sn0
        · simp only [Bool.false_or] at hsn
          exact ⟨rfl, fun hv => by simp [hv] at hsn⟩
        · simp at hsn
      have j1 := (ctl0_b4 e).2.1
      obtain ⟨_, hb, hall⟩ := ih k' j1 (by rw [e, hs.1])
      refine ⟨by omega, by rw [show k' + 1 - (j0 + 1) = k' - j0 by omega]; exact hb, fun i i1 i2 => ?_⟩
      rw [show k' + 1 - (j0 + 1) = k' - j0 by omega]
      by_cases hi : i = j0
      · subst hi
        rw [show k' - i + i = k' by omega, e, hs.1]; exact ⟨rfl, hs.2⟩
      · exact hall i i1 (by omega)

/-- A free sits right after a whole round of scans that saw no slot holding `n`. -/
theorem free_round (hn : 1 ≤ X.nt) {k : Nat} (h : ctl X val 0 k = .b5) :
    X.nt ≤ k ∧ ctl X val 0 (k - X.nt) = .b3 ∧
    ∀ i, 1 ≤ i → i < X.nt → ctl X val 0 (k - X.nt + i) = .b4 i false ∧
      val (X.id 0 (k - X.nt + i)) ≠ 1 := by
  have k4 := (ctl0_late k).2.2 h
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [ctl_succ] at h
  rcases inv_b5 h with ⟨e, h1⟩ | ⟨j, sn, e, h1, hs, hv⟩
  · have hn1 : X.nt = 1 := by omega
    rw [hn1]; exact ⟨by omega, by simpa using e, fun i _ _ => by omega⟩
  · have j1 := (ctl0_b4 e).2
    have hjn : j = X.nt - 1 := by omega
    subst hs
    obtain ⟨_, hb, hall⟩ := round_back (X := X) (val := val) j k' j1.1 e
    refine ⟨by omega, by rw [show k' + 1 - X.nt = k' - j by omega]; exact hb, fun i i1 i2 => ?_⟩
    rw [show k' + 1 - X.nt = k' - j by omega]
    by_cases hi : i = j
    · subst hi; rw [show k' - i + i = k' by omega, e]; exact ⟨rfl, hv⟩
    · exact hall i i1 (by omega)

theorem r_back_L {t k : Nat} (ht : t ≠ 0) (h : ctl X val t k = .rL) :
    2 ≤ k ∧ ctl X val t (k - 1) = .rF ∧ ctl X val t (k - 2) = .rP := by
  rcases k with _ | _ | k
  · simp [ctl, start, ht] at h
  · rw [ctl_succ] at h; have := inv_rL h; simp [ctl, start, ht] at this
  · rw [ctl_succ] at h
    have h1 := inv_rL h
    rw [ctl_succ] at h1
    have h2 := inv_rF h1
    refine ⟨by omega, ?_, ?_⟩
    · show ctl X val t (k + 1) = .rF; rw [ctl_succ]; exact h1
    · show ctl X val t k = .rP; exact h2

theorem r_back_R {t k : Nat} (h : ctl X val t k = .rR) (ht : t ≠ 0) :
    1 ≤ k ∧ ctl X val t (k - 1) = .rL ∧ val (X.id t (k - 1)) = 1 := by
  rcases k with _ | k
  · simp [ctl, start, ht] at h
  · rw [ctl_succ] at h
    exact ⟨by omega, (inv_rR h).1, (inv_rR h).2⟩

theorem r_back_C {t k : Nat} (ht : t ≠ 0) (h : ctl X val t k = .rC) :
    1 ≤ k ∧ (ctl X val t (k - 1) = .rR ∨ (ctl X val t (k - 1) = .rL ∧ val (X.id t (k - 1)) ≠ 1)) := by
  rcases k with _ | k
  · simp [ctl, start, ht] at h
  · rw [ctl_succ] at h
    exact ⟨by omega, inv_rC h⟩

end Ctl


/-! ### Events, accesses and sources -/

section Facts
variable {X : Exec} {val : Nat → Nat} {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop}

theorem stAt_id (hX : X.ok) {t j : Nat} (ht : t < X.nt) (hj : j < X.len t) :
    stAt X val (X.id t j) = ctl X val t j := by
  unfold stAt; rw [hX.th_id t j ht hj, hX.ix_id t j ht hj]

theorem hb_po (hX : X.ok) {t i j : Nat} (ht : t < X.nt) (hj : j < X.len t) (hij : i < j) :
    X.hb (X.id t i) (X.id t j) := Relation.TransGen.single (po_of_lt hX ht hj hij)

theorem hb_po_le (hX : X.ok) {t i j : Nat} (ht : t < X.nt) (hj : j < X.len t) (hij : i ≤ j)
    {a : Nat} (h : X.hb a (X.id t i)) : X.hb a (X.id t j) := by
  rcases Nat.lt_or_eq_of_le hij with h' | h'
  · exact Relation.TransGen.trans h (hb_po hX ht hj h')
  · rw [← h']; exact h

theorem po_id (hX : X.ok) {t i j : Nat} (ht : t < X.nt) (hi : i < X.len t) (hj : j < X.len t)
    (hij : i < j) : X.po (X.id t i) (X.id t j) := by
  refine ⟨?_, ?_⟩
  · rw [hX.th_id t i ht hi, hX.th_id t j ht hj]
  · rw [hX.ix_id t i ht hi, hX.ix_id t j ht hj]; exact hij

/-- Every atomic store is a hazard store of a reader or a `head` store of the reclaimer. -/
theorem store_cases (G : HPGraph X val rf mo sc) {w : Nat} {b : Access} (wN : w < X.N)
    (hb : X.acc w = some b) (hw : b.write = true) (ha : b.atomic = true) :
    (X.th w ≠ 0 ∧ (stAt X val w = .rP ∨ stAt X val w = .rC) ∧ b.blk = 0 ∧ b.off = X.th w + 1) ∨
    (X.th w = 0 ∧ (stAt X val w = .b1 ∨ stAt X val w = .b2) ∧ b.blk = 0 ∧ b.off = 0) := by
  rw [G.acc w wN] at hb
  by_cases ht : X.th w = 0
  · have hB : isR (stAt X val w) = false := by unfold stAt; rw [ht]; exact ctl_B _
    generalize stAt X val w = s at hB hb ⊢
    cases s <;> simp [isR, accOf, hzA, headA, dataA] at hB hb <;> subst hb <;> simp_all
  · have hR : isR (stAt X val w) = true := ctl_R ht _
    generalize stAt X val w = s at hR hb ⊢
    cases s <;> simp [isR, accOf, hzA, headA, dataA] at hR hb <;> subst hb <;> simp_all

/-- A load of `head` that returns `n` reads the publishing store. -/
theorem vsrc (G : HPGraph X val rf mo sc) {r : Nat} (hr : V X val r) :
    rf r = some (X.id 0 1) ∧ 1 < X.len 0 ∧ X.id 0 1 < X.N := by
  obtain ⟨rN, rth, rst, rv⟩ := hr
  have hacc : X.acc r = some (headA false) := by rw [G.acc r rN]; unfold stAt; unfold stAt at rst; rw [rst]; rfl
  rcases G.rf_load r _ rN hacc rfl rfl with ⟨_, h0⟩ | ⟨w, b, hrf, wN, hb, bw, ba, bblk, boff, hv⟩
  · rw [rv] at h0; cases h0
  · have hX := G.hX
    rcases store_cases G wN hb bw ba with ⟨_, hs, _, ho⟩ | ⟨ht, hs, _, _⟩
    · simp [headA] at boff; omega
    · rcases hs with hs | hs
      · have hk : X.ix w = 1 := by
          unfold stAt at hs; rw [ht] at hs; exact ctl0_b1 hs
        have hid : X.id 0 1 = w := by rw [← ht, ← hk]; exact hX.id_th w wN
        have hl := hX.ix_lt w wN
        rw [ht, hk] at hl
        exact ⟨by rw [hrf, hid], hl, by rw [hid]; exact wN⟩
      · rw [rv, hs] at hv; cases hv

/-- A returned hazard (a `rC` right after a read of the node) comes from a validating load. -/
theorem cret_v (G : HPGraph X val rf mo sc) {c : Nat} (hc : Cret X val c) :
    V X val (Lof X c) ∧ Cof X (Lof X c) = c ∧ 2 ≤ X.ix c := by
  have hX := G.hX
  obtain ⟨cN, cth, cst, c1, cR⟩ := hc
  have ht := hX.th_lt c cN
  have hl := hX.ix_lt c cN
  have cR' : ctl X val (X.th c) (X.ix c - 1) = .rR := by
    rw [← stAt_id hX ht (by omega)]; exact cR
  obtain ⟨k1, cL, cv⟩ := r_back_R cR' cth
  have k2 : 2 ≤ X.ix c := by omega
  have e2 : X.ix c - 1 - 1 = X.ix c - 2 := by omega
  rw [e2] at cL cv
  unfold Lof
  have lN := hX.id_lt _ _ ht (show X.ix c - 2 < X.len (X.th c) by omega)
  refine ⟨⟨lN, ?_, ?_, cv⟩, ?_, k2⟩
  · rw [hX.th_id _ _ ht (by omega)]; exact cth
  · rw [stAt_id hX ht (by omega)]; exact cL
  · unfold Cof
    rw [hX.th_id _ _ ht (by omega), hX.ix_id _ _ ht (by omega), show X.ix c - 2 + 2 = X.ix c by omega]
    exact hX.id_th c cN

/-- The fence facts in the generic form of `FenceLog`. -/
theorem HPGraph.scF (G : HPGraph X val rf mo sc) :
    FenceLog.SCFences X rf mo sc (fun e => isFence (stAt X val e) = true) where
  total f g fN gN hf hg hne := G.sc_total f g fN gN hf hg hne
  rule w f g r wN fN gN rN hwr hf hg h1 h2 h3 := by
    obtain ⟨x, y, hx, xw, xa, hy, yw, ya, hb, ho⟩ := hwr
    exact G.fence w f g r x y wN fN gN rN hx xw xa hy yw ya hb ho hf hg h1 h2 h3

/-- The reader's side, about the reclaimer's `head` stores: a validating
    load cannot see the unlink (only `b1` and `b2` write `head`, in that
    order, and the load returned `n`, which only `b1` writes). -/
theorem reader_side (G : HPGraph X val rf mo sc) {r : Nat} (hr : V X val r) (l2 : 2 < X.len 0) :
    ¬ FenceLog.sees rf mo r (X.id 0 2) := by
  have hX := G.hX
  intro ⟨w', hrf, hw'⟩
  have z : 0 < X.nt := by have := hX.th_lt r hr.1; omega
  have c2 : ctl X val 0 2 = .b2 := by simp [ctl, start, next]
  have c1' : ctl X val 0 1 = .b1 := by simp [ctl, start, next]
  have B2N : X.id 0 2 < X.N := hX.id_lt _ _ z l2
  have aB2 : X.acc (X.id 0 2) = some (headA true) := by
    rw [G.acc _ B2N]; show accOf (X.th (X.id 0 2)) (stAt X val (X.id 0 2)) = _
    rw [stAt_id hX z l2, c2]; rfl
  obtain ⟨hsrc, l1, B1N⟩ := vsrc G hr
  rw [hsrc] at hrf; cases hrf
  have aB1 : X.acc (X.id 0 1) = some (headA true) := by
    rw [G.acc _ B1N]; show accOf (X.th (X.id 0 1)) (stAt X val (X.id 0 1)) = _
    rw [stAt_id hX z l1, c1']; rfl
  rcases hw' with h | h
  · have := congrArg X.ix h
    rw [hX.ix_id _ _ z l2, hX.ix_id _ _ z l1] at this; cases this
  · have m := G.mo_po _ _ _ _ B1N B2N aB1 aB2 rfl rfl rfl rfl rfl rfl (po_id hX z l1 l2 (by omega))
    exact absurd h (G.mo_asym _ _ m)

/-- The reader's certificate for its own hazard cell: a load of `hz[t]`
    that sees round `k`'s hazard store and returns something other than
    `n` read a later reset (reader `t` alone writes `hz[t]`), so round
    `k`'s reset exists and happens before that load. Only reader `t`'s
    own events and the load appear. -/
theorem hazard_cert (G : HPGraph X val rf mo sc) {t k S : Nat} (ht : t < X.nt) (rth : t ≠ 0)
    (hk : k < X.len t) (rst' : ctl X val t k = .rL) (rv : val (X.id t k) = 1)
    (k2 : 2 ≤ k) (cF : ctl X val t (k - 1) = .rF) (cP : ctl X val t (k - 2) = .rP)
    (SN : S < X.N) (aS : X.acc S = some (hzA t false)) (cSv : val S ≠ 1)
    (hs : FenceLog.sees rf mo S (X.id t (k - 2))) :
    k + 2 < X.len t ∧ ctl X val t (k + 1) = .rR ∧ X.hb (X.id t (k + 2)) S := by
  have hX := G.hX
  have hs' := hs
  obtain ⟨w', hrf, hw'⟩ := hs
  have lP : k - 2 < X.len t := by omega
  let P := X.id t (k - 2)
  have PN : P < X.N := hX.id_lt _ _ ht lP
  have aP : X.acc P = some (hzA t true) := by
    rw [G.acc P PN]; show accOf (X.th P) (stAt X val (X.id t (k - 2))) = _
    rw [stAt_id hX ht lP, cP]; simp only [P]; rw [hX.th_id _ _ ht lP]; rfl
  rcases G.rf_load S _ SN aS rfl rfl with ⟨h0, _⟩ | ⟨w, b, hrf2, wN, hb, bw, ba, bblk, boff, hv⟩
  · rw [hrf] at h0; cases h0
  rw [hrf] at hrf2; cases hrf2
  -- classify the store the load read
  have wt : X.th w' = t ∧ stAt X val w' = .rC := by
    rcases store_cases G wN hb bw ba with ⟨wth, hs, _, ho⟩ | ⟨_, _, _, ho⟩
    · simp [hzA] at boff
      refine ⟨by omega, ?_⟩
      rcases hs with hs | hs
      · rw [hs] at hv; exact absurd hv cSv
      · exact hs
    · simp [hzA] at boff; omega
  obtain ⟨wth, wst⟩ := wt
  have wl := hX.ix_lt w' wN
  rw [wth] at wl
  have wid : X.id t (X.ix w') = w' := by rw [← wth]; exact hX.id_th w' wN
  have stw : ctl X val t (X.ix w') = .rC := by rw [← stAt_id hX ht wl, wid]; exact wst
  have neP : w' ≠ P := by
    intro h; rw [h] at stw; simp only [P] at stw
    have : ctl X val t (k - 2) = ctl X val t (X.ix (X.id t (k - 2))) := by rw [hX.ix_id _ _ ht lP]
    rw [← this, cP] at stw; cases stw
  have ixP : X.ix P = k - 2 := hX.ix_id _ _ ht lP
  have gt : k - 2 < X.ix w' := by
    have := FenceLog.single_writer (X := X) G.mo_asym hs' hrf neP
      (fun h => G.mo_po w' P _ _ wN PN hb aP bw rfl ba rfl (by rw [bblk]; rfl) (by rw [boff]; simp [hzA])
        (by rw [← wid]; rw [ixP] at h; exact po_id hX ht wl lP h))
      (by intro h; rw [ixP] at h; exact neP (by rw [← wid, h]))
    rw [ixP] at this; exact this
  have c1 : ctl X val t (k + 1) = .rR := by
    rw [ctl_succ, rst']; simp only [next]; rw [if_pos rv]
  have ge : k + 2 ≤ X.ix w' := by
    rcases (by omega : X.ix w' = k - 1 ∨ X.ix w' = k ∨ X.ix w' = k + 1 ∨ k + 2 ≤ X.ix w') with
      h | h | h | h
    · rw [h, cF] at stw; cases stw
    · rw [h, rst'] at stw; cases stw
    · rw [h, c1] at stw; cases stw
    · exact h
  refine ⟨by omega, c1, ?_⟩
  -- cumulativity: the reset is at or before (in program order) the store the load read
  apply FenceLog.cert_hb G.sw SN wN hrf
  rcases Nat.lt_or_eq_of_le ge with h | h
  · refine Or.inr ⟨hX.id_lt _ _ ht (by omega), ?_⟩
    rw [← wid]; exact po_id hX ht (by omega) wl h
  · exact Or.inl (by rw [h, wid])

/-- The fence argument: when the reclaimer has decided to free (it is at the
    step before its free), every validating read's hazard reset exists and
    happens before that step. The one cross-thread step is `dekker`, on the
    reader's hazard store, fence and load of `head` against the reclaimer's
    unlink, fence and scan; the rest is `reader_side` and `hazard_cert`. -/
theorem fence_lemma (G : HPGraph X val rf mo sc) {r W : Nat} (hr : V X val r) (hW : isW X val W) :
    X.ix r + 2 < X.len (X.th r) ∧
    Cof X r < X.N ∧ Cret X val (Cof X r) ∧ Lof X (Cof X r) = r ∧ X.hb (Cof X r) W := by
  have hX := G.hX
  have hr0 := hr
  obtain ⟨rN, rth, rst, rv⟩ := hr
  obtain ⟨WN, Wth, Wlen, Wst⟩ := hW
  have ht : X.th r < X.nt := hX.th_lt r rN
  have hk : X.ix r < X.len (X.th r) := hX.ix_lt r rN
  have rid : X.id (X.th r) (X.ix r) = r := hX.id_th r rN
  generalize X.th r = t at ht hk rid rth rst ⊢
  generalize X.ix r = k at hk rid rst ⊢
  have rst' : ctl X val t k = .rL := by rw [← stAt_id hX ht hk, rid]; exact rst
  obtain ⟨k2, cF, cP⟩ := r_back_L rth rst'
  have nt1 : 1 ≤ X.nt := by have := hX.th_lt W WN; omega
  have tnt : t < X.nt := ht
  obtain ⟨hnk, cB, cS⟩ := free_round (X := X) (val := val) nt1 Wst
  have k3 : 3 ≤ X.ix W + 1 - X.nt := (ctl0_late _).1 cB
  have z : 0 < X.nt := by omega
  have l0 : X.ix W + 1 < X.len 0 := Wlen
  have Wid : X.id 0 (X.ix W) = W := by rw [← Wth]; exact hX.id_th W WN
  -- the reader's events: hazard store, fence, load of `head`
  have lP : k - 2 < X.len t := by omega
  have lF : k - 1 < X.len t := by omega
  let P := X.id t (k - 2)
  let Fr := X.id t (k - 1)
  have PN : P < X.N := hX.id_lt _ _ ht lP
  have FrN : Fr < X.N := hX.id_lt _ _ ht lF
  -- the reclaimer's events: unlink, fence, scan of `hz[t]`
  let kb := X.ix W + 1 - X.nt
  have lb : kb < X.len 0 := by omega
  have lS : kb + t < X.len 0 := by omega
  have l2 : 2 < X.len 0 := by omega
  let B2 := X.id 0 2
  let Fb := X.id 0 kb
  let S := X.id 0 (kb + t)
  have B2N : B2 < X.N := hX.id_lt _ _ z l2
  have FbN : Fb < X.N := hX.id_lt _ _ z lb
  have SN : S < X.N := hX.id_lt _ _ z lS
  obtain ⟨cSt, cSv⟩ := cS t (by omega) tnt
  have fFr : isFence (stAt X val Fr) = true := by
    show isFence (stAt X val (X.id t (k - 1))) = true
    rw [stAt_id hX ht lF, cF]; rfl
  have fFb : isFence (stAt X val Fb) = true := by
    show isFence (stAt X val (X.id 0 kb)) = true
    rw [stAt_id hX z lb, cB]; rfl
  have neF : Fr ≠ Fb := by
    intro h
    have := congrArg X.th h
    simp only [Fr, Fb] at this
    rw [hX.th_id _ _ ht lF, hX.th_id _ _ z lb] at this
    exact rth this
  have aP : X.acc P = some (hzA t true) := by
    rw [G.acc P PN]; show accOf (X.th P) (stAt X val (X.id t (k - 2))) = _
    rw [stAt_id hX ht lP, cP]; simp only [P]; rw [hX.th_id _ _ ht lP]; rfl
  have aS : X.acc S = some (hzA t false) := by
    rw [G.acc S SN]; show accOf (X.th S) (stAt X val (X.id 0 (kb + t))) = _
    rw [stAt_id hX z lS, cSt]; rfl
  have c2 : ctl X val 0 2 = .b2 := by simp [ctl, start, next]
  have aB2 : X.acc B2 = some (headA true) := by
    rw [G.acc B2 B2N]; show accOf (X.th B2) (stAt X val (X.id 0 2)) = _
    rw [stAt_id hX z l2, c2]; rfl
  have ar : X.acc r = some (headA false) := by
    rw [G.acc r rN, ← rid]; show accOf _ (stAt X val (X.id t k)) = _
    rw [stAt_id hX ht hk, rst']; rfl
  have hpo : X.po Fr r := by rw [← rid]; exact po_id hX ht lF hk (by omega)
  rcases FenceLog.dekker G.scF PN FrN rN B2N FbN SN fFr fFb neF
      (po_id hX ht lP lF (by omega)) hpo (po_id hX z l2 lb (by omega)) (po_id hX z lb lS (by omega))
      ⟨_, _, aP, rfl, rfl, aS, rfl, rfl, rfl, rfl⟩ ⟨_, _, aB2, rfl, rfl, ar, rfl, rfl, rfl, rfl⟩ with h | h
  · -- the scan sees the hazard store: the reader's certificate gives its reset
    obtain ⟨lC, c1, hCS⟩ := hazard_cert G ht rth hk rst' (by rw [rid]; exact rv) k2 cF cP SN aS cSv h
    have CN : X.id t (k + 2) < X.N := hX.id_lt _ _ ht lC
    have hCofE : Cof X r = X.id t (k + 2) := by
      unfold Cof; rw [← rid, hX.th_id _ _ ht hk, hX.ix_id _ _ ht hk]
    rw [hCofE]
    refine ⟨lC, CN, ⟨CN, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hX.th_id _ _ ht lC]; exact rth
    · rw [stAt_id hX ht lC, ctl_succ, c1]; rfl
    · rw [hX.ix_id _ _ ht lC]; omega
    · rw [hX.th_id _ _ ht lC, hX.ix_id _ _ ht lC, show k + 2 - 1 = k + 1 by omega,
        stAt_id hX ht (by omega), c1]
    · unfold Lof; rw [hX.th_id _ _ ht lC, hX.ix_id _ _ ht lC, show k + 2 - 2 = k by omega, rid]
    · rw [← Wid]
      exact hb_po_le hX z (by omega) (show kb + t ≤ X.ix W by omega) hCS
  · -- the validating load sees the unlink: impossible
    exact absurd h (reader_side G (by rw [← rid] at hr0 ⊢; exact hr0) l2)

end Facts


/-! ### The flow is valid -/

section FlowProof
variable {X : Exec} {val : Nat → Nat} {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop}

@[simp] theorem piece_f (r i : Nat) : (piece r).f i = if i = r then 1 else 0 := rfl
@[simp] theorem full_f (i : Nat) : full.f i = 1 := rfl

theorem sum_map_add {α : Type} (l : List α) (g h : α → Nat) :
    (l.map (fun a => g a + h a)).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_ite_single {α : Type} [DecidableEq α] (l : List α) (nd : l.Nodup) (a : α) (x : Nat) :
    (l.map (fun m => if m = a then x else 0)).sum = if a ∈ l then x else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, ih (List.nodup_cons.mp nd).2]
    have nbl := (List.nodup_cons.mp nd).1
    by_cases hb : b = a
    · subst hb; simp [nbl]
    · simp [hb, Ne.symm hb]

theorem after_b5 {k : Nat} (h : ctl X val 0 k = .b5) : ∀ j, ctl X val 0 (k + j + 1) = .b6 := by
  intro j
  induction j with
  | zero => rw [ctl_succ, h]; rfl
  | succ j ih => rw [show k + (j + 1) + 1 = (k + j + 1) + 1 by omega, ctl_succ, ih]; rfl

theorem b5_unique {k k' : Nat} (h : ctl X val 0 k = .b5) (h' : ctl X val 0 k' = .b5) : k = k' := by
  rcases Nat.lt_trichotomy k k' with l | l | l
  · have := after_b5 h (k' - k - 1); rw [show k + (k' - k - 1) + 1 = k' by omega, h'] at this; cases this
  · exact l
  · have := after_b5 h' (k - k' - 1); rw [show k' + (k - k' - 1) + 1 = k by omega, h] at this; cases this

theorem stat_le (i : Nat) : stat X i ≤ 1 := by unfold stat; split <;> omega

theorem hasB1_of_V (G : HPGraph X val rf mo sc) {e : Nat} (hv : V X val e) : hasB1 X := by
  obtain ⟨_, l1, _⟩ := vsrc G hv
  exact ⟨by have := G.hX.th_lt e hv.1; omega, l1⟩

theorem hasB1_of_W (G : HPGraph X val rf mo sc) {e : Nat} (hw : isW X val e) : hasB1 X := by
  obtain ⟨WN, Wth, Wlen, Wst⟩ := hw
  have k4 := (ctl0_late _).2.2 Wst
  exact ⟨by have := G.hX.th_lt e WN; omega, by omega⟩

theorem B1_facts' (hX : X.ok) (hb : hasB1 X) :
    X.th (X.id 0 1) = 0 ∧ X.ix (X.id 0 1) = 1 ∧ X.id 0 1 < X.N :=
  ⟨hX.th_id 0 1 hb.1 hb.2, hX.ix_id 0 1 hb.1 hb.2, hX.id_lt 0 1 hb.1 hb.2⟩

theorem out_f (e i : Nat) : ((hpFlow X val).out e).f i =
    (if e < X.N then (Cdep X val e).f i else 0) + (if hasB1 X ∧ e = X.id 0 1 ∧ i < X.N then 1 else 0) := by
  unfold Flow.out Flow.msgs
  rw [← big_filter, big_f]
  have key : ∀ m ∈ List.range (hpFlow X val).M,
      (if decide ((hpFlow X val).msrc m = e) = true then (hpFlow X val).dep m else empty).f i =
      (if m = e then (if e < X.N then (Cdep X val e).f i else 0) else 0) +
      (if m = X.N + i then (if hasB1 X ∧ e = X.id 0 1 then 1 else 0) else 0) := by
    intro m _
    dsimp only [hpFlow]
    by_cases hm : m < X.N
    · have h1 : ¬ m = X.N + i := by omega
      rw [if_neg h1, Nat.add_zero]
      by_cases hme : m = e
      · subst hme; simp [hm]
      · simp [hm, hme]
    · have h0 : (if m = e then (if e < X.N then (Cdep X val e).f i else 0) else 0) = 0 := by
        by_cases hme : m = e
        · subst hme; simp [hm]
        · simp [hme]
      rw [h0, Nat.zero_add]
      simp only [hm, if_false]
      by_cases hmi : m = X.N + i
      · subst hmi
        simp only [if_true, show X.N + i - X.N = i by omega]
        by_cases hB : X.id 0 1 = e
        · by_cases hb : hasB1 X
          · simp [hB, hb]
          · simp [hB, hb]
        · simp [hB, Ne.symm hB]
      · simp only [hmi, if_false]
        by_cases hB : X.id 0 1 = e
        · by_cases hb : hasB1 X
          · simp only [hB, decide_true, if_true, hb, piece_f]; rw [if_neg (by omega)]
          · simp [hB, hb]
        · simp [hB]
  rw [List.map_congr_left key, sum_map_add, sum_ite_single _ List.nodup_range,
    sum_ite_single _ List.nodup_range]
  congr 1
  · by_cases he : e < X.N
    · rw [if_pos (List.mem_range.mpr (show e < (hpFlow X val).M from show e < X.N + X.N by omega))]
    · simp [he]
  · by_cases hi : i < X.N
    · rw [if_pos (List.mem_range.mpr (show X.N + i < (hpFlow X val).M from show X.N + i < X.N + X.N by omega))]
      by_cases h1 : hasB1 X <;> by_cases h2 : e = X.id 0 1 <;> simp [h1, h2, hi]
    · rw [if_neg (fun h => hi (by
        have := List.mem_range.mp h; change _ < X.N + X.N at this; omega))]
      simp [hi]

theorem wd_f (G : HPGraph X val rf mo sc) (e i : Nat) :
    (big ((hpFlow X val).wd e) (hpFlow X val).dep).f i =
      if V X val e then (if i = e then 1 else 0) else if isW X val e then stat X i else 0 := by
  by_cases hv : V X val e
  · have eN := hv.1
    dsimp only [hpFlow]
    rw [if_pos hv, if_pos hv, big_cons, big_nil, join_f, empty_f, Nat.add_zero,
      if_neg (by omega), show X.N + e - X.N = e by omega, if_pos (hasB1_of_V G hv), piece_f]
  · by_cases hw : isW X val e
    · have hb := hasB1_of_W G hw
      dsimp only [hpFlow]
      rw [if_neg hv, if_neg hv, if_pos hw, if_pos hw, ← big_filter, big_f]
      have key : ∀ m ∈ List.range (X.N + X.N),
          (if decide (wW X val m) = true then
            (if m < X.N then Cdep X val m else if hasB1 X then piece (m - X.N) else empty)
            else empty).f i = if m = wTarget X val i then stat X i else 0 := by
        intro m hm
        have mM := List.mem_range.mp hm
        by_cases mN : m < X.N
        · have ww : wW X val m ↔ Cret X val m := by unfold wW; rw [if_pos mN]
          by_cases hC : Cret X val m
          · obtain ⟨hvL, hCL, _⟩ := cret_v G hC
            simp only [ww.mpr hC, decide_true, if_true, mN, Cdep, hC, piece_f]
            by_cases hi : i = Lof X m
            · have hvi : V X val i := hi ▸ hvL
              have ht : wTarget X val i = m := by unfold wTarget; rw [if_pos hvi, hi, hCL]
              rw [if_pos hi, if_pos ht.symm]; unfold stat; rw [if_pos hvi.1]
            · rw [if_neg hi]
              by_cases hvi : V X val i
              · have : ¬ m = wTarget X val i := by
                  unfold wTarget; rw [if_pos hvi]; intro hm'
                  have := (fence_lemma G hvi hw).2.2.2.1; rw [← hm'] at this; exact hi this.symm
                rw [if_neg this]
              · have : ¬ m = wTarget X val i := by unfold wTarget; rw [if_neg hvi]; omega
                rw [if_neg this]
          · have nw : ¬ wW X val m := fun h => hC (ww.mp h)
            simp only [nw, decide_false, Bool.false_eq_true, if_false, empty_f]
            by_cases hvi : V X val i
            · have : ¬ m = wTarget X val i := by
                unfold wTarget; rw [if_pos hvi]; intro hm'
                have := (fence_lemma G hvi hw).2.2.1; rw [← hm'] at this; exact hC this
              rw [if_neg this]
            · have : ¬ m = wTarget X val i := by unfold wTarget; rw [if_neg hvi]; omega
              rw [if_neg this]
        · have ww : wW X val m ↔ ¬ V X val (m - X.N) := by unfold wW; rw [if_neg mN]
          simp only [mN, if_false, hb, if_true]
          by_cases hmi : m = X.N + i
          · have mi : m - X.N = i := by omega
            rw [mi] at ww
            by_cases hvi : V X val i
            · have nw : ¬ wW X val m := fun h => ww.mp h hvi
              have : ¬ m = wTarget X val i := by
                unfold wTarget; rw [if_pos hvi]; have := (fence_lemma G hvi hw).2.1; omega
              simp only [nw, decide_false, Bool.false_eq_true, if_false, empty_f]; rw [if_neg this]
            · have yw : wW X val m := ww.mpr hvi
              have : m = wTarget X val i := by unfold wTarget; rw [if_neg hvi]; exact hmi
              simp only [yw, decide_true, if_true, piece_f, mi]; rw [if_pos this]
              unfold stat; rw [if_pos (by omega)]
          · have : ¬ m = wTarget X val i := by
              unfold wTarget; split
              · rename_i hvi; have := (fence_lemma G hvi hw).2.1; omega
              · exact hmi
            rw [if_neg this]
            by_cases yw : wW X val m
            · simp only [yw, decide_true, if_true, piece_f]; rw [if_neg (by omega)]
            · simp only [yw, decide_false, Bool.false_eq_true, if_false, empty_f]
      rw [List.map_congr_left key, sum_ite_single _ List.nodup_range]
      by_cases hi : i < X.N
      · rw [if_pos (List.mem_range.mpr ?_)]
        unfold wTarget; split
        · rename_i hvi; have := (fence_lemma G hvi hw).2.1; omega
        · omega
      · unfold stat; rw [if_neg hi]; split <;> rfl
    · dsimp only [hpFlow]; rw [if_neg hv, if_neg hv, if_neg hw, if_neg hw]; rfl

theorem post_B {e : Nat} (h : X.th e = 0) :
    (hpFlow X val).post e = if X.ix e = 0 ∨ done X val e then full else rest X := by
  show (if X.th e = 0 then _ else _) = _; rw [if_pos h]

theorem post_R {e : Nat} (h : X.th e ≠ 0) :
    (hpFlow X val).post e = if stAt X val e = .rL ∧ val e = 1 then piece e
      else if stAt X val e = .rR then piece (X.id (X.th e) (X.ix e - 1)) else empty := by
  show (if X.th e = 0 then _ else _) = _; rw [if_neg h]

theorem pre_eq (e : Nat) :
    Flow.pre X (hpFlow X val) e = if X.ix e = 0 then (if X.th e = 0 then full else empty)
      else (hpFlow X val).post (X.id (X.th e) (X.ix e - 1)) := rfl

theorem prev_st (hX : X.ok) {e : Nat} (he : e < X.N) (h0 : X.ix e ≠ 0) :
    X.id (X.th e) (X.ix e - 1) < X.N ∧ X.th (X.id (X.th e) (X.ix e - 1)) = X.th e ∧
      X.ix (X.id (X.th e) (X.ix e - 1)) = X.ix e - 1 ∧
      stAt X val e = next X.nt (stAt X val (X.id (X.th e) (X.ix e - 1))) (val (X.id (X.th e) (X.ix e - 1))) := by
  have ht := hX.th_lt e he
  have hl := hX.ix_lt e he
  refine ⟨hX.id_lt _ _ ht (by omega), hX.th_id _ _ ht (by omega), hX.ix_id _ _ ht (by omega), ?_⟩
  rw [stAt_id hX ht (by omega)]
  unfold stAt
  rw [show X.ix e = (X.ix e - 1) + 1 by omega, ctl_succ, show X.ix e - 1 + 1 - 1 = X.ix e - 1 by omega]

theorem exch_eq (G : HPGraph X val rf mo sc) {e : Nat} (he : e < X.N) (i : Nat) :
    ((hpFlow X val).post e).f i + ((hpFlow X val).out e).f i =
      (Flow.pre X (hpFlow X val) e).f i + (big ((hpFlow X val).wd e) (hpFlow X val).dep).f i := by
  have hX := G.hX
  rw [out_f, wd_f G, pre_eq, if_pos he]
  have ht := hX.th_lt e he
  have hl := hX.ix_lt e he
  by_cases t0 : X.th e = 0
  · have nV : ¬ V X val e := fun h => h.2.1 t0
    have nC : ¬ Cret X val e := fun h => h.2.1 t0
    have cd : (Cdep X val e).f i = 0 := by simp [Cdep, nC]
    rw [if_neg nV, cd, Nat.zero_add, post_B t0]
    have eid : X.id 0 (X.ix e) = e := by rw [← t0]; exact hX.id_th e he
    have z : 0 < X.nt := by omega
    by_cases k0 : X.ix e = 0
    · have nB : ¬ (hasB1 X ∧ e = X.id 0 1 ∧ i < X.N) := fun ⟨hb, h, _⟩ => by
        have := (B1_facts' hX hb).2.1; rw [← h] at this; omega
      have nW : ¬ isW X val e := fun ⟨_, _, _, h⟩ => by
        rw [k0] at h; simp [ctl, start, next] at h
      rw [if_neg nB, if_neg nW, if_pos k0, if_pos t0, if_pos (Or.inl k0)]
    · by_cases k1 : X.ix e = 1
      · have eB : e = X.id 0 1 := by rw [← eid, k1]
        have nd : ¬ done X val e := fun ⟨k, hk, _, h⟩ => by
          have := (ctl0_late k).2.2 h; omega
        have nW : ¬ isW X val e := fun ⟨_, _, _, h⟩ => by
          rw [k1] at h; simp [ctl, start, next] at h
        have pB : (hpFlow X val).post (X.id (X.th e) (X.ix e - 1)) = full := by
          have l0 : 0 < X.len 0 := by rw [← t0]; omega
          rw [post_B (by rw [t0, k1]; exact hX.th_id 0 0 z l0), if_pos (Or.inl (by
            rw [t0, k1]; exact hX.ix_id 0 0 z l0))]
        rw [if_neg k0, pB, if_neg nW, if_neg (fun h => h.elim k0 nd : ¬ (X.ix e = 0 ∨ done X val e))]
        have hb1 : hasB1 X := ⟨z, by have := hX.ix_lt e he; rw [t0, k1] at this; exact this⟩
        show 1 - stat X i + _ = 1 + 0
        unfold stat
        by_cases hi : i < X.N <;> simp [hi, hb1, eB]
      · have nB : ¬ (hasB1 X ∧ e = X.id 0 1 ∧ i < X.N) := fun ⟨hb, h, _⟩ => by
          have := (B1_facts' hX hb).2.1; rw [← h] at this; exact k1 this
        rw [if_neg nB, Nat.add_zero, if_neg k0]
        obtain ⟨pN, pth, pix, _⟩ := prev_st (val := val) hX he k0
        rw [post_B (by rw [pth]; exact t0), pix]
        have dp : done X val e ↔ (done X val (X.id (X.th e) (X.ix e - 1)) ∨ isW X val e) := by
          unfold done; rw [pix]
          constructor
          · rintro ⟨k, hk, hkl, hb⟩
            by_cases kk : k = X.ix e + 1
            · subst kk; exact Or.inr ⟨he, t0, hkl, hb⟩
            · exact Or.inl ⟨k, by omega, hkl, hb⟩
          · rintro (⟨k, hk, hkl, hb⟩ | ⟨_, _, hkl, hb⟩)
            · exact ⟨k, by omega, hkl, hb⟩
            · exact ⟨_, Nat.le_refl _, hkl, hb⟩
        by_cases hw : isW X val e
        · have nd : ¬ done X val (X.id (X.th e) (X.ix e - 1)) := by
            rintro ⟨k, hk, _, hb⟩
            have := b5_unique hb hw.2.2.2; rw [pix] at hk; omega
          have de : done X val e := dp.mpr (Or.inr hw)
          rw [if_pos (Or.inr de), if_pos hw, if_neg (fun h => h.elim (fun h => by omega) nd)]
          show 1 = 1 - stat X i + stat X i
          have := stat_le (X := X) i; omega
        · rw [if_neg hw, Nat.add_zero]
          have : (X.ix e = 0 ∨ done X val e) ↔ (X.ix e - 1 = 0 ∨ done X val (X.id (X.th e) (X.ix e - 1))) := by
            rw [dp]; constructor
            · rintro (h | h | h)
              · exact absurd h k0
              · exact Or.inr h
              · exact absurd h hw
            · rintro (h | h)
              · omega
              · exact Or.inr (Or.inl h)
          by_cases hd : X.ix e = 0 ∨ done X val e
          · rw [if_pos hd, if_pos (this.mp hd)]
          · rw [if_neg hd, if_neg (fun h => hd (this.mpr h))]
  · -- a reader
    have nB : ¬ (hasB1 X ∧ e = X.id 0 1 ∧ i < X.N) := fun ⟨hb, h, _⟩ => by
      have := (B1_facts' hX hb).1; rw [← h] at this; exact t0 this
    have nW : ¬ isW X val e := fun h => t0 h.2.1
    rw [if_neg nB, Nat.add_zero, if_neg nW, post_R t0, if_neg t0]
    have hR : isR (stAt X val e) = true := ctl_R t0 _
    by_cases k0 : X.ix e = 0
    · have s0 : stAt X val e = .rP := by unfold stAt; rw [k0]; simp [ctl, start, t0]
      have nV : ¬ V X val e := fun h => by rw [h.2.2.1] at s0; cases s0
      have nC : ¬ Cret X val e := fun h => by rw [h.2.2.1] at s0; cases s0
      rw [if_pos k0, s0, if_neg nV]; simp [Cdep, nC]
    · rw [if_neg k0]
      obtain ⟨pN, pth, pix, pst⟩ := prev_st (val := val) hX he k0
      rw [post_R (by rw [pth]; exact t0), pix]
      generalize hp : X.id (X.th e) (X.ix e - 1) = p at pN pth pix pst ⊢
      generalize hs : stAt X val e = s at hR pst
      cases s with
      | rP =>
        have := inv_rP pst.symm
        have nV : ¬ V X val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        have nC : ¬ Cret X val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        simp [this, nV, Cdep, nC]
      | rF =>
        have := inv_rF pst.symm
        have nV : ¬ V X val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        have nC : ¬ Cret X val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        simp [this, nV, Cdep, nC]
      | rL =>
        have := inv_rL pst.symm
        have nC : ¬ Cret X val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        by_cases v1 : val e = 1
        · have hv : V X val e := ⟨he, t0, hs, v1⟩
          simp [this, hv, v1, Cdep, nC]
        · have nV : ¬ V X val e := fun h => v1 h.2.2.2
          simp [this, nV, v1, Cdep, nC]
      | rR =>
        obtain ⟨h1, h2⟩ := inv_rR pst.symm
        have nV : ¬ V X val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        have nC : ¬ Cret X val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        simp [h1, h2, nV, Cdep, nC, hp]
      | rC =>
        have nV : ¬ V X val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        rcases inv_rC pst.symm with h1 | ⟨h1, h2⟩
        · have hC : Cret X val e := ⟨he, t0, hs, by omega, by rw [hp]; exact h1⟩
          have hL : Lof X e = X.id (X.th e) (X.ix e - 1 - 1) := by
            unfold Lof; rw [show X.ix e - 2 = X.ix e - 1 - 1 by omega]
          simp [h1, nV, Cdep, hC, hL, pth]
        · have nC : ¬ Cret X val e := fun h => by
            have := h.2.2.2.2; rw [hp, h1] at this; cases this
          simp [h1, h2, nV, Cdep, nC]
      | _ => simp [isR] at hR

theorem hp_wf (G : HPGraph X val rf mo sc) : (hpFlow X val).wf X where
  wd_nodup e := by
    dsimp only [hpFlow]
    split
    · simp
    · split
      · exact List.nodup_range.filter _
      · simp
  wd_lt e w he hw := by
    dsimp only [hpFlow] at hw ⊢
    split at hw
    · rename_i hv; simp at hw; subst hw; have := hv.1; omega
    · split at hw
      · have := List.mem_range.mp (List.mem_filter.mp hw).1; omega
      · simp at hw
  wd_hb e w he hw := by
    dsimp only [hpFlow] at hw ⊢
    split at hw
    · rename_i hv
      simp at hw; subst hw
      rw [if_neg (by omega)]
      obtain ⟨hrf, _, B1N⟩ := vsrc G hv
      exact Relation.TransGen.single ⟨B1N, he, Or.inr (G.sw e _ he hrf)⟩
    · split at hw
      · rename_i _ hW
        obtain ⟨_, hc⟩ := List.mem_filter.mp hw
        have hc' : wW X val w := by simpa using hc
        by_cases wN : w < X.N
        · have hC : Cret X val w := by unfold wW at hc'; rwa [if_pos wN] at hc'
          rw [if_pos wN]
          obtain ⟨hvL, hCL, _⟩ := cret_v G hC
          have := (fence_lemma G hvL hW).2.2.2.2
          rw [hCL] at this; exact this
        · -- the publishing store precedes the reclaimer's step in program order
          rw [if_neg wN]
          obtain ⟨WN, Wth, Wlen, Wst⟩ := hW
          have hX := G.hX
          have k4 := (ctl0_late _).2.2 Wst
          have z : 0 < X.nt := by have := hX.th_lt e WN; omega
          have Wid : X.id 0 (X.ix e) = e := by rw [← Wth]; exact hX.id_th e WN
          rw [← Wid]; exact hb_po hX z (by omega) (by omega)
      · simp at hw
  wd_once e e' w he he' hw hw' := by
    dsimp only [hpFlow] at hw hw'
    split at hw <;> split at hw'
    · simp at hw hw'; omega
    · rename_i hv _
      split at hw'
      · simp at hw; subst hw
        have hc' : wW X val (X.N + e) := by simpa using (List.mem_filter.mp hw').2
        unfold wW at hc'; rw [if_neg (by omega), show X.N + e - X.N = e by omega] at hc'
        exact absurd hv hc'
      · simp at hw'
    · rename_i _ hv'
      split at hw
      · simp at hw'; subst hw'
        have hc' : wW X val (X.N + e') := by simpa using (List.mem_filter.mp hw).2
        unfold wW at hc'; rw [if_neg (by omega), show X.N + e' - X.N = e' by omega] at hc'
        exact absurd hv' hc'
      · simp at hw
    · split at hw <;> split at hw' <;> try simp at hw hw'
      rename_i hW hW'
      obtain ⟨_, t1, _, b1⟩ := hW
      obtain ⟨_, t2, _, b2⟩ := hW'
      have k := b5_unique b1 b2
      have hX := G.hX
      rw [← hX.id_th e he, ← hX.id_th e' he', t1, t2, show X.ix e = X.ix e' by omega]
  pers_idem _ := Charter.unit _
  pers_core _ := Charter.unit_left _
  cp_lt _ _ _ h := by simp [hpFlow] at h
  cp_hb _ _ _ h := by simp [hpFlow] at h
  init_valid := by
    intro i
    rw [big_f]
    apply sum_le_single _ List.nodup_range _ 0 1
    intro t _
    show (if t = 0 then full else empty).f i ≤ _
    by_cases h : t = 0 <;> simp [h]

theorem hp_permits (G : HPGraph X val rf mo sc) {e : Nat} {a : Access} (he : e < X.N)
    (ha : X.acc e = some a) : hpPerm.perm (Flow.pre X (hpFlow X val) e) a := by
  have hX := G.hX
  rw [G.acc e he] at ha
  rw [pre_eq]
  by_cases t0 : X.th e = 0
  · have hB : isR (stAt X val e) = false := by unfold stAt; rw [t0]; exact ctl_B _
    generalize hs : stAt X val e = s at hB ha
    cases s with
    | b0 =>
      have k0 : X.ix e = 0 := by
        apply Classical.byContradiction; intro k0
        have := (prev_st (val := val) hX he k0).2.2.2
        rw [hs] at this; exact inv_b0 this.symm
      simp [accOf, dataA] at ha; subst ha
      simp [hpPerm, k0, t0]
    | b5 =>
      have st5 : ctl X val 0 (X.ix e) = .b5 := by unfold stAt at hs; rw [t0] at hs; exact hs
      have k4 := (ctl0_late _).2.2 st5
      obtain ⟨pN, pth, pix, _⟩ := prev_st (val := val) hX he (by omega)
      have hl := hX.ix_lt e he
      rw [t0] at hl
      have dn : done X val (X.id (X.th e) (X.ix e - 1)) :=
        ⟨X.ix e, by rw [pix]; omega, hl, st5⟩
      simp [accOf, dataA] at ha; subst ha
      rw [if_neg (by omega), post_B (by rw [pth]; exact t0), if_pos (Or.inr dn)]
      simp [hpPerm]
    | b1 => simp [accOf, headA] at ha; subst ha; simp [hpPerm]
    | b2 => simp [accOf, headA] at ha; subst ha; simp [hpPerm]
    | b4 j sn => simp [accOf, hzA] at ha; subst ha; simp [hpPerm]
    | b3 => simp [accOf] at ha
    | b6 => simp [accOf] at ha
    | _ => simp [isR] at hB
  · have hR : isR (stAt X val e) = true := ctl_R t0 _
    generalize hs : stAt X val e = s at hR ha
    cases s with
    | rR =>
      have hs' := hs
      have k0 : X.ix e ≠ 0 := by
        intro k0; unfold stAt at hs; rw [k0] at hs; simp [ctl, start, t0] at hs
      obtain ⟨pN, pth, pix, pst⟩ := prev_st (val := val) hX he k0
      rw [hs] at pst
      obtain ⟨h1, h2⟩ := inv_rR pst.symm
      simp [accOf, dataA] at ha; subst ha
      rw [if_neg k0, post_R (by rw [pth]; exact t0), if_pos ⟨h1, h2⟩]
      simp only [hpPerm, dataA, Bool.false_eq_true, if_false]
      exact ⟨trivial, trivial, trivial, X.id (X.th e) (X.ix e - 1), by simp⟩
    | rP => simp [accOf, hzA] at ha; subst ha; simp [hpPerm]
    | rL => simp [accOf, headA] at ha; subst ha; simp [hpPerm]
    | rC => simp [accOf, hzA] at ha; subst ha; simp [hpPerm]
    | rF => simp [accOf] at ha
    | _ => simp [isR] at hR

theorem hp_ok (G : HPGraph X val rf mo sc) : (hpFlow X val).ok X hpPerm where
  towf := hp_wf G
  exch e he f hv := by
    intro i
    have h1 := hv i
    rw [show (hpFlow X val).cp e = [] from rfl, big_nil] at h1
    simp only [join_f, empty_f] at h1 ⊢
    have := exch_eq G he i
    omega
  permits e a he ha := hp_permits G he ha

end FlowProof

/-! ### Results -/

/-- No data race in any execution: in particular a read of the node never
    races with its initialization or its free. -/
theorem hp_drf {X : Exec} {val : Nat → Nat} {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop}
    (G : HPGraph X val rf mo sc) (e1 e2 : Nat) (h1 : e1 < X.N) (h2 : e2 < X.N) (hth : X.th e1 ≠ X.th e2)
    (a1 a2 : Access) (ha1 : X.acc e1 = some a1) (ha2 : X.acc e2 = some a2)
    (n12 : ¬ X.hb e1 e2) (n21 : ¬ X.hb e2 e1) : ¬ conflict a1 a2 :=
  drf X G.hX hpPerm (hpFlow X val) (hp_ok G) e1 e2 h1 h2 hth a1 a2 ha1 ha2 n12 n21

/-- No use after free: every read of the node happens before the free. -/
theorem hp_read_before_free {X : Exec} {val : Nat → Nat} {rf : Nat → Option Nat}
    {mo sc : Nat → Nat → Prop} (G : HPGraph X val rf mo sc) {e f : Nat} (he : e < X.N) (hf : f < X.N)
    (hre : X.th e ≠ 0) (hse : stAt X val e = .rR) (hsf : stAt X val f = .b5) : X.hb e f := by
  have hX := G.hX
  have tf : X.th f = 0 := by
    apply Classical.byContradiction; intro h; have := ctl_R (X := X) (val := val) h (X.ix f); unfold stAt at hsf; rw [hsf] at this
    cases this
  have st5 : ctl X val 0 (X.ix f) = .b5 := by unfold stAt at hsf; rw [tf] at hsf; exact hsf
  have k4 := (ctl0_late _).2.2 st5
  have hlf := hX.ix_lt f hf
  rw [tf] at hlf
  have z : 0 < X.nt := by have := hX.th_lt f hf; omega
  let W := X.id 0 (X.ix f - 1)
  have WN : W < X.N := hX.id_lt _ _ z (by omega)
  have hW : isW X val W := ⟨WN, hX.th_id _ _ z (by omega), by rw [hX.ix_id _ _ z (by omega)]; omega,
    by rw [hX.ix_id _ _ z (by omega), show X.ix f - 1 + 1 = X.ix f by omega]; exact st5⟩
  have ht := hX.th_lt e he
  have hl := hX.ix_lt e he
  have se : ctl X val (X.th e) (X.ix e) = .rR := hse
  obtain ⟨k1, cL, cv⟩ := r_back_R se hre
  let r := X.id (X.th e) (X.ix e - 1)
  have hr : V X val r := ⟨hX.id_lt _ _ ht (by omega), by rw [hX.th_id _ _ ht (by omega)]; exact hre,
    by rw [stAt_id hX ht (by omega)]; exact cL, cv⟩
  obtain ⟨lC, CN, _, _, hCW⟩ := fence_lemma G hr hW
  have hC : Cof X r = X.id (X.th e) (X.ix e + 1) := by
    unfold Cof; rw [hX.th_id _ _ ht (by omega), hX.ix_id _ _ ht (by omega),
      show X.ix e - 1 + 2 = X.ix e + 1 by omega]
  rw [hC] at hCW
  simp only [r] at lC
  rw [hX.th_id _ _ ht (by omega), hX.ix_id _ _ ht (by omega), show X.ix e - 1 + 2 = X.ix e + 1 by omega] at lC
  have h1 : X.hb e (X.id (X.th e) (X.ix e + 1)) := by
    have := hb_po hX ht lC (show X.ix e < X.ix e + 1 by omega)
    rw [hX.id_th e he] at this; exact this
  have h2 : X.hb W f := by
    have := hb_po hX z hlf (show X.ix f - 1 < X.ix f by omega)
    have fid : X.id 0 (X.ix f) = f := by rw [← tf]; exact hX.id_th f hf
    rw [fid] at this; exact this
  exact h1.trans (hCW.trans h2)

/-! ### A concrete execution: the axioms are satisfiable with a real free -/

/-- One reader validates and reads the node; the reclaimer unlinks it,
    fences, scans the reader's reset slot and frees. Events 0..5 are the
    reclaimer's, 6..10 the reader's; the SC fence order puts the reader's
    fence first. -/
def hSt (e : Nat) : St :=
  [.b0, .b1, .b2, .b3, .b4 1 false, .b5, .rP, .rF, .rL, .rR, .rC].getD e .b6

def hX0 : Exec where
  nt := 2
  len t := if t = 0 then 6 else 5
  N := 11
  th e := if e < 6 then 0 else 1
  ix e := if e < 6 then e else e - 6
  id t j := if t = 0 then j else j + 6
  acc e := accOf (if e < 6 then 0 else 1) (hSt e)
  sw a b := (a = 1 ∧ b = 8) ∨ (a = 10 ∧ b = 4)
  rank e := if e < 2 then e else if e < 6 then e + 5 else e - 4

def hVal (e : Nat) : Nat := if e = 8 then 1 else 0
def hRf (e : Nat) : Option Nat := if e = 8 then some 1 else if e = 4 then some 10 else none
def hMo (a b : Nat) : Prop := (a = 1 ∧ b = 2) ∨ (a = 6 ∧ b = 10)
def hSc (a b : Nat) : Prop := a = 7 ∧ b = 3

theorem eleven {e : Nat} (h : e < 11) :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 := by
  omega

theorem hX0_ok : hX0.ok where
  th_lt e h := by simp only [hX0] at *; split <;> omega
  ix_lt e h := by simp only [hX0] at *; by_cases h0 : e < 6 <;> simp [h0] <;> omega
  id_lt t j ht hj := by simp only [hX0] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> omega
  th_id t j ht hj := by
    simp only [hX0] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> (try split) <;> omega
  ix_id t j ht hj := by
    simp only [hX0] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> (try split) <;> omega
  id_th e h := by simp only [hX0] at *; by_cases h0 : e < 6 <;> simp [h0] <;> omega
  rank_po e e' h h' hp := by
    simp only [hX0, Exec.po] at *
    by_cases h0 : e < 6 <;> by_cases h1 : e' < 6 <;> simp [h0, h1] at hp ⊢ <;> (repeat' split) <;> omega
  rank_sw e e' h := by simp only [hX0] at *; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem hX0_st {e : Nat} (he : e < 11) : stAt hX0 hVal e = hSt e := by
  rcases eleven he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem hX0_acc {e : Nat} (he : e < 11) : hX0.acc e = accOf (hX0.th e) (hSt e) := rfl

theorem hX0_graph : HPGraph hX0 hVal hRf hMo hSc where
  hX := hX0_ok
  acc e he := by rw [hX0_acc he, hX0_st he]
  rf_load e a he hacc hat hw := by
    have he' : e < 11 := he
    rw [hX0_acc he'] at hacc
    rcases eleven he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hX0, hSt, accOf, hzA, headA, dataA] at hacc <;> subst hacc <;> simp at hat hw
    · exact Or.inr ⟨10, hzA 1 true, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨1, headA true, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sw e w he hrf := by
    simp only [hRf] at hrf
    split at hrf
    · cases hrf; rename_i h; subst h; exact Or.inl ⟨rfl, rfl⟩
    · split at hrf
      · cases hrf; rename_i h; subst h; exact Or.inr ⟨rfl, rfl⟩
      · cases hrf
  mo_asym a b h := by simp only [hMo] at *; omega
  mo_po a b x y ha hb hx hy wx wy ax ay bl ol hp := by
    have ha' : a < 11 := ha
    have hb' : b < 11 := hb
    rw [hX0_acc ha'] at hx; rw [hX0_acc hb'] at hy
    simp only [hX0, Exec.po] at hp
    rcases eleven ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hX0, hSt, accOf, hzA, headA, dataA] at hx <;> subst hx <;> simp at wx ax <;>
    rcases eleven hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hX0, hSt, accOf, hzA, headA, dataA] at hy <;> subst hy <;> simp at wy ay bl ol hp <;>
      simp [hMo]
  sc_total f g hf hg ff fg ne := by
    have hf' : f < 11 := hf
    have hg' : g < 11 := hg
    rw [hX0_st hf'] at ff; rw [hX0_st hg'] at fg
    rcases eleven hf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hSt, isFence] at ff <;>
    rcases eleven hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hSt, isFence] at fg ne <;> simp [hSc]
  fence w f g r x y hw hf hg hr ax wx atx ay wy aty bl ol ff fg pwf hsc pgr := by
    obtain ⟨rfl, rfl⟩ := hsc
    have hw' : w < 11 := hw
    have hr' : r < 11 := hr
    simp only [hX0, Exec.po] at pwf pgr
    rw [hX0_acc hw'] at ax; rw [hX0_acc hr'] at ay
    have w6 : w = 6 := by
      by_cases h0 : w < 6 <;> simp [h0] at pwf <;> omega
    have r4 : r = 4 ∨ r = 5 := by
      by_cases h0 : r < 6 <;> simp [h0] at pgr <;> omega
    subst w6
    rcases r4 with rfl | rfl
    · exact ⟨10, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · simp [hX0, hSt, accOf, dataA] at ay; subst ay; simp at aty

/-- The theorems apply to this execution: its read of the node (event 9)
    happens before its free (event 5), and it has no data race. -/
example : hX0.hb 9 5 :=
  hp_read_before_free hX0_graph (by decide) (by decide) (by decide) (hX0_st (by decide))
    (hX0_st (by decide))

end Storage.Hazard
