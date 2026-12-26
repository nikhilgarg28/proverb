/-
Hazard pointers with address reuse (ABA), under weak memory with seq_cst fences.

One address (the node `n`, address 1, data cell in block 1) is allocated,
published, unlinked and freed again and again. Threads `0..nr-1` are its
successive allocations (generations); the other threads are readers.

  reader t (loops):  hz[t] := n;  fence(sc);  v := head;
                     if v = n { read n.data;  re-check head (the pop's CAS) };
                     hz[t] := null
  generation g:      (allocated);  write n.data;  head := n;  head := null;
                     loop { fence(sc); scan hz[..]; if no slot holds n { free n; stop } }

All atomic stores are release and all atomic loads acquire. Freeing is a
plain write of `n.data`.

The graph assumptions (`HPGraph`) are `Hazard`'s RC11 facts plus two:
the allocator's contract (generation `g + 1` starts only after `g`'s free,
which happens before it: `handoff`) and RC11 read coherence (`coh`).

Which generation a load saw is decided by the store it read (`genOf`),
not by the value: every generation publishes the same address. Each
generation's publishing store deposits one piece per possible load; the
step before its free takes back every piece returned by a load that
validated against it, and every piece no such load took; the free hands
the whole node to the next generation.

Results: `hp_drf` (no data race), `hp_read_before_free` (a validated read
happens before its own generation's free), `reads_own_generation` (and
after that generation's initialization, before the next one's), and
`aba_same_generation` (a re-check that returns `n` read the same
generation's publish). `cX_graph` shows the assumptions can all hold, with
a reader that reads in two generations.
-/
import Storage.FenceLog

namespace Storage.Reuse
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
  | rP | rF | rL | rR | rK | rC
  | bA | b0 | b1 | b2 | b3 | b4 (j : Nat) (seen : Bool) | b5 | b6
  deriving DecidableEq

/-- Threads `0..nr-1` are the successive allocations (generations) of the
    node's memory; the others are readers. -/
def start (nr t : Nat) : St := if t < nr then .bA else .rP

def next (nt : Nat) : St → Nat → St
  | .rP, _ => .rF
  | .rF, _ => .rL
  | .rL, v => if v = 1 then .rR else .rC
  | .rR, _ => .rK
  | .rK, _ => .rC
  | .rC, _ => .rP
  | .bA, _ => .b0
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
  | .rK => some (headA false)
  | .rC => some (hzA t true)
  | .bA => none
  | .b0 => some (dataA true)
  | .b1 => some (headA true)
  | .b2 => some (headA true)
  | .b3 => none
  | .b4 j _ => some (hzA j false)
  | .b5 => some (dataA true)
  | .b6 => none

/-- The value an atomic store writes (the node's address is 1, in every generation). -/
def wvOf : St → Nat
  | .rP => 1
  | .b1 => 1
  | _ => 0

def isFence : St → Bool
  | .rF => true
  | .b3 => true
  | _ => false

def isR : St → Bool
  | .rP | .rF | .rL | .rR | .rK | .rC => true
  | _ => false

section
variable (X : Exec) (nr : Nat) (val : Nat → Nat)

def ctl (t : Nat) : Nat → St
  | 0 => start nr t
  | j + 1 => next X.nt (ctl t j) (val (X.id t j))

def stAt (e : Nat) : St := ctl X nr val (X.th e) (X.ix e)

/-- The facts every RC11 execution graph of the program satisfies. The
    one addition to `Hazard`: the allocator's contract. A generation
    starts only once the previous one has freed the memory, and the free
    happens before the new allocation (`handoff`). -/
structure HPGraph (rf : Nat → Option Nat) (mo sc : Nat → Nat → Prop) : Prop where
  hX : X.ok
  nr_pos : 0 < nr
  nr_le : nr ≤ X.nt
  handoff : ∀ g, g + 1 < nr → 0 < X.len (g + 1) →
    ∃ k, k < X.len g ∧ ctl X nr val g k = .b5 ∧ X.sw (X.id g k) (X.id (g + 1) 0)
  acc : ∀ e, e < X.N → X.acc e = accOf (X.th e) (stAt X nr val e)
  rf_load : ∀ e a, e < X.N → X.acc e = some a → a.atomic = true → a.write = false →
    (rf e = none ∧ val e = 0) ∨
    ∃ w b, rf e = some w ∧ w < X.N ∧ X.acc w = some b ∧ b.write = true ∧ b.atomic = true ∧
      b.blk = a.blk ∧ b.off = a.off ∧ val e = wvOf (stAt X nr val w)
  sw : ∀ e w, e < X.N → rf e = some w → X.sw w e
  mo_asym : ∀ a b, mo a b → ¬ mo b a
  mo_po : ∀ a b x y, a < X.N → b < X.N → X.acc a = some x → X.acc b = some y →
    x.write = true → y.write = true → x.atomic = true → y.atomic = true →
    x.blk = y.blk → x.off = y.off → X.po a b → mo a b
  sc_total : ∀ f g, f < X.N → g < X.N → isFence (stAt X nr val f) = true →
    isFence (stAt X nr val g) = true → f ≠ g → sc f g ∨ sc g f
  fence : ∀ w f g r x y, w < X.N → f < X.N → g < X.N → r < X.N →
    X.acc w = some x → x.write = true → x.atomic = true →
    X.acc r = some y → y.write = false → y.atomic = true → x.blk = y.blk → x.off = y.off →
    isFence (stAt X nr val f) = true → isFence (stAt X nr val g) = true →
    X.po w f → sc f g → X.po g r → ∃ w', rf r = some w' ∧ (w' = w ∨ mo w w')
  /-- Read coherence (RC11's `hb ; eco` irreflexive, specialized): a load
      does not read a store that is overwritten, in happens-before, by a
      store to the same cell that happens before the load. -/
  coh : ∀ r w w' x y, r < X.N → rf r = some w → X.acc w = some x → X.acc w' = some y →
    y.write = true → y.atomic = true → x.blk = y.blk → x.off = y.off →
    X.hb w w' → X.hb w' r → False
end

/-! ### The Stake flow's ingredients -/

section Defs
variable (X : Exec) (nr : Nat) (val : Nat → Nat)

/-- A validating load: a reader's load of `head` that returned `n`. -/
def V (r : Nat) : Prop := r < X.N ∧ nr ≤ X.th r ∧ stAt X nr val r = .rL ∧ val r = 1

/-- The hazard reset three steps after a load, and the load three steps before a reset. -/
def Cof (r : Nat) : Nat := X.id (X.th r) (X.ix r + 3)
def Lof (c : Nat) : Nat := X.id (X.th c) (X.ix c - 3)

/-- A hazard reset right after a read of the node: it returns a piece. -/
def Cret (c : Nat) : Prop :=
  c < X.N ∧ nr ≤ X.th c ∧ stAt X nr val c = .rC ∧ 1 ≤ X.ix c ∧
    stAt X nr val (X.id (X.th c) (X.ix c - 1)) = .rK

/-- A generation's step right before its free. -/
def isW (e : Nat) : Prop :=
  e < X.N ∧ X.th e < nr ∧ X.ix e + 1 < X.len (X.th e) ∧ ctl X nr val (X.th e) (X.ix e + 1) = .b5

/-- The generation has collected every piece (it is at or past the step before its free). -/
def done (e : Nat) : Prop :=
  ∃ k, k ≤ X.ix e + 1 ∧ k < X.len (X.th e) ∧ ctl X nr val (X.th e) k = .b5

/-- The generation has freed the memory (it is at or past its free). -/
def freed (e : Nat) : Prop := ∃ k, k ≤ X.ix e ∧ ctl X nr val (X.th e) k = .b5

/-- A free that hands the memory to the next generation. -/
def isFree (m : Nat) : Prop := m < X.N ∧ X.th m + 1 < nr ∧ stAt X nr val m = .b5
end Defs

def piece (r : Nat) : Pc := ⟨fun i => if i = r then 1 else 0⟩
def full : Pc := ⟨fun _ => 1⟩

section Defs2
variable (X : Exec) (nr : Nat) (val : Nat → Nat) (rf : Nat → Option Nat)

/-- The generation whose publishing store a load read. -/
def genOf (r : Nat) : Nat := X.th ((rf r).getD 0)

/-- Generation `g`'s publishing store exists. -/
def hasB1 (g : Nat) : Prop := g < nr ∧ g < X.nt ∧ 2 < X.len g

/-- Message `enc g r` is piece `r` of generation `g`'s publishing store. -/
def enc (g r : Nat) : Nat := X.N + X.N * g + r

/-- Each publishing store hands out one piece per possible key (every
    event number), whatever happens later. -/
def stat (i : Nat) : Nat := if i < X.N then 1 else 0
def rest : Pc := ⟨fun i => 1 - stat X i⟩

/-- Where piece `i` reaches generation `g`'s step before its free: through
    the reset of a load that validated against `g`, or straight from `g`'s
    publishing store. -/
noncomputable def wTarget (g i : Nat) : Nat :=
  if V X nr val i ∧ genOf X rf i = g then Cof X i else enc X g i

/-- What generation `g`'s step before its free withdraws: every piece
    returned by a load that validated against `g`, and every piece of `g`'s
    publishing store that no load of `g` took. -/
def wW (g m : Nat) : Prop :=
  if m < X.N then Cret X nr val m ∧ genOf X rf (Lof X m) = g
  else (m - X.N) / X.N = g ∧ ¬ (V X nr val ((m - X.N) % X.N) ∧ genOf X rf ((m - X.N) % X.N) = g)

/-- An event's own message: a hazard reset returns its piece; a free hands
    the whole node to the next generation. -/
noncomputable def own (c : Nat) : Pc :=
  if Cret X nr val c then piece (Lof X c) else if isFree X nr val c then full else empty

/-- A generation's first step (other than the first generation's). -/
def isA (e : Nat) : Prop := X.th e < nr ∧ X.ix e = 0 ∧ 0 < X.th e

/-- The Stake flow. Messages `0..N-1` are the events' own; message
    `enc g r` is piece `r` of generation `g`'s publishing store, deposited
    for every `r` whatever happens later. A load that validates withdraws
    its piece from the generation it read; a generation's step before its
    free withdraws every piece that came back or was never taken; its free
    hands the whole node to the next generation's first step. -/
noncomputable def hpFlow : Flow Pc where
  init t := if t = 0 then full else empty
  post e := if X.th e < nr then
      (if freed X nr val e then (if X.th e + 1 < nr then empty else full)
       else if X.ix e ≤ 1 ∨ done X nr val e then full else rest X)
    else if stAt X nr val e = .rL ∧ val e = 1 then piece e
    else if stAt X nr val e = .rR then piece (X.id (X.th e) (X.ix e - 1))
    else if stAt X nr val e = .rK then piece (X.id (X.th e) (X.ix e - 2)) else empty
  M := X.N + X.N * X.nt
  msrc m := if m < X.N then m else X.id ((m - X.N) / X.N) 2
  dep m := if m < X.N then own X nr val m
    else if hasB1 X nr ((m - X.N) / X.N) then piece ((m - X.N) % X.N) else empty
  wd e := if V X nr val e then [enc X (genOf X rf e) e]
    else if isW X nr val e then
      (List.range (X.N + X.N * X.nt)).filter (fun m => decide (wW X nr val rf (X.th e) m))
    else if isA X nr e then
      (List.range X.N).filter (fun m => decide (isFree X nr val m ∧ X.th m + 1 = X.th e))
    else []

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
theorem inv_rK {nt v : Nat} {s : St} (h : next nt s v = .rK) : s = .rR := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_rC {nt v : Nat} {s : St} (h : next nt s v = .rC) : s = .rK ∨ (s = .rL ∧ v ≠ 1) := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_bA {nt v : Nat} {s : St} (h : next nt s v = .bA) : False := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_b0 {nt v : Nat} {s : St} (h : next nt s v = .b0) : s = .bA := by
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
variable {X : Exec} {nr : Nat} {val : Nat → Nat}

theorem ctl_succ (t k : Nat) : ctl X nr val t (k + 1) = next X.nt (ctl X nr val t k) (val (X.id t k)) := rfl

theorem ctl_R {t : Nat} (ht : nr ≤ t) : ∀ k, isR (ctl X nr val t k) = true := by
  have : ¬ t < nr := by omega
  intro k
  induction k with
  | zero => simp [ctl, start, this, isR]
  | succ k ih => rw [ctl_succ]; exact next_R _ _ _ ih

variable {g : Nat}

theorem ctl_B (hg : g < nr) : ∀ k, isR (ctl X nr val g k) = false := by
  intro k
  induction k with
  | zero => simp [ctl, start, hg, isR]
  | succ k ih => rw [ctl_succ]; exact next_B _ _ _ ih

theorem ctlg_0 (hg : g < nr) : ctl X nr val g 0 = .bA := by simp [ctl, start, hg]
theorem ctlg_1 (hg : g < nr) : ctl X nr val g 1 = .b0 := by rw [ctl_succ, ctlg_0 hg]; rfl
theorem ctlg_2 (hg : g < nr) : ctl X nr val g 2 = .b1 := by rw [ctl_succ, ctlg_1 hg]; rfl
theorem ctlg_3 (hg : g < nr) : ctl X nr val g 3 = .b2 := by rw [ctl_succ, ctlg_2 hg]; rfl

theorem ctlg_b0 (hg : g < nr) {k : Nat} (h : ctl X nr val g k = .b0) : k = 1 := by
  rcases k with _ | _ | k
  · simp [ctlg_0 hg] at h
  · rfl
  · rw [ctl_succ] at h; have := inv_b0 h; rw [ctl_succ] at this; exact (inv_bA this).elim

theorem ctlg_b1 (hg : g < nr) {k : Nat} (h : ctl X nr val g k = .b1) : k = 2 := by
  rcases k with _ | k
  · simp [ctlg_0 hg] at h
  · rw [ctl_succ] at h; have := ctlg_b0 hg (inv_b1 h); omega

theorem ctlg_b2 (hg : g < nr) {k : Nat} (h : ctl X nr val g k = .b2) : k = 3 := by
  rcases k with _ | k
  · simp [ctlg_0 hg] at h
  · rw [ctl_succ] at h; have := ctlg_b1 hg (inv_b2 h); omega

theorem ctlg_bA (hg : g < nr) {k : Nat} (h : ctl X nr val g k = .bA) : k = 0 := by
  rcases k with _ | k
  · rfl
  · rw [ctl_succ] at h; exact (inv_bA h).elim

/-- Where a generation's loop states can occur. -/
theorem ctl_late (hg : g < nr) : ∀ k, (ctl X nr val g k = .b3 → 4 ≤ k) ∧
    (∀ j sn, ctl X nr val g k = .b4 j sn → 5 ≤ k ∧ 1 ≤ j ∧ j < X.nt) ∧
    (ctl X nr val g k = .b5 → 5 ≤ k) := by
  intro k
  induction k with
  | zero => simp [ctlg_0 hg]
  | succ k ih =>
    obtain ⟨i3, i4, _⟩ := ih
    rw [ctl_succ]
    refine ⟨fun h => ?_, fun j sn h => ?_, fun h => ?_⟩
    · rcases inv_b3 h with e | ⟨j, sn, e, _⟩
      · have := ctlg_b2 hg e; omega
      · have := (i4 j sn e).1; omega
    · rcases inv_b4 h with ⟨e, h1, hj, _⟩ | ⟨j0, sn0, e, h1, hj, _⟩
      · have := i3 e; omega
      · have := i4 j0 sn0 e; omega
    · rcases inv_b5 h with ⟨e, _⟩ | ⟨j0, sn0, e, _⟩
      · have := i3 e; omega
      · have := (i4 j0 sn0 e).1; omega

theorem ctl_b4 (hg : g < nr) {k j : Nat} {sn : Bool} (h : ctl X nr val g k = .b4 j sn) :
    5 ≤ k ∧ 1 ≤ j ∧ j < X.nt :=
  (ctl_late hg k).2.1 j sn h

/-- A scan load with nothing seen so far sits `j` steps after a fence, and
    every earlier load of its round read a value other than `n`. -/
theorem round_back (hg : g < nr) : ∀ j k, 1 ≤ j → ctl X nr val g k = .b4 j false →
    j ≤ k ∧ ctl X nr val g (k - j) = .b3 ∧
    ∀ i, 1 ≤ i → i < j → ctl X nr val g (k - j + i) = .b4 i false ∧ val (X.id g (k - j + i)) ≠ 1 := by
  intro j
  induction j with
  | zero => intro _ _ h; omega
  | succ j ih =>
    intro k _ h
    have k4 := (ctl_b4 hg h).1
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [ctl_succ] at h
    rcases inv_b4 h with ⟨e, _, hj, _⟩ | ⟨j0, sn0, e, _, hj, hsn⟩
    · have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨by omega, by simpa using e, fun i h1 h2 => by omega⟩
    · have hj0 : j0 = j := by omega
      subst hj0
      have hs : sn0 = false ∧ val (X.id g k') ≠ 1 := by
        cases sn0
        · simp only [Bool.false_or] at hsn
          exact ⟨rfl, fun hv => by simp [hv] at hsn⟩
        · simp at hsn
      have j1 := (ctl_b4 hg e).2.1
      obtain ⟨_, hb, hall⟩ := ih k' j1 (by rw [e, hs.1])
      refine ⟨by omega, by rw [show k' + 1 - (j0 + 1) = k' - j0 by omega]; exact hb, fun i i1 i2 => ?_⟩
      rw [show k' + 1 - (j0 + 1) = k' - j0 by omega]
      by_cases hi : i = j0
      · subst hi
        rw [show k' - i + i = k' by omega, e, hs.1]; exact ⟨rfl, hs.2⟩
      · exact hall i i1 (by omega)

/-- A free sits right after a whole round of scans that saw no slot holding `n`. -/
theorem free_round (hg : g < nr) (hn : 1 ≤ X.nt) {k : Nat} (h : ctl X nr val g k = .b5) :
    X.nt ≤ k ∧ ctl X nr val g (k - X.nt) = .b3 ∧
    ∀ i, 1 ≤ i → i < X.nt → ctl X nr val g (k - X.nt + i) = .b4 i false ∧
      val (X.id g (k - X.nt + i)) ≠ 1 := by
  have k4 := (ctl_late hg k).2.2 h
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [ctl_succ] at h
  rcases inv_b5 h with ⟨e, h1⟩ | ⟨j, sn, e, h1, hs, hv⟩
  · have hn1 : X.nt = 1 := by omega
    rw [hn1]; exact ⟨by omega, by simpa using e, fun i _ _ => by omega⟩
  · have j1 := (ctl_b4 hg e).2
    have hjn : j = X.nt - 1 := by omega
    subst hs
    obtain ⟨_, hb, hall⟩ := round_back (X := X) (val := val) hg j k' j1.1 e
    refine ⟨by omega, by rw [show k' + 1 - X.nt = k' - j by omega]; exact hb, fun i i1 i2 => ?_⟩
    rw [show k' + 1 - X.nt = k' - j by omega]
    by_cases hi : i = j
    · subst hi; rw [show k' - i + i = k' by omega, e]; exact ⟨rfl, hv⟩
    · exact hall i i1 (by omega)

theorem after_b5 {k : Nat} (h : ctl X nr val g k = .b5) : ∀ j, ctl X nr val g (k + j + 1) = .b6 := by
  intro j
  induction j with
  | zero => rw [ctl_succ, h]; rfl
  | succ j ih => rw [show k + (j + 1) + 1 = (k + j + 1) + 1 by omega, ctl_succ, ih]; rfl

theorem b5_unique {k k' : Nat} (h : ctl X nr val g k = .b5) (h' : ctl X nr val g k' = .b5) : k = k' := by
  rcases Nat.lt_trichotomy k k' with l | l | l
  · have := after_b5 h (k' - k - 1); rw [show k + (k' - k - 1) + 1 = k' by omega, h'] at this; cases this
  · exact l
  · have := after_b5 h' (k - k' - 1); rw [show k' + (k - k' - 1) + 1 = k by omega, h] at this; cases this

variable {t : Nat}

theorem r_back_L (ht : nr ≤ t) (h : ctl X nr val t k = .rL) :
    2 ≤ k ∧ ctl X nr val t (k - 1) = .rF ∧ ctl X nr val t (k - 2) = .rP := by
  have nt : ¬ t < nr := by omega
  rcases k with _ | _ | k
  · simp [ctl, start, nt] at h
  · rw [ctl_succ] at h; have := inv_rL h; simp [ctl, start, nt] at this
  · rw [ctl_succ] at h
    have h1 := inv_rL h
    rw [ctl_succ] at h1
    have h2 := inv_rF h1
    refine ⟨by omega, ?_, ?_⟩
    · show ctl X nr val t (k + 1) = .rF; rw [ctl_succ]; exact h1
    · show ctl X nr val t k = .rP; exact h2

theorem r_back_R (h : ctl X nr val t k = .rR) (ht : nr ≤ t) :
    1 ≤ k ∧ ctl X nr val t (k - 1) = .rL ∧ val (X.id t (k - 1)) = 1 := by
  have nt : ¬ t < nr := by omega
  rcases k with _ | k
  · simp [ctl, start, nt] at h
  · rw [ctl_succ] at h
    exact ⟨by omega, (inv_rR h).1, (inv_rR h).2⟩

theorem r_back_K (h : ctl X nr val t k = .rK) (ht : nr ≤ t) :
    1 ≤ k ∧ ctl X nr val t (k - 1) = .rR := by
  have nt : ¬ t < nr := by omega
  rcases k with _ | k
  · simp [ctl, start, nt] at h
  · rw [ctl_succ] at h
    exact ⟨by omega, inv_rK h⟩

theorem r_back_C (ht : nr ≤ t) (h : ctl X nr val t k = .rC) :
    1 ≤ k ∧ (ctl X nr val t (k - 1) = .rK ∨ (ctl X nr val t (k - 1) = .rL ∧ val (X.id t (k - 1)) ≠ 1)) := by
  have nt : ¬ t < nr := by omega
  rcases k with _ | k
  · simp [ctl, start, nt] at h
  · rw [ctl_succ] at h
    exact ⟨by omega, inv_rC h⟩

end Ctl



/-! ### Events, accesses and sources -/

section Facts
variable {X : Exec} {nr : Nat} {val : Nat → Nat} {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop}

theorem stAt_id (hX : X.ok) {t j : Nat} (ht : t < X.nt) (hj : j < X.len t) :
    stAt X nr val (X.id t j) = ctl X nr val t j := by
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

/-- Every atomic store is a hazard store of a reader or a `head` store of a generation. -/
theorem store_cases (G : HPGraph X nr val rf mo sc) {w : Nat} {b : Access} (wN : w < X.N)
    (hb : X.acc w = some b) (hw : b.write = true) (ha : b.atomic = true) :
    (nr ≤ X.th w ∧ (stAt X nr val w = .rP ∨ stAt X nr val w = .rC) ∧ b.blk = 0 ∧ b.off = X.th w + 1) ∨
    (X.th w < nr ∧ (stAt X nr val w = .b1 ∨ stAt X nr val w = .b2) ∧ b.blk = 0 ∧ b.off = 0) := by
  rw [G.acc w wN] at hb
  by_cases ht : X.th w < nr
  · have hB : isR (stAt X nr val w) = false := by unfold stAt; exact ctl_B ht _
    generalize stAt X nr val w = s at hB hb ⊢
    cases s <;> simp [isR, accOf, hzA, headA, dataA] at hB hb <;> subst hb <;> simp_all
  · have hR : isR (stAt X nr val w) = true := ctl_R (by omega) _
    generalize stAt X nr val w = s at hR hb ⊢
    cases s <;> simp [isR, accOf, hzA, headA, dataA] at hR hb <;> subst hb <;> simp_all

/-- A load of `head` that returns `n` reads some generation's publishing
    store (its third step). Which one is a fact about the execution (`rf`),
    not about the value read: every generation publishes the same address. -/
theorem head_src (G : HPGraph X nr val rf mo sc) {r : Nat} (rN : r < X.N)
    (hacc : X.acc r = some (headA false)) (rv : val r = 1) :
    rf r = some (X.id (genOf X rf r) 2) ∧ genOf X rf r < nr ∧ genOf X rf r < X.nt ∧
      2 < X.len (genOf X rf r) ∧ X.id (genOf X rf r) 2 < X.N := by
  rcases G.rf_load r _ rN hacc rfl rfl with ⟨_, h0⟩ | ⟨w, b, hrf, wN, hb, bw, ba, bblk, boff, hv⟩
  · rw [rv] at h0; cases h0
  · have hX := G.hX
    have gw : genOf X rf r = X.th w := by unfold genOf; rw [hrf]; rfl
    rw [gw]
    rcases store_cases G wN hb bw ba with ⟨_, hs, _, ho⟩ | ⟨ht, hs, _, _⟩
    · simp [headA] at boff; omega
    · rcases hs with hs | hs
      · have hk : X.ix w = 2 := by
          unfold stAt at hs; exact ctlg_b1 ht hs
        have hid : X.id (X.th w) 2 = w := by rw [← hk]; exact hX.id_th w wN
        have hl := hX.ix_lt w wN
        rw [hk] at hl
        exact ⟨by rw [hrf, hid], ht, hX.th_lt w wN, hl, by rw [hid]; exact wN⟩
      · rw [rv, hs] at hv; cases hv

/-- The same for a validating load. -/
theorem vsrc (G : HPGraph X nr val rf mo sc) {r : Nat} (hr : V X nr val r) :
    rf r = some (X.id (genOf X rf r) 2) ∧ genOf X rf r < nr ∧ genOf X rf r < X.nt ∧
      2 < X.len (genOf X rf r) ∧ X.id (genOf X rf r) 2 < X.N := by
  obtain ⟨rN, rth, rst, rv⟩ := hr
  have hacc : X.acc r = some (headA false) := by rw [G.acc r rN]; unfold stAt; unfold stAt at rst; rw [rst]; rfl
  exact head_src G rN hacc rv

/-- A returned hazard (a `rC` right after a read of the node) comes from a validating load. -/
theorem cret_v (G : HPGraph X nr val rf mo sc) {c : Nat} (hc : Cret X nr val c) :
    V X nr val (Lof X c) ∧ Cof X (Lof X c) = c ∧ 3 ≤ X.ix c := by
  have hX := G.hX
  obtain ⟨cN, cth, cst, c1, cK⟩ := hc
  have ht := hX.th_lt c cN
  have hl := hX.ix_lt c cN
  have cK' : ctl X nr val (X.th c) (X.ix c - 1) = .rK := by
    rw [← stAt_id hX ht (by omega)]; exact cK
  obtain ⟨k1, cR'⟩ := r_back_K cK' cth
  obtain ⟨k2, cL, cv⟩ := r_back_R cR' cth
  have k3 : 3 ≤ X.ix c := by omega
  have e3 : X.ix c - 1 - 1 - 1 = X.ix c - 3 := by omega
  rw [e3] at cL cv
  unfold Lof
  have lN := hX.id_lt _ _ ht (show X.ix c - 3 < X.len (X.th c) by omega)
  refine ⟨⟨lN, ?_, ?_, cv⟩, ?_, k3⟩
  · rw [hX.th_id _ _ ht (by omega)]; exact cth
  · rw [stAt_id hX ht (by omega)]; exact cL
  · unfold Cof
    rw [hX.th_id _ _ ht (by omega), hX.ix_id _ _ ht (by omega), show X.ix c - 3 + 3 = X.ix c by omega]
    exact hX.id_th c cN

/-- The fence facts in the generic form of `FenceLog`. -/
theorem HPGraph.scF (G : HPGraph X nr val rf mo sc) :
    FenceLog.SCFences X rf mo sc (fun e => isFence (stAt X nr val e) = true) where
  total f g fN gN hf hg hne := G.sc_total f g fN gN hf hg hne
  rule w f g r wN fN gN rN hwr hf hg h1 h2 h3 := by
    obtain ⟨x, y, hx, xw, xa, hy, yw, ya, hb, ho⟩ := hwr
    exact G.fence w f g r x y wN fN gN rN hx xw xa hy yw ya hb ho hf hg h1 h2 h3

/-- The reader's side: a load that validated against generation `g` (read
    its publishing store) cannot see `g`'s unlink, which follows the
    publishing store in `g`'s program order. -/
theorem reader_side (G : HPGraph X nr val rf mo sc) {r : Nat} (hr : V X nr val r)
    (l3 : 3 < X.len (genOf X rf r)) : ¬ FenceLog.sees rf mo r (X.id (genOf X rf r) 3) := by
  have hX := G.hX
  obtain ⟨hsrc, hg, z, l2, B1N⟩ := vsrc G hr
  generalize genOf X rf r = g at hsrc hg z l2 B1N l3 ⊢
  intro ⟨w', hrf, hw'⟩
  have B2N : X.id g 3 < X.N := hX.id_lt _ _ z l3
  have aB2 : X.acc (X.id g 3) = some (headA true) := by
    rw [G.acc _ B2N]; show accOf (X.th (X.id g 3)) (stAt X nr val (X.id g 3)) = _
    rw [stAt_id hX z l3, ctlg_3 hg]; rfl
  rw [hsrc] at hrf; cases hrf
  have aB1 : X.acc (X.id g 2) = some (headA true) := by
    rw [G.acc _ B1N]; show accOf (X.th (X.id g 2)) (stAt X nr val (X.id g 2)) = _
    rw [stAt_id hX z l2, ctlg_2 hg]; rfl
  rcases hw' with h | h
  · have := congrArg X.ix h
    rw [hX.ix_id _ _ z l3, hX.ix_id _ _ z l2] at this; cases this
  · have m := G.mo_po _ _ _ _ B1N B2N aB1 aB2 rfl rfl rfl rfl rfl rfl (po_id hX z l2 l3 (by omega))
    exact absurd h (G.mo_asym _ _ m)

/-- The reader's certificate for its own hazard cell: a load of `hz[t]`
    that sees round `k`'s hazard store and returns something other than
    `n` read a later reset (reader `t` alone writes `hz[t]`), so round
    `k`'s reset exists and happens before that load. Only reader `t`'s
    own events and the load appear. -/
theorem hazard_cert (G : HPGraph X nr val rf mo sc) {t k S : Nat} (ht : t < X.nt) (rth : nr ≤ t)
    (hk : k < X.len t) (rst' : ctl X nr val t k = .rL) (rv : val (X.id t k) = 1)
    (k2 : 2 ≤ k) (cF : ctl X nr val t (k - 1) = .rF) (cP : ctl X nr val t (k - 2) = .rP)
    (SN : S < X.N) (aS : X.acc S = some (hzA t false)) (cSv : val S ≠ 1)
    (hs : FenceLog.sees rf mo S (X.id t (k - 2))) :
    k + 3 < X.len t ∧ ctl X nr val t (k + 2) = .rK ∧ X.hb (X.id t (k + 3)) S := by
  have hX := G.hX
  have hs' := hs
  obtain ⟨w', hrf, hw'⟩ := hs
  have lP : k - 2 < X.len t := by omega
  let P := X.id t (k - 2)
  have PN : P < X.N := hX.id_lt _ _ ht lP
  have aP : X.acc P = some (hzA t true) := by
    rw [G.acc P PN]; show accOf (X.th P) (stAt X nr val (X.id t (k - 2))) = _
    rw [stAt_id hX ht lP, cP]; simp only [P]; rw [hX.th_id _ _ ht lP]; rfl
  rcases G.rf_load S _ SN aS rfl rfl with ⟨h0, _⟩ | ⟨w, b, hrf2, wN, hb, bw, ba, bblk, boff, hv⟩
  · rw [hrf] at h0; cases h0
  rw [hrf] at hrf2; cases hrf2
  -- classify the store the load read
  have wt : X.th w' = t ∧ stAt X nr val w' = .rC := by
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
  have stw : ctl X nr val t (X.ix w') = .rC := by rw [← stAt_id hX ht wl, wid]; exact wst
  have neP : w' ≠ P := by
    intro h; rw [h] at stw; simp only [P] at stw
    have : ctl X nr val t (k - 2) = ctl X nr val t (X.ix (X.id t (k - 2))) := by rw [hX.ix_id _ _ ht lP]
    rw [← this, cP] at stw; cases stw
  have ixP : X.ix P = k - 2 := hX.ix_id _ _ ht lP
  have gt : k - 2 < X.ix w' := by
    have := FenceLog.single_writer (X := X) G.mo_asym hs' hrf neP
      (fun h => G.mo_po w' P _ _ wN PN hb aP bw rfl ba rfl (by rw [bblk]; rfl) (by rw [boff]; simp [hzA])
        (by rw [← wid]; rw [ixP] at h; exact po_id hX ht wl lP h))
      (by intro h; rw [ixP] at h; exact neP (by rw [← wid, h]))
    rw [ixP] at this; exact this
  have c1 : ctl X nr val t (k + 1) = .rR := by
    rw [ctl_succ, rst']; simp only [next]; rw [if_pos rv]
  have c2 : ctl X nr val t (k + 2) = .rK := by
    rw [ctl_succ, c1]; rfl
  have ge : k + 3 ≤ X.ix w' := by
    rcases (by omega : X.ix w' = k - 1 ∨ X.ix w' = k ∨ X.ix w' = k + 1 ∨ X.ix w' = k + 2 ∨
        k + 3 ≤ X.ix w') with h | h | h | h | h
    · rw [h, cF] at stw; cases stw
    · rw [h, rst'] at stw; cases stw
    · rw [h, c1] at stw; cases stw
    · rw [h, c2] at stw; cases stw
    · exact h
  refine ⟨by omega, c2, ?_⟩
  -- cumulativity: the reset is at or before (in program order) the store the load read
  apply FenceLog.cert_hb G.sw SN wN hrf
  rcases Nat.lt_or_eq_of_le ge with h | h
  · refine Or.inr ⟨hX.id_lt _ _ ht (by omega), ?_⟩
    rw [← wid]; exact po_id hX ht (by omega) wl h
  · exact Or.inl (by rw [h, wid])

/-- The fence argument: when generation `g` has decided to free (it is at
    the step before its free), every load that validated against `g` has
    its hazard reset, and the reset happens before that step. The one
    cross-thread step is `dekker`; the rest is `reader_side` and
    `hazard_cert`. -/
theorem fence_lemma (G : HPGraph X nr val rf mo sc) {r W : Nat} (hr : V X nr val r) (hW : isW X nr val W)
    (hgen : genOf X rf r = X.th W) :
    X.ix r + 3 < X.len (X.th r) ∧
    Cof X r < X.N ∧ Cret X nr val (Cof X r) ∧ Lof X (Cof X r) = r ∧ X.hb (Cof X r) W := by
  have hX := G.hX
  have hr0 := hr
  obtain ⟨rN, rth, rst, rv⟩ := hr
  obtain ⟨WN, Wth, Wlen, Wst⟩ := hW
  have z : X.th W < X.nt := hX.th_lt W WN
  have Wid : X.id (X.th W) (X.ix W) = W := hX.id_th W WN
  have ht : X.th r < X.nt := hX.th_lt r rN
  have hk : X.ix r < X.len (X.th r) := hX.ix_lt r rN
  have rid : X.id (X.th r) (X.ix r) = r := hX.id_th r rN
  have rs := reader_side G hr0
  rw [hgen] at rs
  generalize X.th W = g at z Wid Wth Wlen Wst rs
  generalize X.th r = t at ht hk rid rth rst ⊢
  generalize X.ix r = k at hk rid rst ⊢
  have rst' : ctl X nr val t k = .rL := by rw [← stAt_id hX ht hk, rid]; exact rst
  obtain ⟨k2, cF, cP⟩ := r_back_L rth rst'
  have nt1 : 1 ≤ X.nt := by omega
  have tnt : t < X.nt := ht
  have t1 : 1 ≤ t := by have := G.nr_pos; omega
  obtain ⟨hnk, cB, cS⟩ := free_round (X := X) (val := val) Wth nt1 Wst
  have k3 : 4 ≤ X.ix W + 1 - X.nt := (ctl_late Wth _).1 cB
  -- the reader's events: hazard store, fence, load of `head`
  have lP : k - 2 < X.len t := by omega
  have lF : k - 1 < X.len t := by omega
  let P := X.id t (k - 2)
  let Fr := X.id t (k - 1)
  have PN : P < X.N := hX.id_lt _ _ ht lP
  have FrN : Fr < X.N := hX.id_lt _ _ ht lF
  -- generation `g`'s events: unlink, fence, scan of `hz[t]`
  let kb := X.ix W + 1 - X.nt
  have lb : kb < X.len g := by omega
  have lS : kb + t < X.len g := by omega
  have l3 : 3 < X.len g := by omega
  let B2 := X.id g 3
  let Fb := X.id g kb
  let S := X.id g (kb + t)
  have B2N : B2 < X.N := hX.id_lt _ _ z l3
  have FbN : Fb < X.N := hX.id_lt _ _ z lb
  have SN : S < X.N := hX.id_lt _ _ z lS
  obtain ⟨cSt, cSv⟩ := cS t t1 tnt
  have fFr : isFence (stAt X nr val Fr) = true := by
    show isFence (stAt X nr val (X.id t (k - 1))) = true
    rw [stAt_id hX ht lF, cF]; rfl
  have fFb : isFence (stAt X nr val Fb) = true := by
    show isFence (stAt X nr val (X.id g kb)) = true
    rw [stAt_id hX z lb, cB]; rfl
  have neF : Fr ≠ Fb := by
    intro h
    have := congrArg X.th h
    simp only [Fr, Fb] at this
    rw [hX.th_id _ _ ht lF, hX.th_id _ _ z lb] at this
    omega
  have aP : X.acc P = some (hzA t true) := by
    rw [G.acc P PN]; show accOf (X.th P) (stAt X nr val (X.id t (k - 2))) = _
    rw [stAt_id hX ht lP, cP]; simp only [P]; rw [hX.th_id _ _ ht lP]; rfl
  have aS : X.acc S = some (hzA t false) := by
    rw [G.acc S SN]; show accOf (X.th S) (stAt X nr val (X.id g (kb + t))) = _
    rw [stAt_id hX z lS, cSt]; rfl
  have aB2 : X.acc B2 = some (headA true) := by
    rw [G.acc B2 B2N]; show accOf (X.th B2) (stAt X nr val (X.id g 3)) = _
    rw [stAt_id hX z l3, ctlg_3 Wth]; rfl
  have ar : X.acc r = some (headA false) := by
    rw [G.acc r rN, ← rid]; show accOf _ (stAt X nr val (X.id t k)) = _
    rw [stAt_id hX ht hk, rst']; rfl
  have hpo : X.po Fr r := by rw [← rid]; exact po_id hX ht lF hk (by omega)
  rcases FenceLog.dekker G.scF PN FrN rN B2N FbN SN fFr fFb neF
      (po_id hX ht lP lF (by omega)) hpo (po_id hX z l3 lb (by omega)) (po_id hX z lb lS (by omega))
      ⟨_, _, aP, rfl, rfl, aS, rfl, rfl, rfl, rfl⟩ ⟨_, _, aB2, rfl, rfl, ar, rfl, rfl, rfl, rfl⟩ with h | h
  · -- the scan sees the hazard store: the reader's certificate gives its reset
    obtain ⟨lC, c2, hCS⟩ := hazard_cert G ht rth hk rst' (by rw [rid]; exact rv) k2 cF cP SN aS cSv h
    have CN : X.id t (k + 3) < X.N := hX.id_lt _ _ ht lC
    have hCofE : Cof X r = X.id t (k + 3) := by
      unfold Cof; rw [← rid, hX.th_id _ _ ht hk, hX.ix_id _ _ ht hk]
    rw [hCofE]
    refine ⟨lC, CN, ⟨CN, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hX.th_id _ _ ht lC]; exact rth
    · rw [stAt_id hX ht lC, ctl_succ, c2]; rfl
    · rw [hX.ix_id _ _ ht lC]; omega
    · rw [hX.th_id _ _ ht lC, hX.ix_id _ _ ht lC, show k + 3 - 1 = k + 2 by omega,
        stAt_id hX ht (by omega), c2]
    · unfold Lof; rw [hX.th_id _ _ ht lC, hX.ix_id _ _ ht lC, show k + 3 - 3 = k by omega, rid]
    · rw [← Wid]
      exact hb_po_le hX z (by omega) (show kb + t ≤ X.ix W by omega) hCS
  · -- the validating load sees the unlink: impossible
    exact absurd h (rs l3)

end Facts


/-! ### The flow is valid -/

section FlowProof
variable {X : Exec} {nr : Nat} {val : Nat → Nat} {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop}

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

theorem stat_le (i : Nat) : stat X i ≤ 1 := by unfold stat; split <;> omega

/-! Decoding the messages `enc g r` of the publishing stores. -/

theorem enc_ge (g r : Nat) : ¬ enc X g r < X.N := by unfold enc; omega

theorem enc_decode {g r : Nat} (hr : r < X.N) :
    (enc X g r - X.N) / X.N = g ∧ (enc X g r - X.N) % X.N = r := by
  have hN : 0 < X.N := by omega
  unfold enc
  rw [show X.N + X.N * g + r - X.N = X.N * g + r by omega]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem enc_eq {g r g' r' : Nat} (hr : r < X.N) (hr' : r' < X.N) (h : enc X g r = enc X g' r') :
    g = g' ∧ r = r' := by
  have a := enc_decode (X := X) (g := g) hr
  have b := enc_decode (X := X) (g := g') hr'
  rw [h] at a; exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩

theorem enc_split {m : Nat} (hN : 0 < X.N) (hm : ¬ m < X.N) :
    m = enc X ((m - X.N) / X.N) ((m - X.N) % X.N) ∧ (m - X.N) % X.N < X.N := by
  have := Nat.div_add_mod (m - X.N) X.N
  exact ⟨by unfold enc; omega, Nat.mod_lt _ hN⟩

theorem enc_lt {g r : Nat} (hg : g < X.nt) (hr : r < X.N) : enc X g r < X.N + X.N * X.nt := by
  have : X.N * g + X.N ≤ X.N * X.nt := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hg
  unfold enc; omega

theorem M_pos {m : Nat} (hm : m < X.N + X.N * X.nt) (hm' : ¬ m < X.N) : 0 < X.N := by
  rcases Nat.eq_zero_or_pos X.N with h | h
  · rw [h] at hm; simp at hm
  · exact h

theorem hasB1_of_V (G : HPGraph X nr val rf mo sc) {e : Nat} (hv : V X nr val e) :
    hasB1 X nr (genOf X rf e) := by
  obtain ⟨_, hg, z, l2, _⟩ := vsrc G hv
  exact ⟨hg, z, l2⟩

theorem hasB1_of_W (G : HPGraph X nr val rf mo sc) {e : Nat} (hw : isW X nr val e) :
    hasB1 X nr (X.th e) := by
  obtain ⟨WN, Wth, Wlen, Wst⟩ := hw
  have k5 := (ctl_late Wth _).2.2 Wst
  exact ⟨Wth, G.hX.th_lt e WN, by omega⟩

theorem B1_facts' (hX : X.ok) {g : Nat} (hb : hasB1 X nr g) :
    X.th (X.id g 2) = g ∧ X.ix (X.id g 2) = 2 ∧ X.id g 2 < X.N :=
  ⟨hX.th_id g 2 hb.2.1 hb.2.2, hX.ix_id g 2 hb.2.1 hb.2.2, hX.id_lt g 2 hb.2.1 hb.2.2⟩

theorem own_R {c : Nat} (h : nr ≤ X.th c) :
    own X nr val c = if Cret X nr val c then piece (Lof X c) else empty := by
  unfold own
  have : ¬ isFree X nr val c := fun h' => by have := h'.2.1; omega
  split <;> simp [this]

theorem own_B {c : Nat} (h : X.th c < nr) :
    own X nr val c = if isFree X nr val c then full else empty := by
  unfold own
  have : ¬ Cret X nr val c := fun h' => by have := h'.2.1; omega
  rw [if_neg this]

theorem out_f (hX : X.ok) (e i : Nat) : ((hpFlow X nr val rf).out e).f i =
    (if e < X.N then (own X nr val e).f i else 0) +
    (if hasB1 X nr (X.th e) ∧ e = X.id (X.th e) 2 ∧ i < X.N then 1 else 0) := by
  unfold Flow.out Flow.msgs
  rw [← big_filter, big_f]
  have key : ∀ m ∈ List.range (hpFlow X nr val rf).M,
      (if decide ((hpFlow X nr val rf).msrc m = e) = true then (hpFlow X nr val rf).dep m else empty).f i =
      (if m = e then (if e < X.N then (own X nr val e).f i else 0) else 0) +
      (if m = enc X (X.th e) i then
        (if hasB1 X nr (X.th e) ∧ e = X.id (X.th e) 2 ∧ i < X.N then 1 else 0) else 0) := by
    intro m hmM
    have hmM' : m < X.N + X.N * X.nt := List.mem_range.mp hmM
    dsimp only [hpFlow]
    by_cases hm : m < X.N
    · have h1 : ¬ m = enc X (X.th e) i := fun h => enc_ge (X := X) _ _ (h ▸ hm)
      rw [if_neg h1, Nat.add_zero]
      by_cases hme : m = e
      · subst hme; simp [hm]
      · simp [hm, hme]
    · have h0 : (if m = e then (if e < X.N then (own X nr val e).f i else 0) else 0) = 0 := by
        by_cases hme : m = e
        · subst hme; simp [hm]
        · simp [hme]
      rw [h0, Nat.zero_add]
      simp only [hm, if_false]
      have hN := M_pos hmM' hm
      obtain ⟨hsp, hr⟩ := enc_split (X := X) hN hm
      generalize (m - X.N) / X.N = g at hsp hr ⊢
      generalize (m - X.N) % X.N = r at hsp hr ⊢
      subst hsp
      by_cases hB : X.id g 2 = e
      · by_cases hb : hasB1 X nr g
        · have tg : X.th e = g := by rw [← hB]; exact (B1_facts' hX hb).1
          rw [tg]
          rw [if_pos (decide_eq_true hB), if_pos hb, piece_f]
          by_cases hir : i = r
          · subst hir; rw [if_pos rfl, if_pos rfl, if_pos (show hasB1 X nr g ∧ e = X.id g 2 ∧ i < X.N from ⟨hb, hB.symm, hr⟩)]
          · rw [if_neg hir]
            split
            · rename_i he
              split
              · rename_i hc; exact absurd (enc_eq hr hc.2.2 he).2.symm hir
              · rfl
            · rfl
        · rw [if_pos (decide_eq_true hB), if_neg hb, empty_f]
          split
          · rename_i he
            split
            · rename_i hc; exact absurd ((enc_eq hr hc.2.2 he).1 ▸ hc.1) hb
            · rfl
          · rfl
      · simp only [hB, decide_false, Bool.false_eq_true, if_false, empty_f]
        split
        · rename_i he
          split
          · rename_i hc
            have := (enc_eq hr hc.2.2 he).1
            exact absurd (by rw [this]; exact hc.2.1.symm) hB
          · rfl
        · rfl
  rw [List.map_congr_left key, sum_map_add, sum_ite_single _ List.nodup_range,
    sum_ite_single _ List.nodup_range]
  congr 1
  · by_cases he : e < X.N
    · rw [if_pos (List.mem_range.mpr (show e < (hpFlow X nr val rf).M from
        show e < X.N + X.N * X.nt by omega))]
    · simp [he]
  · by_cases hc : hasB1 X nr (X.th e) ∧ e = X.id (X.th e) 2 ∧ i < X.N
    · rw [if_pos (List.mem_range.mpr (show enc X (X.th e) i < (hpFlow X nr val rf).M from
        enc_lt hc.1.2.1 hc.2.2))]
    · rw [if_neg hc]; split <;> rfl

theorem wW_dep0 (G : HPGraph X nr val rf mo sc) {g m i : Nat} (hw : wW X nr val rf g m) (hi : ¬ i < X.N) (hN : 0 < X.N) :
    ((hpFlow X nr val rf).dep m).f i = 0 := by
  dsimp only [hpFlow]
  by_cases mN : m < X.N
  · unfold wW at hw; rw [if_pos mN] at hw
    have := (cret_v G hw.1).1.1
    rw [if_pos mN, own_R hw.1.2.1, if_pos hw.1, piece_f, if_neg (show ¬ i = Lof X m by omega)]
  · rw [if_neg mN]
    split
    · rw [piece_f, if_neg (fun h => by have := Nat.mod_lt (m - X.N) hN; omega)]
    · rfl

theorem wd_f (G : HPGraph X nr val rf mo sc) {e : Nat} (he : e < X.N) (i : Nat) :
    (big ((hpFlow X nr val rf).wd e) (hpFlow X nr val rf).dep).f i =
      if V X nr val e then (if i = e then 1 else 0)
      else if isW X nr val e then stat X i
      else if isA X nr e then 1 else 0 := by
  have hX := G.hX
  by_cases hv : V X nr val e
  · have eN := hv.1
    have hb := hasB1_of_V G hv
    obtain ⟨d1, d2⟩ := enc_decode (X := X) (g := genOf X rf e) eN
    dsimp only [hpFlow]
    rw [if_pos hv, if_pos hv, big_cons, big_nil, join_f, empty_f, Nat.add_zero,
      if_neg (enc_ge _ _), d1, d2, if_pos hb, piece_f]
  · by_cases hw : isW X nr val e
    · have hb := hasB1_of_W G hw
      dsimp only [hpFlow]
      rw [if_neg hv, if_neg hv, if_pos hw, if_pos hw, ← big_filter, big_f]
      by_cases hiN : i < X.N
      · have key : ∀ m ∈ List.range (X.N + X.N * X.nt),
            (if decide (wW X nr val rf (X.th e) m) = true then
              (if m < X.N then own X nr val m
                else if hasB1 X nr ((m - X.N) / X.N) then piece ((m - X.N) % X.N) else empty)
              else empty).f i = if m = wTarget X nr val rf (X.th e) i then stat X i else 0 := by
          intro m hm
          have mM := List.mem_range.mp hm
          by_cases mN : m < X.N
          · have ww : wW X nr val rf (X.th e) m ↔
                (Cret X nr val m ∧ genOf X rf (Lof X m) = X.th e) := by
              unfold wW; rw [if_pos mN]
            by_cases hC : Cret X nr val m ∧ genOf X rf (Lof X m) = X.th e
            · obtain ⟨hvL, hCL, _⟩ := cret_v G hC.1
              have mR : nr ≤ X.th m := hC.1.2.1
              rw [if_pos (by simpa using ww.mpr hC), if_pos mN, own_R mR, if_pos hC.1, piece_f]
              by_cases hi : i = Lof X m
              · have hvi : V X nr val i := hi ▸ hvL
                have hgi : genOf X rf i = X.th e := hi ▸ hC.2
                have ht : wTarget X nr val rf (X.th e) i = m := by
                  unfold wTarget; rw [if_pos ⟨hvi, hgi⟩, hi, hCL]
                rw [if_pos hi, if_pos ht.symm]; unfold stat; rw [if_pos hvi.1]
              · rw [if_neg hi]
                by_cases hvi : V X nr val i ∧ genOf X rf i = X.th e
                · have : ¬ m = wTarget X nr val rf (X.th e) i := by
                    unfold wTarget; rw [if_pos hvi]; intro hm'
                    have := (fence_lemma G hvi.1 hw hvi.2).2.2.2.1; rw [← hm'] at this
                    exact hi this.symm
                  rw [if_neg this]
                · have : ¬ m = wTarget X nr val rf (X.th e) i := by
                    unfold wTarget; rw [if_neg hvi]; intro h; exact enc_ge (X := X) _ _ (h ▸ mN)
                  rw [if_neg this]
            · have nw : ¬ wW X nr val rf (X.th e) m := fun h => hC (ww.mp h)
              rw [if_neg (by simpa using nw), empty_f]
              by_cases hvi : V X nr val i ∧ genOf X rf i = X.th e
              · have : ¬ m = wTarget X nr val rf (X.th e) i := by
                  unfold wTarget; rw [if_pos hvi]; intro hm'
                  have fl := fence_lemma G hvi.1 hw hvi.2
                  apply hC; rw [hm']; exact ⟨fl.2.2.1, by rw [fl.2.2.2.1]; exact hvi.2⟩
                rw [if_neg this]
              · have : ¬ m = wTarget X nr val rf (X.th e) i := by
                  unfold wTarget; rw [if_neg hvi]; intro h; exact enc_ge (X := X) _ _ (h ▸ mN)
                rw [if_neg this]
          · have hN := M_pos mM mN
            obtain ⟨hsp, hr⟩ := enc_split (X := X) hN mN
            have ww : wW X nr val rf (X.th e) m ↔ ((m - X.N) / X.N = X.th e ∧
                ¬ (V X nr val ((m - X.N) % X.N) ∧ genOf X rf ((m - X.N) % X.N) = X.th e)) := by
              unfold wW; rw [if_neg mN]
            rw [if_neg mN] -- the inner `if m < N`
            generalize (m - X.N) / X.N = g at hsp hr ww ⊢
            generalize (m - X.N) % X.N = r at hsp hr ww ⊢
            subst hsp
            by_cases hge : g = X.th e
            · subst hge
              by_cases hri : r = i
              · subst hri
                by_cases hvi : V X nr val r ∧ genOf X rf r = X.th e
                · have nw : ¬ wW X nr val rf (X.th e) (enc X (X.th e) r) := fun h => (ww.mp h).2 hvi
                  have : ¬ enc X (X.th e) r = wTarget X nr val rf (X.th e) r := by
                    unfold wTarget; rw [if_pos hvi]; intro h
                    have := (fence_lemma G hvi.1 hw hvi.2).2.1; rw [← h] at this
                    exact enc_ge _ _ this
                  rw [if_neg (by simpa using nw), empty_f, if_neg this]
                · have yw : wW X nr val rf (X.th e) (enc X (X.th e) r) := ww.mpr ⟨rfl, hvi⟩
                  have : enc X (X.th e) r = wTarget X nr val rf (X.th e) r := by
                    unfold wTarget; rw [if_neg hvi]
                  rw [if_pos (by simpa using yw), if_pos hb, piece_f, if_pos rfl, if_pos this]
                  unfold stat; rw [if_pos hr]
              · have : ¬ enc X (X.th e) r = wTarget X nr val rf (X.th e) i := by
                  unfold wTarget; split
                  · rename_i hvi; intro h
                    have := (fence_lemma G hvi.1 hw hvi.2).2.1; rw [← h] at this
                    exact enc_ge _ _ this
                  · intro h; exact hri (enc_eq hr hiN h).2
                rw [if_neg this]
                by_cases yw : wW X nr val rf (X.th e) (enc X (X.th e) r)
                · rw [if_pos (by simpa using yw), if_pos hb, piece_f, if_neg (Ne.symm hri)]
                · rw [if_neg (by simpa using yw), empty_f]
            · have nw : ¬ wW X nr val rf (X.th e) (enc X g r) := fun h => hge (ww.mp h).1
              have : ¬ enc X g r = wTarget X nr val rf (X.th e) i := by
                unfold wTarget; split
                · rename_i hvi; intro h
                  have := (fence_lemma G hvi.1 hw hvi.2).2.1; rw [← h] at this
                  exact enc_ge _ _ this
                · intro h; exact hge (enc_eq hr hiN h).1
              rw [if_neg (by simpa using nw), empty_f, if_neg this]
        rw [List.map_congr_left key, sum_ite_single _ List.nodup_range, if_pos (List.mem_range.mpr ?_)]
        unfold wTarget; split
        · rename_i hvi; have := (fence_lemma G hvi.1 hw hvi.2).2.1; omega
        · exact enc_lt (hX.th_lt e he) hiN
      · rw [sum_zero_of _ _ (fun m hm => ?_)]
        · unfold stat; rw [if_neg hiN]
        · by_cases yw : wW X nr val rf (X.th e) m
          · rw [if_pos (by simpa using yw)]
            have := wW_dep0 G yw hiN (by omega); dsimp only [hpFlow] at this; exact this
          · rw [if_neg (by simpa using yw), empty_f]
    · by_cases ha : isA X nr e
      · dsimp only [hpFlow]
        rw [if_neg hv, if_neg hv, if_neg hw, if_neg hw, if_pos ha, if_pos ha, ← big_filter, big_f]
        obtain ⟨tB, i0, tpos⟩ := ha
        have hl : 0 < X.len (X.th e) := by have := hX.ix_lt e he; omega
        obtain ⟨g, hg⟩ : ∃ g, X.th e = g + 1 := ⟨X.th e - 1, by omega⟩
        obtain ⟨k, kl, kst, _⟩ := G.handoff g (by omega) (by rw [← hg]; exact hl)
        have gnt : g < X.nt := by have := hX.th_lt e he; omega
        have m0N : X.id g k < X.N := hX.id_lt _ _ gnt kl
        have fr0 : isFree X nr val (X.id g k) ∧ X.th (X.id g k) + 1 = X.th e := by
          refine ⟨⟨m0N, ?_, ?_⟩, ?_⟩
          · rw [hX.th_id _ _ gnt kl]; omega
          · rw [stAt_id hX gnt kl]; exact kst
          · rw [hX.th_id _ _ gnt kl, hg]
        have key : ∀ m ∈ List.range X.N,
            (if decide (isFree X nr val m ∧ X.th m + 1 = X.th e) = true then
              (if m < X.N then own X nr val m
                else if hasB1 X nr ((m - X.N) / X.N) then piece ((m - X.N) % X.N) else empty)
              else empty).f i = if m = X.id g k then 1 else 0 := by
          intro m hm
          have mN := List.mem_range.mp hm
          by_cases hc : isFree X nr val m ∧ X.th m + 1 = X.th e
          · have mB : X.th m < nr := by have := hc.1.2.1; omega
            have tm : X.th m = g := by omega
            have km : ctl X nr val g (X.ix m) = .b5 := by
              have := hc.1.2.2; unfold stAt at this; rw [tm] at this; exact this
            have hk := b5_unique km kst
            have : m = X.id g k := by rw [← hk, ← tm]; exact (hX.id_th m mN).symm
            rw [if_pos (by simpa using hc), if_pos mN, own_B mB, if_pos hc.1, full_f, if_pos this]
          · have : ¬ m = X.id g k := fun h => hc (h ▸ fr0)
            rw [if_neg (by simpa using hc), empty_f, if_neg this]
        rw [List.map_congr_left key, sum_ite_single _ List.nodup_range, if_pos (List.mem_range.mpr m0N)]
      · dsimp only [hpFlow]; rw [if_neg hv, if_neg hv, if_neg hw, if_neg hw, if_neg ha, if_neg ha]; rfl

theorem post_B {e : Nat} (h : X.th e < nr) :
    (hpFlow X nr val rf).post e = if freed X nr val e then (if X.th e + 1 < nr then empty else full)
      else if X.ix e ≤ 1 ∨ done X nr val e then full else rest X := by
  show (if X.th e < nr then _ else _) = _; rw [if_pos h]

theorem post_R {e : Nat} (h : ¬ X.th e < nr) :
    (hpFlow X nr val rf).post e = if stAt X nr val e = .rL ∧ val e = 1 then piece e
      else if stAt X nr val e = .rR then piece (X.id (X.th e) (X.ix e - 1))
      else if stAt X nr val e = .rK then piece (X.id (X.th e) (X.ix e - 2)) else empty := by
  show (if X.th e < nr then _ else _) = _; rw [if_neg h]

theorem pre_eq (e : Nat) :
    Flow.pre X (hpFlow X nr val rf) e = if X.ix e = 0 then (if X.th e = 0 then full else empty)
      else (hpFlow X nr val rf).post (X.id (X.th e) (X.ix e - 1)) := rfl

theorem prev_st (hX : X.ok) {e : Nat} (he : e < X.N) (h0 : X.ix e ≠ 0) :
    X.id (X.th e) (X.ix e - 1) < X.N ∧ X.th (X.id (X.th e) (X.ix e - 1)) = X.th e ∧
      X.ix (X.id (X.th e) (X.ix e - 1)) = X.ix e - 1 ∧
      stAt X nr val e = next X.nt (stAt X nr val (X.id (X.th e) (X.ix e - 1))) (val (X.id (X.th e) (X.ix e - 1))) := by
  have ht := hX.th_lt e he
  have hl := hX.ix_lt e he
  refine ⟨hX.id_lt _ _ ht (by omega), hX.th_id _ _ ht (by omega), hX.ix_id _ _ ht (by omega), ?_⟩
  rw [stAt_id hX ht (by omega)]
  unfold stAt
  rw [show X.ix e = (X.ix e - 1) + 1 by omega, ctl_succ, show X.ix e - 1 + 1 - 1 = X.ix e - 1 by omega]

theorem exch_eq (G : HPGraph X nr val rf mo sc) {e : Nat} (he : e < X.N) (i : Nat) :
    ((hpFlow X nr val rf).post e).f i + ((hpFlow X nr val rf).out e).f i =
      (Flow.pre X (hpFlow X nr val rf) e).f i + (big ((hpFlow X nr val rf).wd e) (hpFlow X nr val rf).dep).f i := by
  have hX := G.hX
  rw [out_f hX, wd_f G he, pre_eq, if_pos he]
  have ht := hX.th_lt e he
  have hl := hX.ix_lt e he
  have eid : X.id (X.th e) (X.ix e) = e := hX.id_th e he
  by_cases tB : X.th e < nr
  · have nV : ¬ V X nr val e := fun h => by have := h.2.1; omega
    rw [if_neg nV, own_B tB, post_B tB]
    have stE : stAt X nr val e = ctl X nr val (X.th e) (X.ix e) := rfl
    have nPub : X.ix e ≠ 2 → ¬ (hasB1 X nr (X.th e) ∧ e = X.id (X.th e) 2 ∧ i < X.N) :=
      fun h2 ⟨hb, h, _⟩ => h2 (by rw [h]; exact (B1_facts' hX hb).2.1)
    rcases Nat.lt_or_ge (X.ix e) 3 with jl | jg
    · -- the first three steps: allocate, initialize, publish
      have nW : ¬ isW X nr val e := fun ⟨_, _, _, h⟩ => by have := (ctl_late tB _).2.2 h; omega
      have nfr : ¬ freed X nr val e := fun ⟨k, hk, h⟩ => by have := (ctl_late tB _).2.2 h; omega
      have nF : ¬ isFree X nr val e := fun h => nfr ⟨X.ix e, Nat.le_refl _, h.2.2⟩
      have nd : ¬ done X nr val e := fun ⟨k, hk, _, h⟩ => by have := (ctl_late tB _).2.2 h; omega
      rw [if_neg nW, if_neg nF, if_neg nfr, empty_f, Nat.zero_add]
      rcases (by omega : X.ix e = 0 ∨ X.ix e = 1 ∨ X.ix e = 2) with j0 | j1 | j2
      · rw [if_neg (nPub (by omega)), if_pos (show X.ix e ≤ 1 ∨ done X nr val e from Or.inl (by omega)),
          if_pos j0]
        by_cases g0 : X.th e = 0
        · rw [if_pos g0, if_neg (show ¬ isA X nr e from fun h => by have := h.2.2; omega)]
        · rw [if_neg g0, if_pos (show isA X nr e from ⟨tB, j0, by omega⟩)]; simp
      · obtain ⟨pN, pth, pix, _⟩ := prev_st (val := val) (nr := nr) hX he (by omega)
        have nfp : ¬ freed X nr val (X.id (X.th e) (X.ix e - 1)) := fun ⟨k, hk, h⟩ => by
          rw [pix] at hk; rw [pth] at h; have := (ctl_late tB _).2.2 h; omega
        rw [if_neg (nPub (by omega)), if_pos (show X.ix e ≤ 1 ∨ done X nr val e from Or.inl (by omega)),
          if_neg (show ¬ X.ix e = 0 by omega),
          post_B (by rw [pth]; exact tB), if_neg nfp,
          if_pos (show X.ix (X.id (X.th e) (X.ix e - 1)) ≤ 1 ∨ done X nr val (X.id (X.th e) (X.ix e - 1))
            from Or.inl (by rw [pix]; omega)),
          if_neg (show ¬ isA X nr e from fun h => by have := h.2.1; omega)]
      · obtain ⟨pN, pth, pix, _⟩ := prev_st (val := val) (nr := nr) hX he (by omega)
        have nfp : ¬ freed X nr val (X.id (X.th e) (X.ix e - 1)) := fun ⟨k, hk, h⟩ => by
          rw [pix] at hk; rw [pth] at h; have := (ctl_late tB _).2.2 h; omega
        rw [if_neg (show ¬ (X.ix e ≤ 1 ∨ done X nr val e) from fun h => h.elim (by omega) nd),
          if_neg (show ¬ X.ix e = 0 by omega),
          post_B (by rw [pth]; exact tB), if_neg nfp,
          if_pos (show X.ix (X.id (X.th e) (X.ix e - 1)) ≤ 1 ∨ done X nr val (X.id (X.th e) (X.ix e - 1))
            from Or.inl (by rw [pix]; omega)),
          if_neg (show ¬ isA X nr e from fun h => by have := h.2.1; omega)]
        by_cases hi : i < X.N
        · rw [if_pos (show hasB1 X nr (X.th e) ∧ e = X.id (X.th e) 2 ∧ i < X.N from
            ⟨⟨tB, ht, by omega⟩, by rw [← j2]; exact eid.symm, hi⟩)]
          show 1 - stat X i + 1 = 1 + 0
          unfold stat; rw [if_pos hi]
        · rw [if_neg (fun h => hi h.2.2)]
          show 1 - stat X i + 0 = 1 + 0
          unfold stat; rw [if_neg hi]
    · -- from the unlink on
      have nA : ¬ isA X nr e := fun h => by have := h.2.1; omega
      rw [if_neg (nPub (by omega)), Nat.add_zero, if_neg (by omega : ¬ X.ix e = 0), if_neg nA]
      obtain ⟨pN, pth, pix, _⟩ := prev_st (val := val) (nr := nr) hX he (by omega)
      rw [post_B (by rw [pth]; exact tB), pth]
      have fp_fe : freed X nr val (X.id (X.th e) (X.ix e - 1)) → freed X nr val e := fun ⟨k, hk, h⟩ =>
        ⟨k, by rw [pix] at hk; omega, by rw [pth] at h; exact h⟩
      have dp_fe : done X nr val (X.id (X.th e) (X.ix e - 1)) ↔ freed X nr val e := by
        constructor
        · rintro ⟨k, hk, _, h⟩; rw [pix] at hk; rw [pth] at h; exact ⟨k, by omega, h⟩
        · rintro ⟨k, hk, h⟩
          refine ⟨k, by rw [pix]; omega, by rw [pth]; omega, by rw [pth]; exact h⟩
      have npl : ¬ X.ix (X.id (X.th e) (X.ix e - 1)) ≤ 1 := by rw [pix]; omega
      by_cases hw : isW X nr val e
      · have nfe : ¬ freed X nr val e := fun ⟨k, hk, h⟩ => by
          have := b5_unique h hw.2.2.2; omega
        have nF : ¬ isFree X nr val e := fun h => nfe ⟨X.ix e, Nat.le_refl _, h.2.2⟩
        have de : done X nr val e := ⟨X.ix e + 1, Nat.le_refl _, hw.2.2.1, hw.2.2.2⟩
        rw [if_pos hw, if_neg nF, empty_f, Nat.add_zero, if_neg nfe, if_pos (Or.inr de),
          if_neg (fun h => nfe (fp_fe h)), if_neg (fun h => h.elim npl (fun d => nfe (dp_fe.mp d)))]
        show 1 = 1 - stat X i + stat X i
        have := stat_le (X := X) i; omega
      · rw [if_neg hw]
        by_cases hfe : freed X nr val e
        · by_cases hfp : freed X nr val (X.id (X.th e) (X.ix e - 1))
          · have nF : ¬ isFree X nr val e := fun h => by
              obtain ⟨k, hk, hk5⟩ := hfp
              rw [pix] at hk; rw [pth] at hk5
              have := b5_unique hk5 h.2.2; omega
            rw [if_neg nF, empty_f, Nat.add_zero, if_pos hfe, if_pos hfp]
            exact (Nat.add_zero _).symm
          · obtain ⟨k, hk, hk5⟩ := hfe
            have kj : k = X.ix e := by
              apply Classical.byContradiction; intro h
              exact hfp ⟨k, by rw [pix]; omega, by rw [pth]; exact hk5⟩
            subst kj
            rw [if_pos ⟨X.ix e, Nat.le_refl _, hk5⟩, if_neg hfp,
              if_pos (Or.inr (dp_fe.mpr ⟨X.ix e, Nat.le_refl _, hk5⟩))]
            by_cases hn : X.th e + 1 < nr
            · rw [if_pos (show isFree X nr val e from ⟨he, hn, hk5⟩), if_pos hn]; simp
            · rw [if_neg (show ¬ isFree X nr val e from fun h => hn h.2.1), if_neg hn]; simp
        · have nF : ¬ isFree X nr val e := fun h => hfe ⟨X.ix e, Nat.le_refl _, h.2.2⟩
          have nde : ¬ done X nr val e := fun ⟨k, hk, kl, h⟩ => by
            rcases Nat.lt_or_ge k (X.ix e + 1) with h' | h'
            · exact hfe ⟨k, by omega, h⟩
            · exact hw ⟨he, tB, by omega, by rw [show X.ix e + 1 = k by omega]; exact h⟩
          rw [if_neg nF, empty_f, Nat.add_zero, if_neg hfe, if_neg (fun h => h.elim (by omega) nde),
            if_neg (fun h => hfe (fp_fe h)), if_neg (fun h => h.elim npl (fun d => hfe (dp_fe.mp d)))]
          exact (Nat.add_zero _).symm
  · -- a reader
    have tR : nr ≤ X.th e := by omega
    have t0 : ¬ X.th e = 0 := by have := G.nr_pos; omega
    have nB : ¬ (hasB1 X nr (X.th e) ∧ e = X.id (X.th e) 2 ∧ i < X.N) := fun ⟨hb, _, _⟩ => tB hb.1
    have nW : ¬ isW X nr val e := fun h => tB h.2.1
    have nA : ¬ isA X nr e := fun h => tB h.1
    rw [if_neg nB, Nat.add_zero, if_neg nW, if_neg nA, post_R tB, own_R tR]
    have hR : isR (stAt X nr val e) = true := ctl_R tR _
    by_cases k0 : X.ix e = 0
    · have s0 : stAt X nr val e = .rP := by unfold stAt; rw [k0]; simp [ctl, start, tB]
      have nV : ¬ V X nr val e := fun h => by rw [h.2.2.1] at s0; cases s0
      have nC : ¬ Cret X nr val e := fun h => by rw [h.2.2.1] at s0; cases s0
      rw [if_pos k0, if_neg t0, s0, if_neg nV]; simp [nC]
    · rw [if_neg k0]
      obtain ⟨pN, pth, pix, pst⟩ := prev_st (val := val) (nr := nr) hX he k0
      rw [post_R (by rw [pth]; exact tB), pix]
      generalize hp : X.id (X.th e) (X.ix e - 1) = p at pN pth pix pst ⊢
      generalize hs : stAt X nr val e = s at hR pst
      cases s with
      | rP =>
        have := inv_rP pst.symm
        have nV : ¬ V X nr val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        have nC : ¬ Cret X nr val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        simp [this, nV, nC]
      | rF =>
        have := inv_rF pst.symm
        have nV : ¬ V X nr val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        have nC : ¬ Cret X nr val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        simp [this, nV, nC]
      | rL =>
        have := inv_rL pst.symm
        have nC : ¬ Cret X nr val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        by_cases v1 : val e = 1
        · have hv : V X nr val e := ⟨he, tR, hs, v1⟩
          simp [this, hv, v1, nC]
        · have nV : ¬ V X nr val e := fun h => v1 h.2.2.2
          simp [this, nV, v1, nC]
      | rR =>
        obtain ⟨h1, h2⟩ := inv_rR pst.symm
        have nV : ¬ V X nr val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        have nC : ¬ Cret X nr val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        simp [h1, h2, nV, nC, hp]
      | rK =>
        have h1 := inv_rK pst.symm
        have nV : ¬ V X nr val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        have nC : ¬ Cret X nr val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        have e2 : X.ix e - 1 - 1 = X.ix e - 2 := by omega
        simp [h1, nV, nC, hp, pth, e2]
      | rC =>
        have nV : ¬ V X nr val e := fun h => by have h3 := h.2.2.1; rw [hs] at h3; cases h3
        rcases inv_rC pst.symm with h1 | ⟨h1, h2⟩
        · have hC : Cret X nr val e := ⟨he, tR, hs, by omega, by rw [hp]; exact h1⟩
          have hL : Lof X e = X.id (X.th e) (X.ix e - 1 - 2) := by
            unfold Lof; rw [show X.ix e - 3 = X.ix e - 1 - 2 by omega]
          simp [h1, nV, hC, hL, pth]
        · have nC : ¬ Cret X nr val e := fun h => by
            have := h.2.2.2.2; rw [hp, h1] at this; cases this
          simp [h1, h2, nV, nC]
      | _ => simp [isR] at hR

/-- What a withdrawal says about the message withdrawn. -/
theorem wd_cases (G : HPGraph X nr val rf mo sc) {x w : Nat} (hw : w ∈ (hpFlow X nr val rf).wd x) :
    (V X nr val x ∧ w = enc X (genOf X rf x) x) ∨
    (isW X nr val x ∧ wW X nr val rf (X.th x) w ∧ w < X.N + X.N * X.nt) ∨
    (isA X nr x ∧ w < X.N ∧ isFree X nr val w ∧ X.th w + 1 = X.th x) := by
  dsimp only [hpFlow] at hw
  split at hw
  · rename_i hv; simp at hw; exact Or.inl ⟨hv, hw⟩
  · split at hw
    · rename_i _ hW
      obtain ⟨hm, hc⟩ := List.mem_filter.mp hw
      exact Or.inr (Or.inl ⟨hW, by simpa using hc, List.mem_range.mp hm⟩)
    · split at hw
      · rename_i _ _ hA
        obtain ⟨hm, hc⟩ := List.mem_filter.mp hw
        have hc' : isFree X nr val w ∧ X.th w + 1 = X.th x := by simpa using hc
        exact Or.inr (Or.inr ⟨hA, List.mem_range.mp hm, hc'⟩)
      · simp at hw

theorem hp_wf (G : HPGraph X nr val rf mo sc) : (hpFlow X nr val rf).wf X where
  wd_nodup e := by
    dsimp only [hpFlow]
    split
    · simp
    · split
      · exact List.nodup_range.filter _
      · split
        · exact List.nodup_range.filter _
        · simp
  wd_lt e w he hw := by
    show w < X.N + X.N * X.nt
    rcases wd_cases G hw with ⟨hv, rfl⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
    · exact enc_lt (vsrc G hv).2.2.1 hv.1
    · exact h
    · omega
  wd_hb e w he hw := by
    have hX := G.hX
    rcases wd_cases G hw with ⟨hv, rfl⟩ | ⟨hW, hc', _⟩ | ⟨hA, wN, hfr, htw⟩
    · show X.hb (if enc X (genOf X rf e) e < X.N then _ else _) e
      obtain ⟨d1, _⟩ := enc_decode (X := X) (g := genOf X rf e) hv.1
      rw [if_neg (enc_ge _ _), d1]
      obtain ⟨hrf, _, _, _, B1N⟩ := vsrc G hv
      exact Relation.TransGen.single ⟨B1N, he, Or.inr (G.sw e _ he hrf)⟩
    · show X.hb (if w < X.N then w else X.id ((w - X.N) / X.N) 2) e
      by_cases wN : w < X.N
      · have hC : Cret X nr val w ∧ genOf X rf (Lof X w) = X.th e := by
          unfold wW at hc'; rwa [if_pos wN] at hc'
        rw [if_pos wN]
        obtain ⟨hvL, hCL, _⟩ := cret_v G hC.1
        have := (fence_lemma G hvL hW hC.2).2.2.2.2
        rw [hCL] at this; exact this
      · rw [if_neg wN]
        have hg : (w - X.N) / X.N = X.th e := by unfold wW at hc'; rw [if_neg wN] at hc'; exact hc'.1
        rw [hg]
        obtain ⟨WN, Wth, Wlen, Wst⟩ := hW
        have k5 := (ctl_late Wth _).2.2 Wst
        have z := hX.th_lt e WN
        have Wid : X.id (X.th e) (X.ix e) = e := hX.id_th e WN
        have := hb_po hX z (show X.ix e < X.len (X.th e) by omega) (show 2 < X.ix e by omega)
        rw [Wid] at this; exact this
    · show X.hb (if w < X.N then w else _) e
      rw [if_pos wN]
      obtain ⟨tB, i0, tpos⟩ := hA
      have hl : 0 < X.len (X.th e) := by have := hX.ix_lt e he; omega
      obtain ⟨k, kl, kst, hsw⟩ := G.handoff (X.th w) (by omega) (by rw [htw]; exact hl)
      have km : ctl X nr val (X.th w) (X.ix w) = .b5 := hfr.2.2
      have wk : X.id (X.th w) k = w := by rw [← b5_unique km kst]; exact hX.id_th w wN
      have e0 : X.id (X.th w + 1) 0 = e := by rw [htw, ← i0]; exact hX.id_th e he
      rw [wk, e0] at hsw
      exact Relation.TransGen.single ⟨wN, he, Or.inr hsw⟩
  wd_once e e' w he he' hw hw' := by
    have hX := G.hX
    have same : ∀ x x', x < X.N → x' < X.N → X.th x = X.th x' → X.ix x = X.ix x' → x = x' :=
      fun x x' hx hx' h1 h2 => by rw [← hX.id_th x hx, ← hX.id_th x' hx', h1, h2]
    have wsame : ∀ x x', isW X nr val x → isW X nr val x' → X.th x = X.th x' → x = x' := by
      intro x x' hx hx' h
      have h5 := hx.2.2.2; have h5' := hx'.2.2.2
      rw [h] at h5
      have := b5_unique h5 h5'
      exact same x x' hx.1 hx'.1 h (by omega)
    have wth : ∀ x x', wW X nr val rf (X.th x) w → wW X nr val rf (X.th x') w → X.th x = X.th x' := by
      intro x x' h h'
      unfold wW at h h'
      split at h
      · rw [if_pos (by assumption)] at h'; exact h.2.symm.trans h'.2
      · rename_i hn; rw [if_neg hn] at h'; exact h.1.symm.trans h'.1
    rcases wd_cases G hw with ⟨hv, rfl⟩ | ⟨hW, hc, _⟩ | ⟨hA, wN, hfr, htw⟩ <;>
      rcases wd_cases G hw' with ⟨hv', h'⟩ | ⟨hW', hc', _⟩ | ⟨hA', wN', hfr', htw'⟩
    · exact (enc_eq hv.1 hv'.1 h').2
    · exfalso
      unfold wW at hc'; rw [if_neg (enc_ge _ _)] at hc'
      obtain ⟨d1, d2⟩ := enc_decode (X := X) (g := genOf X rf e) hv.1
      rw [d1, d2] at hc'
      exact hc'.2 ⟨hv, hc'.1⟩
    · exact absurd wN' (enc_ge _ _)
    · exfalso
      rw [h'] at hc
      unfold wW at hc; rw [if_neg (enc_ge _ _)] at hc
      obtain ⟨d1, d2⟩ := enc_decode (X := X) (g := genOf X rf e') hv'.1
      rw [d1, d2] at hc
      exact hc.2 ⟨hv', hc.1⟩
    · exact wsame e e' hW hW' (wth e e' hc hc')
    · exfalso
      unfold wW at hc; rw [if_pos wN'] at hc
      have := hc.1.2.1; have := hfr'.2.1; omega
    · exact absurd wN (by rw [h']; exact enc_ge _ _)
    · exfalso
      unfold wW at hc'; rw [if_pos wN] at hc'
      have := hc'.1.2.1; have := hfr.2.1; omega
    · exact same e e' he he' (by omega) (by rw [hA.2.1, hA'.2.1])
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

theorem hp_permits (G : HPGraph X nr val rf mo sc) {e : Nat} {a : Access} (he : e < X.N)
    (ha : X.acc e = some a) : hpPerm.perm (Flow.pre X (hpFlow X nr val rf) e) a := by
  have hX := G.hX
  rw [G.acc e he] at ha
  rw [pre_eq]
  have hl := hX.ix_lt e he
  by_cases tB : X.th e < nr
  · have hB : isR (stAt X nr val e) = false := by unfold stAt; exact ctl_B tB _
    generalize hs : stAt X nr val e = s at hB ha
    cases s with
    | b0 =>
      have k1 : X.ix e = 1 := ctlg_b0 tB hs
      obtain ⟨pN, pth, pix, _⟩ := prev_st (val := val) (nr := nr) hX he (by omega)
      have nfr : ¬ freed X nr val (X.id (X.th e) (X.ix e - 1)) := fun ⟨k, hk, h⟩ => by
        rw [pix] at hk; rw [pth] at h; have := (ctl_late tB _).2.2 h; omega
      simp [accOf, dataA] at ha; subst ha
      rw [if_neg (by omega), post_B (by rw [pth]; exact tB), if_neg nfr,
        if_pos (Or.inl (by rw [pix]; omega))]
      simp [hpPerm]
    | b5 =>
      have st5 : ctl X nr val (X.th e) (X.ix e) = .b5 := hs
      have k5 := (ctl_late tB _).2.2 st5
      obtain ⟨pN, pth, pix, _⟩ := prev_st (val := val) (nr := nr) hX he (by omega)
      have dn : done X nr val (X.id (X.th e) (X.ix e - 1)) :=
        ⟨X.ix e, by rw [pix]; omega, by rw [pth]; exact hl, by rw [pth]; exact st5⟩
      have nfr : ¬ freed X nr val (X.id (X.th e) (X.ix e - 1)) := fun ⟨k, hk, h⟩ => by
        rw [pix] at hk; rw [pth] at h; have := b5_unique h st5; omega
      simp [accOf, dataA] at ha; subst ha
      rw [if_neg (by omega), post_B (by rw [pth]; exact tB), if_neg nfr, if_pos (Or.inr dn)]
      simp [hpPerm]
    | b1 => simp [accOf, headA] at ha; subst ha; simp [hpPerm]
    | b2 => simp [accOf, headA] at ha; subst ha; simp [hpPerm]
    | b4 j sn => simp [accOf, hzA] at ha; subst ha; simp [hpPerm]
    | bA => simp [accOf] at ha
    | b3 => simp [accOf] at ha
    | b6 => simp [accOf] at ha
    | _ => simp [isR] at hB
  · have hR : isR (stAt X nr val e) = true := ctl_R (by omega) _
    generalize hs : stAt X nr val e = s at hR ha
    cases s with
    | rR =>
      have k0 : X.ix e ≠ 0 := by
        intro k0; unfold stAt at hs; rw [k0] at hs; simp [ctl, start, tB] at hs
      obtain ⟨pN, pth, pix, pst⟩ := prev_st (val := val) (nr := nr) hX he k0
      rw [hs] at pst
      obtain ⟨h1, h2⟩ := inv_rR pst.symm
      simp [accOf, dataA] at ha; subst ha
      rw [if_neg k0, post_R (by rw [pth]; exact tB), if_pos ⟨h1, h2⟩]
      simp only [hpPerm, dataA, Bool.false_eq_true, if_false]
      exact ⟨trivial, trivial, trivial, X.id (X.th e) (X.ix e - 1), by simp⟩
    | rK => simp [accOf, headA] at ha; subst ha; simp [hpPerm]
    | rP => simp [accOf, hzA] at ha; subst ha; simp [hpPerm]
    | rL => simp [accOf, headA] at ha; subst ha; simp [hpPerm]
    | rC => simp [accOf, hzA] at ha; subst ha; simp [hpPerm]
    | rF => simp [accOf] at ha
    | _ => simp [isR] at hR

theorem hp_ok (G : HPGraph X nr val rf mo sc) : (hpFlow X nr val rf).ok X hpPerm where
  towf := hp_wf G
  exch e he f hv := by
    intro i
    have h1 := hv i
    rw [show (hpFlow X nr val rf).cp e = [] from rfl, big_nil] at h1
    simp only [join_f, empty_f] at h1 ⊢
    have := exch_eq G he i
    omega
  permits e a he ha := hp_permits G he ha

end FlowProof


/-! ### Results -/

/-- No data race in any execution: a read of the node never races with
    the initialization or the free of any generation. -/
theorem hp_drf {X : Exec} {nr : Nat} {val : Nat → Nat} {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop}
    (G : HPGraph X nr val rf mo sc) (e1 e2 : Nat) (h1 : e1 < X.N) (h2 : e2 < X.N) (hth : X.th e1 ≠ X.th e2)
    (a1 a2 : Access) (ha1 : X.acc e1 = some a1) (ha2 : X.acc e2 = some a2)
    (n12 : ¬ X.hb e1 e2) (n21 : ¬ X.hb e2 e1) : ¬ conflict a1 a2 :=
  drf X G.hX hpPerm (hpFlow X nr val rf) (hp_ok G) e1 e2 h1 h2 hth a1 a2 ha1 ha2 n12 n21

/-- No use after free: a read of the node happens before the free of the
    generation its validating load read. -/
theorem hp_read_before_free {X : Exec} {nr : Nat} {val : Nat → Nat} {rf : Nat → Option Nat}
    {mo sc : Nat → Nat → Prop} (G : HPGraph X nr val rf mo sc) {e f : Nat} (he : e < X.N) (hf : f < X.N)
    (hre : nr ≤ X.th e) (hse : stAt X nr val e = .rR) (hsf : stAt X nr val f = .b5)
    (hgen : genOf X rf (X.id (X.th e) (X.ix e - 1)) = X.th f) : X.hb e f := by
  have hX := G.hX
  have tf : X.th f < nr := by
    apply Classical.byContradiction; intro h
    have := ctl_R (X := X) (val := val) (show nr ≤ X.th f by omega) (X.ix f)
    unfold stAt at hsf; rw [hsf] at this; cases this
  have st5 : ctl X nr val (X.th f) (X.ix f) = .b5 := hsf
  have k5 := (ctl_late tf _).2.2 st5
  have hlf := hX.ix_lt f hf
  have z : X.th f < X.nt := hX.th_lt f hf
  let W := X.id (X.th f) (X.ix f - 1)
  have WN : W < X.N := hX.id_lt _ _ z (by omega)
  have Wth : X.th W = X.th f := hX.th_id _ _ z (by omega)
  have Wix : X.ix W = X.ix f - 1 := hX.ix_id _ _ z (by omega)
  have hW : isW X nr val W := ⟨WN, by rw [Wth]; exact tf, by rw [Wth, Wix]; omega,
    by rw [Wth, Wix, show X.ix f - 1 + 1 = X.ix f by omega]; exact st5⟩
  have ht := hX.th_lt e he
  have hl := hX.ix_lt e he
  have se : ctl X nr val (X.th e) (X.ix e) = .rR := hse
  obtain ⟨k1, cL, cv⟩ := r_back_R se hre
  let r := X.id (X.th e) (X.ix e - 1)
  have hr : V X nr val r := ⟨hX.id_lt _ _ ht (by omega), by rw [hX.th_id _ _ ht (by omega)]; exact hre,
    by rw [stAt_id hX ht (by omega)]; exact cL, cv⟩
  obtain ⟨lC, CN, _, _, hCW⟩ := fence_lemma G hr hW (by rw [Wth]; exact hgen)
  have hC : Cof X r = X.id (X.th e) (X.ix e + 2) := by
    unfold Cof; rw [hX.th_id _ _ ht (by omega), hX.ix_id _ _ ht (by omega),
      show X.ix e - 1 + 3 = X.ix e + 2 by omega]
  rw [hC] at hCW
  simp only [r] at lC
  rw [hX.th_id _ _ ht (by omega), hX.ix_id _ _ ht (by omega), show X.ix e - 1 + 3 = X.ix e + 2 by omega] at lC
  have h1 : X.hb e (X.id (X.th e) (X.ix e + 2)) := by
    have := hb_po hX ht lC (show X.ix e < X.ix e + 2 by omega)
    rw [hX.id_th e he] at this; exact this
  have h2 : X.hb W f := by
    have := hb_po hX z hlf (show X.ix f - 1 < X.ix f by omega)
    rw [hX.id_th f hf] at this; exact this
  exact h1.trans (hCW.trans h2)

/-- Address reuse: a read of the node sees its own generation. Its
    validating load read generation `g`'s publishing store; `g`'s
    initialization happens before the read, and the next generation's
    initialization (of the same address) happens after it. With `hp_drf`
    and coherence (`Graph.reads_latest`), the read returns `g`'s data. -/
theorem reads_own_generation {X : Exec} {nr : Nat} {val : Nat → Nat} {rf : Nat → Option Nat}
    {mo sc : Nat → Nat → Prop} (G : HPGraph X nr val rf mo sc) {e : Nat} (he : e < X.N)
    (hre : nr ≤ X.th e) (hse : stAt X nr val e = .rR) :
    X.hb (X.id (genOf X rf (X.id (X.th e) (X.ix e - 1))) 1) e ∧
    (genOf X rf (X.id (X.th e) (X.ix e - 1)) + 1 < nr →
      1 < X.len (genOf X rf (X.id (X.th e) (X.ix e - 1)) + 1) →
      X.hb e (X.id (genOf X rf (X.id (X.th e) (X.ix e - 1)) + 1) 1)) := by
  have hX := G.hX
  have ht := hX.th_lt e he
  have hl := hX.ix_lt e he
  have se : ctl X nr val (X.th e) (X.ix e) = .rR := hse
  obtain ⟨k1, cL, cv⟩ := r_back_R se hre
  have rN : X.id (X.th e) (X.ix e - 1) < X.N := hX.id_lt _ _ ht (by omega)
  have hr : V X nr val (X.id (X.th e) (X.ix e - 1)) := ⟨rN, by rw [hX.th_id _ _ ht (by omega)]; exact hre,
    by rw [stAt_id hX ht (by omega)]; exact cL, cv⟩
  obtain ⟨hrf, hg, z, l2, B1N⟩ := vsrc G hr
  generalize hgd : genOf X rf (X.id (X.th e) (X.ix e - 1)) = g at hrf hg z l2 B1N ⊢
  refine ⟨?_, fun hg1 hl1 => ?_⟩
  · -- initialization, publish, validating load, read
    have a1 : X.hb (X.id g 1) (X.id g 2) := hb_po hX z l2 (by omega)
    have a2 : X.hb (X.id g 2) (X.id (X.th e) (X.ix e - 1)) :=
      Relation.TransGen.single ⟨B1N, rN, Or.inr (G.sw _ _ rN hrf)⟩
    have a3 : X.hb (X.id (X.th e) (X.ix e - 1)) e := by
      have := hb_po hX ht hl (show X.ix e - 1 < X.ix e by omega)
      rw [hX.id_th e he] at this; exact this
    exact a1.trans (a2.trans a3)
  · -- read, free of `g`, handoff, next initialization
    obtain ⟨k, kl, kst, hsw⟩ := G.handoff g hg1 (by omega)
    have fN : X.id g k < X.N := hX.id_lt _ _ z kl
    have hf := hp_read_before_free G he fN hre (by exact hse)
      (by rw [stAt_id hX z kl]; exact kst) (by rw [hgd, hX.th_id _ _ z kl])
    have z1 : g + 1 < X.nt := by have := G.nr_le; omega
    have s1 : X.hb (X.id g k) (X.id (g + 1) 0) :=
      Relation.TransGen.single ⟨fN, hX.id_lt _ _ z1 (by omega), Or.inr hsw⟩
    exact hf.trans (s1.trans (hb_po hX z1 hl1 (by omega)))

/-! ### ABA: the pop's re-check sees the same generation

A Treiber pop re-reads `head` (its CAS) while its hazard still protects
the node. Here that is the reader's `rK` load. If it returns `n`, it read
the same generation's publishing store as the validating load, not a
later generation that reused the address: the generation it validated
cannot free (so no later generation can start) until the hazard is reset,
which happens after the re-check; and an earlier generation's publish is
overwritten, in happens-before, by this generation's. -/

/-- Generations start in order: an earlier generation's free happens
    before a later generation's first step. -/
theorem gen_chain (G : HPGraph X nr val rf mo sc) {g : Nat} :
    ∀ d, g + 1 + d < nr → 0 < X.len (g + 1 + d) →
      ∃ k, k < X.len g ∧ ctl X nr val g k = .b5 ∧ X.hb (X.id g k) (X.id (g + 1 + d) 0) := by
  have hX := G.hX
  intro d
  induction d with
  | zero =>
    intro h1 h2
    obtain ⟨k, kl, kst, hsw⟩ := G.handoff g (by omega) h2
    have z : g < X.nt := by have := G.nr_le; omega
    have z1 : g + 1 < X.nt := by have := G.nr_le; omega
    exact ⟨k, kl, kst, Relation.TransGen.single
      ⟨hX.id_lt _ _ z kl, hX.id_lt _ _ z1 h2, Or.inr hsw⟩⟩
  | succ d ih =>
    intro h1 h2
    have hj : g + 1 + d + 1 < nr := by omega
    obtain ⟨k', kl', kst', hsw⟩ := G.handoff (g + 1 + d) hj (by rw [show g + 1 + d + 1 = g + 1 + (d + 1) by omega]; exact h2)
    obtain ⟨k, kl, kst, hhb⟩ := ih (by omega) (by omega)
    have zj : g + 1 + d < X.nt := by have := G.nr_le; omega
    have zj1 : g + 1 + (d + 1) < X.nt := by have := G.nr_le; omega
    have k5 := (ctl_late (X := X) (val := val) (show g + 1 + d < nr by omega) k').2.2 kst'
    have p1 : X.hb (X.id (g + 1 + d) 0) (X.id (g + 1 + d) k') := hb_po hX zj kl' (by omega)
    have s1 : X.hb (X.id (g + 1 + d) k') (X.id (g + 1 + (d + 1)) 0) := by
      rw [show g + 1 + (d + 1) = g + 1 + d + 1 by omega]
      exact Relation.TransGen.single ⟨hX.id_lt _ _ zj kl', hX.id_lt _ _ (by omega) (by omega), Or.inr hsw⟩
    exact ⟨k, kl, kst, hhb.trans (p1.trans s1)⟩

/-- The ABA property: a re-check of `head` that returns `n`, made while
    the hazard is still set, read the publishing store of the same
    generation the validating load read. -/
theorem aba_same_generation (G : HPGraph X nr val rf mo sc) {r : Nat} (hr : V X nr val r)
    (hK : X.ix r + 2 < X.len (X.th r)) (hv : val (X.id (X.th r) (X.ix r + 2)) = 1) :
    genOf X rf (X.id (X.th r) (X.ix r + 2)) = genOf X rf r := by
  have hX := G.hX
  have hr0 := hr
  obtain ⟨rN, rth, rst, rv⟩ := hr
  have ht : X.th r < X.nt := hX.th_lt r rN
  have hk : X.ix r < X.len (X.th r) := hX.ix_lt r rN
  have rid : X.id (X.th r) (X.ix r) = r := hX.id_th r rN
  have cL : ctl X nr val (X.th r) (X.ix r) = .rL := rst
  have cK : ctl X nr val (X.th r) (X.ix r + 2) = .rK := by
    rw [ctl_succ, ctl_succ, cL]; simp only [next]; rw [rid, if_pos rv]
  let K := X.id (X.th r) (X.ix r + 2)
  have KN : K < X.N := hX.id_lt _ _ ht hK
  have aK : X.acc K = some (headA false) := by
    rw [G.acc K KN]; show accOf (X.th K) (stAt X nr val (X.id (X.th r) (X.ix r + 2))) = _
    rw [stAt_id hX ht hK, cK]; rfl
  obtain ⟨hrfK, g'n, g'z, g'l, B1'N⟩ := head_src G KN aK hv
  obtain ⟨hrf, gn, gz, gl, B1N⟩ := vsrc G hr0
  -- `K` sees generation `g'`'s publish, so that publish happens before `K`
  have pubK : X.hb (X.id (genOf X rf K) 2) K := Relation.TransGen.single ⟨B1'N, KN, Or.inr (G.sw _ _ KN hrfK)⟩
  have rK : X.hb r K := by
    have := hb_po hX ht hK (show X.ix r < X.ix r + 2 by omega); rw [rid] at this; exact this
  show genOf X rf K = genOf X rf r
  generalize hg' : genOf X rf K = g' at hrfK g'n g'z g'l B1'N pubK
  generalize hg : genOf X rf r = g at hrf gn gz gl B1N
  rcases Nat.lt_trichotomy g' g with h | h | h
  · -- an earlier generation: its publish is overwritten by `g`'s, which `K` sees
    exfalso
    obtain ⟨k, kl, kst, hhb⟩ := gen_chain G (g := g') (g - g' - 1) (by omega)
      (by rw [show g' + 1 + (g - g' - 1) = g by omega]; omega)
    rw [show g' + 1 + (g - g' - 1) = g by omega] at hhb
    have k5 := (ctl_late (X := X) (val := val) g'n k).2.2 kst
    have w1 : X.hb (X.id g' 2) (X.id g 2) :=
      (hb_po hX g'z kl (show 2 < k by omega)).trans (hhb.trans (hb_po hX gz gl (by omega)))
    have w2 : X.hb (X.id g 2) K :=
      (Relation.TransGen.single ⟨B1N, rN, Or.inr (G.sw _ _ rN hrf)⟩).trans rK
    have ab : X.acc (X.id g' 2) = some (headA true) := by
      rw [G.acc _ B1'N, stAt_id hX g'z g'l, hX.th_id _ _ g'z g'l, ctlg_2 g'n]; rfl
    have ab2 : X.acc (X.id g 2) = some (headA true) := by
      rw [G.acc _ B1N, stAt_id hX gz gl, hX.th_id _ _ gz gl, ctlg_2 gn]; rfl
    exact G.coh K _ _ _ _ KN hrfK ab ab2 rfl rfl rfl rfl w1 w2
  · exact h
  · -- a later generation: `g` must have freed first, after the hazard reset, after `K`
    exfalso
    obtain ⟨k, kl, kst, hhb⟩ := gen_chain G (g := g) (g' - g - 1) (by omega)
      (by rw [show g + 1 + (g' - g - 1) = g' by omega]; omega)
    rw [show g + 1 + (g' - g - 1) = g' by omega] at hhb
    have k5 := (ctl_late (X := X) (val := val) gn k).2.2 kst
    let W := X.id g (k - 1)
    have WN : W < X.N := hX.id_lt _ _ gz (by omega)
    have Wth : X.th W = g := hX.th_id _ _ gz (by omega)
    have Wix : X.ix W = k - 1 := hX.ix_id _ _ gz (by omega)
    have hW : isW X nr val W := ⟨WN, by rw [Wth]; exact gn, by rw [Wth, Wix]; omega,
      by rw [Wth, Wix, show k - 1 + 1 = k by omega]; exact kst⟩
    obtain ⟨lC, _, _, _, hCW⟩ := fence_lemma G hr0 hW (by rw [Wth, hg])
    have hC : Cof X r = X.id (X.th r) (X.ix r + 3) := rfl
    have h1 : X.hb K (Cof X r) := by rw [hC]; exact hb_po hX ht lC (by omega)
    have h2 : X.hb W (X.id g k) := hb_po hX gz kl (by omega)
    have h3 : X.hb (X.id g' 0) (X.id g' 2) := hb_po hX g'z g'l (by omega)
    exact hb_irrefl hX K (h1.trans (hCW.trans (h2.trans (hhb.trans (h3.trans pubK)))))

/-! ### A concrete execution: two generations at one address, one reader

Thread 0 (generation 0) allocates, publishes, unlinks, fences, scans both
hazard slots and frees; thread 1 (generation 1) reuses the memory and
publishes again; thread 2 (a reader) validates, reads and re-checks the
node twice, once in each generation. Events 0..7 are generation 0's,
8..10 generation 1's, 11..22 the reader's. The fence order is: the
reader's first fence, the reclaimer's fence, the reader's second fence. -/

def cSt (e : Nat) : St :=
  [.bA, .b0, .b1, .b2, .b3, .b4 1 false, .b4 2 false, .b5,
   .bA, .b0, .b1,
   .rP, .rF, .rL, .rR, .rK, .rC, .rP, .rF, .rL, .rR, .rK, .rC].getD e .b6

def cTh (e : Nat) : Nat := if e < 8 then 0 else if e < 11 then 1 else 2

def cX : Exec where
  nt := 3
  len t := if t = 0 then 8 else if t = 1 then 3 else 12
  N := 23
  th := cTh
  ix e := if e < 8 then e else if e < 11 then e - 8 else e - 11
  id t j := if t = 0 then j else if t = 1 then j + 8 else j + 11
  acc e := accOf (cTh e) (cSt e)
  sw a b := (a = 2 ∧ b = 13) ∨ (a = 2 ∧ b = 15) ∨ (a = 16 ∧ b = 6) ∨ (a = 7 ∧ b = 8) ∨
    (a = 10 ∧ b = 19) ∨ (a = 10 ∧ b = 21)
  rank e := if e < 3 then e else if e < 11 then e + 6 else if e < 17 then e - 8 else e

def cVal (e : Nat) : Nat := if e = 13 ∨ e = 15 ∨ e = 19 ∨ e = 21 then 1 else 0
def cRf (e : Nat) : Option Nat :=
  if e = 13 ∨ e = 15 then some 2 else if e = 19 ∨ e = 21 then some 10
  else if e = 6 then some 16 else none
def cMo (a b : Nat) : Prop :=
  (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 10) ∨ (a = 3 ∧ b = 10) ∨
  (a = 11 ∧ b = 16) ∨ (a = 11 ∧ b = 17) ∨ (a = 11 ∧ b = 22) ∨
  (a = 16 ∧ b = 17) ∨ (a = 16 ∧ b = 22) ∨ (a = 17 ∧ b = 22)
def cSc (a b : Nat) : Prop := (a = 12 ∧ b = 4) ∨ (a = 12 ∧ b = 18) ∨ (a = 4 ∧ b = 18)

theorem twentythree {e : Nat} (h : e < 23) :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 ∨
    e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 14 ∨ e = 15 ∨ e = 16 ∨ e = 17 ∨ e = 18 ∨ e = 19 ∨ e = 20 ∨
    e = 21 ∨ e = 22 := by
  omega

theorem cX_ok : cX.ok where
  th_lt e h := by simp only [cX, cTh] at *; split <;> (try split) <;> omega
  ix_lt e h := by
    simp only [cX, cTh] at *; by_cases h0 : e < 8 <;> by_cases h1 : e < 11 <;> simp [h0, h1] <;> omega
  id_lt t j ht hj := by
    simp only [cX] at *; by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;> simp [h0, h1] at hj ⊢ <;> omega
  th_id t j ht hj := by
    simp only [cX, cTh] at *
    by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;> simp [h0, h1] at hj ⊢ <;> (repeat' split) <;> omega
  ix_id t j ht hj := by
    simp only [cX] at *
    by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;> simp [h0, h1] at hj ⊢ <;> (repeat' split) <;> omega
  id_th e h := by
    simp only [cX, cTh] at *; by_cases h0 : e < 8 <;> by_cases h1 : e < 11 <;> simp [h0, h1] <;> omega
  rank_po e e' h h' hp := by
    simp only [cX, cTh, Exec.po] at *
    by_cases h0 : e < 8 <;> by_cases h1 : e < 11 <;> by_cases h2 : e' < 8 <;> by_cases h3 : e' < 11 <;>
      simp [h0, h1, h2, h3] at hp ⊢ <;> (repeat' split) <;> omega
  rank_sw e e' h := by
    simp only [cX] at *
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem cX_st {e : Nat} (he : e < 23) : stAt cX 2 cVal e = cSt e := by
  rcases twentythree he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cX_acc (e : Nat) : cX.acc e = accOf (cX.th e) (cSt e) := rfl

theorem cX_graph : HPGraph cX 2 cVal cRf cMo cSc where
  hX := cX_ok
  nr_pos := by decide
  nr_le := by decide
  handoff g hg _ := by
    have : g = 0 := by omega
    subst this
    exact ⟨7, by decide, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  acc e he := by rw [cX_acc, cX_st he]
  rf_load e a he hacc hat hw := by
    have he' : e < 23 := he
    rw [cX_acc] at hacc
    rcases twentythree he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cX, cTh, cSt, accOf, hzA, headA, dataA] at hacc <;> subst hacc <;> simp at hat hw
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨16, hzA 2 true, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨2, headA true, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨2, headA true, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨10, headA true, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨10, headA true, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sw e w he hrf := by
    have he' : e < 23 := he
    rcases twentythree he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cRf] at hrf <;> subst hrf <;> simp [cX]
  mo_asym a b h := by simp only [cMo] at *; omega
  mo_po a b x y ha hb hx hy wx wy ax ay bl ol hp := by
    have ha' : a < 23 := ha
    have hb' : b < 23 := hb
    rw [cX_acc] at hx hy
    simp only [cX, cTh, Exec.po] at hp
    rcases twentythree ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cX, cTh, cSt, accOf, hzA, headA, dataA] at hx <;> subst hx <;> simp at wx ax <;>
    rcases twentythree hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cX, cTh, cSt, accOf, hzA, headA, dataA] at hy <;> subst hy <;> simp at wy ay bl ol hp <;>
      simp [cMo]
  sc_total f g hf hg ff fg ne := by
    have hf' : f < 23 := hf
    have hg' : g < 23 := hg
    rw [cX_st hf'] at ff; rw [cX_st hg'] at fg
    rcases twentythree hf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cSt, isFence] at ff <;>
    rcases twentythree hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cSt, isFence] at fg ne <;> simp [cSc]
  fence w f g r x y hw hf hg hr ax wx atx ay wy aty bl ol ff fg pwf hsc pgr := by
    have hw' : w < 23 := hw
    have hr' : r < 23 := hr
    rw [cX_acc] at ax ay
    simp only [cX, cTh, Exec.po] at pwf pgr
    rcases hsc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases twentythree hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at pwf <;>
      simp [cX, cTh, cSt, accOf, hzA, headA, dataA] at ax <;> subst ax <;> simp at wx atx <;>
    rcases twentythree hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at pgr <;>
      simp [cX, cTh, cSt, accOf, hzA, headA, dataA] at ay <;> subst ay <;> simp at wy aty bl ol <;>
      simp [cRf, cMo]
  coh r w w' x y hr hrf hx hy yw ya bl ol h1 h2 := by
    have r1 := rank_hb cX_ok h1
    have r2 := rank_hb cX_ok h2
    have w'N : w' < 23 := (hb_dom cX_ok h1).2
    have hr' : r < 23 := hr
    rw [cX_acc] at hx hy
    rcases twentythree hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cRf] at hrf <;> subst hrf <;>
      simp [cX, cTh, cSt, accOf, hzA, headA, dataA] at hx <;> subst hx <;>
    rcases twentythree w'N with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cX, cTh, cSt, accOf, hzA, headA, dataA] at hy <;> subst hy <;> simp at yw ya bl ol <;>
      simp [cX] at r1 r2

/-- The theorems apply: the reader's first read of the node (event 14)
    happens before generation 0's free (event 7); its second read (event
    20) sees generation 1, whose initializing write (event 9) happens
    before it; and its second re-check (event 21) read generation 1's
    publish, the generation its validating load (event 19) read. -/
example : cX.hb 14 7 :=
  hp_read_before_free cX_graph (by decide) (by decide) (by decide) (cX_st (by decide))
    (cX_st (by decide)) rfl

example : cX.hb 9 20 :=
  (reads_own_generation cX_graph (e := 20) (by decide) (by decide) (cX_st (by decide))).1

example : genOf cX cRf 21 = genOf cX cRf 19 :=
  aba_same_generation cX_graph (r := 19) ⟨by decide, by decide, cX_st (by decide), rfl⟩ (by decide) rfl

end Storage.Reuse
