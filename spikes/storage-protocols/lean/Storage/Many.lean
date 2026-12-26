/-
Epoch-based reclamation where one pin protects many nodes.

Thread 0 is the reclaimer; threads 1.. are readers. Nodes `0..K-1`; node
`i` is published in cell `head[i]` and its data is cell `data[i]`.

  reader t (loops):  e := epoch;  pin[t] := e + 1;  fence(sc);
                     for i < K { v := head[i]; if v = n_i { read data[i] } };
                     pin[t] := 0 (unpin)
  reclaimer:         for i < K { write data[i] };  for i < K { head[i] := n_i };
                     for i < K { head[i] := null };  epoch := 1;
                     loop { fence(sc); scan pin[1..];
                            if no reader is pinned in epoch 0 { free every node; stop } }

One pinned section reads every node, and one unpin returns the pieces of
every node it validated, in one message. Pieces are numbered by the load
that takes them; node `i`'s publishing store deposits the pieces of the
loads of `head[i]`.
-/
import Storage.FenceLog

namespace Storage.Many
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
  | rE | rP (e : Nat) | rF | rL (i : Nat) | rR (i : Nat) | rS (i : Nat) | rC
  | b0 (i : Nat) | b1 (i : Nat) | b2 (i : Nat) | bE | b3 | b4 (j : Nat) (seen : Bool)
  | b5 (i : Nat) | b6
  deriving DecidableEq

def start (t : Nat) : St := if t = 0 then .b0 0 else .rE

def next (K nt : Nat) : St → Nat → St
  | .rE, v => .rP v
  | .rP _, _ => .rF
  | .rF, _ => .rL 0
  | .rL i, v => if v = 1 then .rR i else .rS i
  | .rR i, _ => if i + 1 < K then .rL (i + 1) else .rC
  | .rS i, _ => if i + 1 < K then .rL (i + 1) else .rC
  | .rC, _ => .rE
  | .b0 i, _ => if i + 1 < K then .b0 (i + 1) else .b1 0
  | .b1 i, _ => if i + 1 < K then .b1 (i + 1) else .b2 0
  | .b2 i, _ => if i + 1 < K then .b2 (i + 1) else .bE
  | .bE, _ => .b3
  | .b3, _ => if 1 < nt then .b4 1 false else .b5 0
  | .b4 j s, v =>
    if j + 1 < nt then .b4 (j + 1) (s || decide (v = 1))
    else if (s || decide (v = 1)) then .b3 else .b5 0
  | .b5 i, _ => if i + 1 < K then .b5 (i + 1) else .b6
  | .b6, _ => .b6

/-- Cells: `head[i]` at offset `i`, `epoch` at `K`, `pin[t]` at `K + 1 + t`
    (block 0, atomic); `data[i]` at offset `i` of block 1 (plain). -/
def headA (i : Nat) (w : Bool) : Access := ⟨0, i, 1, w, true⟩
def epA (K : Nat) (w : Bool) : Access := ⟨0, K, 1, w, true⟩
def pinA (K t : Nat) (w : Bool) : Access := ⟨0, K + 1 + t, 1, w, true⟩
def dataA (i : Nat) (w : Bool) : Access := ⟨1, i, 1, w, false⟩

def accOf (K t : Nat) : St → Option Access
  | .rE => some (epA K false)
  | .rP _ => some (pinA K t true)
  | .rF => none
  | .rL i => some (headA i false)
  | .rR i => some (dataA i false)
  | .rS _ => none
  | .rC => some (pinA K t true)
  | .b0 i => some (dataA i true)
  | .b1 i => some (headA i true)
  | .b2 i => some (headA i true)
  | .bE => some (epA K true)
  | .b3 => none
  | .b4 j _ => some (pinA K j false)
  | .b5 i => some (dataA i true)
  | .b6 => none

/-- The value an atomic store writes: a node's address is 1 in its own
    cell; a pin writes one more than the epoch it read; the advance writes 1. -/
def wvOf : St → Nat
  | .rP e => e + 1
  | .b1 _ => 1
  | .bE => 1
  | _ => 0

def isFence : St → Bool
  | .rF => true
  | .b3 => true
  | _ => false

def isR : St → Bool
  | .rE | .rP _ | .rF | .rL _ | .rR _ | .rS _ | .rC => true
  | _ => false

section
variable (X : Exec) (K : Nat) (val : Nat → Nat)

def ctl (t : Nat) : Nat → St
  | 0 => start t
  | j + 1 => next K X.nt (ctl t j) (val (X.id t j))

def stAt (e : Nat) : St := ctl X K val (X.th e) (X.ix e)

/-- `Hazard`'s RC11 facts plus read coherence, for `K ≥ 1` nodes. -/
structure HPGraph (rf : Nat → Option Nat) (mo sc : Nat → Nat → Prop) : Prop where
  hX : X.ok
  K_pos : 0 < K
  acc : ∀ e, e < X.N → X.acc e = accOf K (X.th e) (stAt X K val e)
  rf_load : ∀ e a, e < X.N → X.acc e = some a → a.atomic = true → a.write = false →
    (rf e = none ∧ val e = 0) ∨
    ∃ w b, rf e = some w ∧ w < X.N ∧ X.acc w = some b ∧ b.write = true ∧ b.atomic = true ∧
      b.blk = a.blk ∧ b.off = a.off ∧ val e = wvOf (stAt X K val w)
  sw : ∀ e w, e < X.N → rf e = some w → X.sw w e
  mo_asym : ∀ a b, mo a b → ¬ mo b a
  mo_po : ∀ a b x y, a < X.N → b < X.N → X.acc a = some x → X.acc b = some y →
    x.write = true → y.write = true → x.atomic = true → y.atomic = true →
    x.blk = y.blk → x.off = y.off → X.po a b → mo a b
  sc_total : ∀ f g, f < X.N → g < X.N → isFence (stAt X K val f) = true →
    isFence (stAt X K val g) = true → f ≠ g → sc f g ∨ sc g f
  fence : ∀ w f g r x y, w < X.N → f < X.N → g < X.N → r < X.N →
    X.acc w = some x → x.write = true → x.atomic = true →
    X.acc r = some y → y.write = false → y.atomic = true → x.blk = y.blk → x.off = y.off →
    isFence (stAt X K val f) = true → isFence (stAt X K val g) = true →
    X.po w f → sc f g → X.po g r → ∃ w', rf r = some w' ∧ (w' = w ∨ mo w w')
  coh : ∀ r w w' x y, r < X.N → rf r = some w → X.acc w = some x → X.acc w' = some y →
    y.write = true → y.atomic = true → x.blk = y.blk → x.off = y.off →
    X.hb w w' → X.hb w' r → False
end

/-! ### The control flow -/

theorem next_R (K nt v : Nat) (s : St) (h : isR s = true) : isR (next K nt s v) = true := by
  cases s <;> simp only [isR] at h <;> simp only [next] <;> (repeat' split) <;> first | rfl | exact absurd h (by decide)

theorem next_B (K nt v : Nat) (s : St) (h : isR s = false) : isR (next K nt s v) = false := by
  cases s <;> simp only [isR] at h <;> simp only [next] <;> (repeat' split) <;> first | rfl | exact absurd h (by decide)

section Inv
variable {K nt v : Nat} {s : St}
theorem inv_rE (h : next K nt s v = .rE) : s = .rC := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_rP {e : Nat} (h : next K nt s v = .rP e) : s = .rE ∧ v = e := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_rF (h : next K nt s v = .rF) : ∃ e, s = .rP e := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_rL {i : Nat} (h : next K nt s v = .rL i) :
    (i = 0 ∧ s = .rF) ∨ (1 ≤ i ∧ i < K ∧ (s = .rR (i - 1) ∨ s = .rS (i - 1))) := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all <;> (try omega)
theorem inv_rR {i : Nat} (h : next K nt s v = .rR i) : s = .rL i ∧ v = 1 := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_rS {i : Nat} (h : next K nt s v = .rS i) : s = .rL i ∧ v ≠ 1 := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_rC (h : next K nt s v = .rC) : ∃ j, K ≤ j + 1 ∧ (s = .rR j ∨ s = .rS j) := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all <;> (try omega)
theorem inv_b0 {i : Nat} (h : next K nt s v = .b0 i) : 1 ≤ i ∧ i < K ∧ s = .b0 (i - 1) := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all <;> (try omega)
theorem inv_b1 {i : Nat} (h : next K nt s v = .b1 i) :
    (i = 0 ∧ ∃ j, K ≤ j + 1 ∧ s = .b0 j) ∨ (1 ≤ i ∧ i < K ∧ s = .b1 (i - 1)) := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all <;> (try omega)
theorem inv_b2 {i : Nat} (h : next K nt s v = .b2 i) :
    (i = 0 ∧ ∃ j, K ≤ j + 1 ∧ s = .b1 j) ∨ (1 ≤ i ∧ i < K ∧ s = .b2 (i - 1)) := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all <;> (try omega)
theorem inv_bE (h : next K nt s v = .bE) : ∃ j, K ≤ j + 1 ∧ s = .b2 j := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all <;> (try omega)
theorem inv_b3 (h : next K nt s v = .b3) :
    s = .bE ∨ ∃ j sn, s = .b4 j sn ∧ ¬ j + 1 < nt := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all
theorem inv_b4 {j' : Nat} {sn' : Bool} (h : next K nt s v = .b4 j' sn') :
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
theorem inv_b5 {i : Nat} (h : next K nt s v = .b5 i) :
    (i = 0 ∧ ((s = .b3 ∧ ¬ 1 < nt) ∨
      ∃ j sn, s = .b4 j sn ∧ ¬ j + 1 < nt ∧ sn = false ∧ v ≠ 1)) ∨
    (1 ≤ i ∧ i < K ∧ s = .b5 (i - 1)) := by
  cases s <;> simp only [next] at h <;> (repeat' split at h) <;> simp_all <;> (try omega)
end Inv

/-- Indexed states carry an index below `K`. -/
def IdxOK (K : Nat) : St → Prop
  | .rL i | .rR i | .rS i | .b0 i | .b1 i | .b2 i | .b5 i => i < K
  | _ => True

theorem next_idx {K nt v : Nat} {s : St} (hK : 0 < K) (h : IdxOK K s) : IdxOK K (next K nt s v) := by
  cases s with
  | rE => trivial
  | rP _ => trivial
  | rF => exact hK
  | rL i => show IdxOK K (if v = 1 then _ else _); split <;> exact h
  | rR i => show IdxOK K (if i + 1 < K then _ else _); split <;> first | trivial | (show _ < K; omega)
  | rS i => show IdxOK K (if i + 1 < K then _ else _); split <;> first | trivial | (show _ < K; omega)
  | rC => trivial
  | b0 i => show IdxOK K (if i + 1 < K then _ else _); split <;> (show _ < K; omega)
  | b1 i => show IdxOK K (if i + 1 < K then _ else _); split <;> (show _ < K; omega)
  | b2 i => show IdxOK K (if i + 1 < K then _ else _); split <;> first | trivial | (show _ < K; omega)
  | bE => trivial
  | b3 => show IdxOK K (if 1 < nt then _ else _); split <;> first | trivial | (show _ < K; omega)
  | b4 j sn =>
    show IdxOK K (if j + 1 < nt then _ else if _ then _ else _)
    split
    · trivial
    · split <;> first | trivial | (show _ < K; omega)
  | b5 i => show IdxOK K (if i + 1 < K then _ else _); split <;> first | trivial | (show _ < K; omega)
  | b6 => trivial

/-- A reclaimer state at or after its first fence. -/
def isLate : St → Prop
  | .b3 | .b4 _ _ | .b5 _ | .b6 => True
  | _ => False

theorem next_late {K nt v : Nat} {s : St} (h : isLate s) : isLate (next K nt s v) := by
  cases s with
  | b3 => show isLate (if 1 < nt then _ else _); split <;> trivial
  | b4 j sn =>
    show isLate (if j + 1 < nt then _ else if _ then _ else _)
    split
    · trivial
    · split <;> trivial
  | b5 i => show isLate (if i + 1 < K then _ else _); split <;> trivial
  | b6 => trivial
  | _ => exact h.elim

section Ctl
variable {X : Exec} {K : Nat} {val : Nat → Nat}

theorem ctl_succ (t k : Nat) : ctl X K val t (k + 1) = next K X.nt (ctl X K val t k) (val (X.id t k)) := rfl

theorem ctl_R {t : Nat} (ht : t ≠ 0) : ∀ k, isR (ctl X K val t k) = true := by
  intro k
  induction k with
  | zero => simp [ctl, start, ht, isR]
  | succ k ih => rw [ctl_succ]; exact next_R _ _ _ _ ih

theorem ctl_B : ∀ k, isR (ctl X K val 0 k) = false := by
  intro k
  induction k with
  | zero => simp [ctl, start, isR]
  | succ k ih => rw [ctl_succ]; exact next_B _ _ _ _ ih

theorem ctl_idx (hK : 0 < K) (t : Nat) : ∀ k, IdxOK K (ctl X K val t k) := by
  intro k
  induction k with
  | zero => unfold ctl start; split <;> simp [IdxOK, hK]
  | succ k ih => rw [ctl_succ]; exact next_idx hK ih

/-! #### The reclaimer's straight-line prefix -/

theorem ctl0_b0 (hK : 0 < K) : ∀ i, i < K → ctl X K val 0 i = .b0 i := by
  intro i
  induction i with
  | zero => intro _; simp [ctl, start]
  | succ i ih => intro h; rw [ctl_succ, ih (by omega)]; simp only [next]; rw [if_pos h]

theorem ctl0_b1 (hK : 0 < K) : ∀ i, i < K → ctl X K val 0 (K + i) = .b1 i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [show K + 0 = (K - 1) + 1 by omega, ctl_succ, ctl0_b0 hK _ (by omega)]
    simp only [next]; rw [if_neg (by omega)]
  | succ i ih => intro h; rw [show K + (i + 1) = (K + i) + 1 by omega, ctl_succ, ih (by omega)]; simp only [next]; rw [if_pos h]

theorem ctl0_b2 (hK : 0 < K) : ∀ i, i < K → ctl X K val 0 (2 * K + i) = .b2 i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [show 2 * K + 0 = (K + (K - 1)) + 1 by omega, ctl_succ, ctl0_b1 hK _ (by omega)]
    simp only [next]; rw [if_neg (by omega)]
  | succ i ih => intro h; rw [show 2 * K + (i + 1) = (2 * K + i) + 1 by omega, ctl_succ, ih (by omega)]; simp only [next]; rw [if_pos h]

theorem ctl0_bE (hK : 0 < K) : ctl X K val 0 (3 * K) = .bE := by
  rw [show 3 * K = (2 * K + (K - 1)) + 1 by omega, ctl_succ, ctl0_b2 hK _ (by omega)]
  simp only [next]; rw [if_neg (by omega)]

theorem ctl0_b3 (hK : 0 < K) : ctl X K val 0 (3 * K + 1) = .b3 := by
  rw [ctl_succ, ctl0_bE hK]; rfl

theorem ctl0_late (hK : 0 < K) : ∀ k, 3 * K + 1 ≤ k → isLate (ctl X K val 0 k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 3 * K + 1 ≤ k
    · rw [ctl_succ]; exact next_late (ih h)
    · rw [show k + 1 = 3 * K + 1 by omega, ctl0_b3 hK]; trivial

/-- The reclaimer's state at every position before its first fence. -/
theorem ctl0_early (hK : 0 < K) (k : Nat) (hk : k < 3 * K + 1) :
    (k < K ∧ ctl X K val 0 k = .b0 k) ∨ (K ≤ k ∧ k < 2 * K ∧ ctl X K val 0 k = .b1 (k - K)) ∨
    (2 * K ≤ k ∧ k < 3 * K ∧ ctl X K val 0 k = .b2 (k - 2 * K)) ∨ (k = 3 * K ∧ ctl X K val 0 k = .bE) := by
  by_cases h1 : k < K
  · exact Or.inl ⟨h1, ctl0_b0 hK k h1⟩
  by_cases h2 : k < 2 * K
  · refine Or.inr (Or.inl ⟨by omega, h2, ?_⟩)
    have := ctl0_b1 (X := X) (val := val) hK (k - K) (by omega); rwa [show K + (k - K) = k by omega] at this
  by_cases h3 : k < 3 * K
  · refine Or.inr (Or.inr (Or.inl ⟨by omega, h3, ?_⟩))
    have := ctl0_b2 (X := X) (val := val) hK (k - 2 * K) (by omega); rwa [show 2 * K + (k - 2 * K) = k by omega] at this
  · have : k = 3 * K := by omega
    subst this; exact Or.inr (Or.inr (Or.inr ⟨rfl, ctl0_bE hK⟩))

theorem pos_b1 (hK : 0 < K) {k i : Nat} (h : ctl X K val 0 k = .b1 i) : k = K + i ∧ i < K := by
  by_cases hk : k < 3 * K + 1
  · rcases ctl0_early (X := X) (val := val) hK k hk with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
      rw [h] at e <;> cases e; omega
  · have := ctl0_late (X := X) (val := val) hK k (by omega); rw [h] at this; exact this.elim

theorem pos_b2 (hK : 0 < K) {k i : Nat} (h : ctl X K val 0 k = .b2 i) : k = 2 * K + i ∧ i < K := by
  by_cases hk : k < 3 * K + 1
  · rcases ctl0_early (X := X) (val := val) hK k hk with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
      rw [h] at e <;> cases e; omega
  · have := ctl0_late (X := X) (val := val) hK k (by omega); rw [h] at this; exact this.elim

theorem pos_bE (hK : 0 < K) {k : Nat} (h : ctl X K val 0 k = .bE) : k = 3 * K := by
  by_cases hk : k < 3 * K + 1
  · rcases ctl0_early (X := X) (val := val) hK k hk with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
      rw [h] at e <;> cases e; omega
  · have := ctl0_late (X := X) (val := val) hK k (by omega); rw [h] at this; exact this.elim

theorem pos_b0 (hK : 0 < K) {k i : Nat} (h : ctl X K val 0 k = .b0 i) : k = i ∧ i < K := by
  by_cases hk : k < 3 * K + 1
  · rcases ctl0_early (X := X) (val := val) hK k hk with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
      rw [h] at e <;> cases e; omega
  · have := ctl0_late (X := X) (val := val) hK k (by omega); rw [h] at this; exact this.elim

/-- Where the reclaimer's loop states can occur. -/
theorem ctl0_loop (hK : 0 < K) (k : Nat) : (ctl X K val 0 k = .b3 → 3 * K + 1 ≤ k) ∧
    (∀ j sn, ctl X K val 0 k = .b4 j sn → 3 * K + 2 ≤ k ∧ 1 ≤ j ∧ j < X.nt) ∧
    (ctl X K val 0 k = .b5 0 → 3 * K + 2 ≤ k) := by
  induction k with
  | zero => simp [ctl, start]
  | succ k ih =>
    obtain ⟨i3, i4, _⟩ := ih
    rw [ctl_succ]
    refine ⟨fun h => ?_, fun j sn h => ?_, fun h => ?_⟩
    · rcases inv_b3 h with e | ⟨j, sn, e, _⟩
      · have := pos_bE hK e; omega
      · have := (i4 j sn e).1; omega
    · rcases inv_b4 h with ⟨e, h1, hj, _⟩ | ⟨j0, sn0, e, h1, hj, _⟩
      · have := i3 e; omega
      · have := i4 j0 sn0 e; omega
    · rcases inv_b5 h with ⟨_, ⟨e, _⟩ | ⟨j0, sn0, e, _⟩⟩ | ⟨h1, _⟩
      · have := i3 e; omega
      · have := (i4 j0 sn0 e).1; omega
      · omega

theorem ctl0_b4 (hK : 0 < K) {k j : Nat} {sn : Bool} (h : ctl X K val 0 k = .b4 j sn) :
    3 * K + 2 ≤ k ∧ 1 ≤ j ∧ j < X.nt := (ctl0_loop hK k).2.1 j sn h

/-- A scan load with nothing seen so far sits `j` steps after a fence, and
    every earlier load of its round read a value other than `n`. -/
theorem round_back (hK : 0 < K) : ∀ j k, 1 ≤ j → ctl X K val 0 k = .b4 j false →
    j ≤ k ∧ ctl X K val 0 (k - j) = .b3 ∧
    ∀ i, 1 ≤ i → i < j → ctl X K val 0 (k - j + i) = .b4 i false ∧ val (X.id 0 (k - j + i)) ≠ 1 := by
  intro j
  induction j with
  | zero => intro _ _ h; omega
  | succ j ih =>
    intro k _ h
    have k4 := (ctl0_b4 hK h).1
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
      have j1 := (ctl0_b4 hK e).2.1
      obtain ⟨_, hb, hall⟩ := ih k' j1 (by rw [e, hs.1])
      refine ⟨by omega, by rw [show k' + 1 - (j0 + 1) = k' - j0 by omega]; exact hb, fun i i1 i2 => ?_⟩
      rw [show k' + 1 - (j0 + 1) = k' - j0 by omega]
      by_cases hi : i = j0
      · subst hi
        rw [show k' - i + i = k' by omega, e, hs.1]; exact ⟨rfl, hs.2⟩
      · exact hall i i1 (by omega)

/-- The first free sits right after a whole round of scans that saw no
    reader pinned in epoch 0. -/
theorem free_round (hK : 0 < K) (hn : 1 ≤ X.nt) {k : Nat} (h : ctl X K val 0 k = .b5 0) :
    X.nt ≤ k ∧ ctl X K val 0 (k - X.nt) = .b3 ∧
    ∀ i, 1 ≤ i → i < X.nt → ctl X K val 0 (k - X.nt + i) = .b4 i false ∧
      val (X.id 0 (k - X.nt + i)) ≠ 1 := by
  have k4 := (ctl0_loop hK k).2.2 h
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [ctl_succ] at h
  rcases inv_b5 h with ⟨_, ⟨e, h1⟩ | ⟨j, sn, e, h1, hs, hv⟩⟩ | ⟨h1, _⟩
  · have hn1 : X.nt = 1 := by omega
    rw [hn1]; exact ⟨by omega, by simpa using e, fun i _ _ => by omega⟩
  · have j1 := (ctl0_b4 hK e).2
    have hjn : j = X.nt - 1 := by omega
    subst hs
    obtain ⟨_, hb, hall⟩ := round_back (X := X) (val := val) hK j k' j1.1 e
    refine ⟨by omega, by rw [show k' + 1 - X.nt = k' - j by omega]; exact hb, fun i i1 i2 => ?_⟩
    rw [show k' + 1 - X.nt = k' - j by omega]
    by_cases hi : i = j
    · subst hi; rw [show k' - i + i = k' by omega, e]; exact ⟨rfl, hv⟩
    · exact hall i i1 (by omega)
  · omega

/-- The frees follow one another, then the reclaimer stops. -/
theorem frees_fwd {k : Nat} (h : ctl X K val 0 k = .b5 0) :
    ∀ i, (i < K → ctl X K val 0 (k + i) = .b5 i) ∧ (K ≤ i → 0 < K → ctl X K val 0 (k + i) = .b6) := by
  intro i
  induction i with
  | zero => exact ⟨fun _ => h, fun h1 h2 => by omega⟩
  | succ i ih =>
    refine ⟨fun hi => ?_, fun hi hK => ?_⟩
    · rw [show k + (i + 1) = (k + i) + 1 by omega, ctl_succ, ih.1 (by omega)]
      simp only [next]; rw [if_pos hi]
    · rw [show k + (i + 1) = (k + i) + 1 by omega, ctl_succ]
      by_cases h1 : i + 1 = K
      · rw [ih.1 (by omega)]; simp only [next]; rw [if_neg (by omega)]
      · rw [ih.2 (by omega) hK]; rfl

theorem free_back (hK : 0 < K) : ∀ i k, ctl X K val 0 k = .b5 i → i ≤ k ∧ ctl X K val 0 (k - i) = .b5 0 := by
  intro i
  induction i with
  | zero => intro k h; exact ⟨by omega, by simpa using h⟩
  | succ i ih =>
    intro k h
    rcases k with _ | k
    · simp [ctl, start] at h
    · rw [ctl_succ] at h
      rcases inv_b5 h with ⟨h1, _⟩ | ⟨_, _, e⟩
      · omega
      · obtain ⟨a, b⟩ := ih k (by simpa using e)
        exact ⟨by omega, by rw [show k + 1 - (i + 1) = k - i by omega]; exact b⟩

theorem b50_unique (hK : 0 < K) {k k' : Nat} (h : ctl X K val 0 k = .b5 0) (h' : ctl X K val 0 k' = .b5 0) :
    k = k' := by
  rcases Nat.lt_trichotomy k k' with l | l | l
  · by_cases hk : k' - k < K
    · have := (frees_fwd h (k' - k)).1 hk; rw [show k + (k' - k) = k' by omega, h'] at this
      injection this with e; omega
    · have := (frees_fwd h (k' - k)).2 (by omega) hK; rw [show k + (k' - k) = k' by omega, h'] at this; cases this
  · exact l
  · by_cases hk : k - k' < K
    · have := (frees_fwd h' (k - k')).1 hk; rw [show k' + (k - k') = k by omega, h] at this
      injection this with e; omega
    · have := (frees_fwd h' (k - k')).2 (by omega) hK; rw [show k' + (k - k') = k by omega, h] at this; cases this

/-! #### A reader's rounds -/

theorem r_back_L {t : Nat} (ht : t ≠ 0) : ∀ i k, ctl X K val t k = .rL i →
    3 + 2 * i ≤ k ∧ ctl X K val t (k - 1 - 2 * i) = .rF ∧
      ctl X K val t (k - 2 - 2 * i) = .rP (val (X.id t (k - 3 - 2 * i))) ∧
      ctl X K val t (k - 3 - 2 * i) = .rE := by
  intro i
  induction i with
  | zero =>
    intro k h
    rcases k with _ | _ | _ | k
    · simp [ctl, start, ht] at h
    · rw [ctl_succ] at h
      rcases inv_rL h with ⟨_, h1⟩ | ⟨h1, _⟩
      · simp [ctl, start, ht] at h1
      · omega
    · rw [ctl_succ] at h
      rcases inv_rL h with ⟨_, h1⟩ | ⟨h1, _⟩
      · rw [ctl_succ] at h1; obtain ⟨e, h2⟩ := inv_rF h1; simp [ctl, start, ht] at h2
      · omega
    · rw [ctl_succ] at h
      rcases inv_rL h with ⟨_, h1⟩ | ⟨h1, _⟩
      · rw [ctl_succ] at h1
        obtain ⟨e, h2⟩ := inv_rF h1
        rw [ctl_succ] at h2
        obtain ⟨h3, hv⟩ := inv_rP h2
        refine ⟨by omega, ?_, ?_, ?_⟩
        · show ctl X K val t (k + 2) = .rF; rw [ctl_succ]; exact h1
        · show ctl X K val t (k + 1) = .rP (val (X.id t k)); rw [ctl_succ, h3, hv]; rfl
        · show ctl X K val t k = .rE; exact h3
      · omega
  | succ i ih =>
    intro k h
    rcases k with _ | _ | k
    · simp [ctl, start, ht] at h
    · rw [ctl_succ] at h
      rcases inv_rL h with ⟨h0, _⟩ | ⟨_, _, h1 | h1⟩
      · omega
      · rw [show i + 1 - 1 = i by omega] at h1; simp [ctl, start, ht] at h1
      · rw [show i + 1 - 1 = i by omega] at h1; simp [ctl, start, ht] at h1
    · rw [ctl_succ] at h
      rcases inv_rL h with ⟨h0, _⟩ | ⟨_, _, h1 | h1⟩
      · omega
      all_goals
        rw [show i + 1 - 1 = i by omega, ctl_succ] at h1
        first
          | (have h2 := (inv_rR h1).1)
          | (have h2 := (inv_rS h1).1)
        obtain ⟨a, b, c, d⟩ := ih k h2
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rw [show k + 1 + 1 - 1 - 2 * (i + 1) = k - 1 - 2 * i by omega]; exact b
        · rw [show k + 1 + 1 - 2 - 2 * (i + 1) = k - 2 - 2 * i by omega,
            show k + 1 + 1 - 3 - 2 * (i + 1) = k - 3 - 2 * i by omega]; exact c
        · rw [show k + 1 + 1 - 3 - 2 * (i + 1) = k - 3 - 2 * i by omega]; exact d

theorem r_back_R {t k i : Nat} (h : ctl X K val t k = .rR i) (ht : t ≠ 0) :
    1 ≤ k ∧ ctl X K val t (k - 1) = .rL i ∧ val (X.id t (k - 1)) = 1 := by
  rcases k with _ | k
  · simp [ctl, start, ht] at h
  · rw [ctl_succ] at h
    exact ⟨by omega, (inv_rR h).1, (inv_rR h).2⟩

theorem r_back_S {t k i : Nat} (h : ctl X K val t k = .rS i) (ht : t ≠ 0) :
    1 ≤ k ∧ ctl X K val t (k - 1) = .rL i ∧ val (X.id t (k - 1)) ≠ 1 := by
  rcases k with _ | k
  · simp [ctl, start, ht] at h
  · rw [ctl_succ] at h
    exact ⟨by omega, (inv_rS h).1, (inv_rS h).2⟩

/-- From a reader's fence, its section: the loads of `head[0..K-1]`, each
    followed by a read of the node or a skip, then the unpin. -/
theorem r_fwd_F {t kF : Nat} (h : ctl X K val t kF = .rF) : ∀ i, i < K →
    ctl X K val t (kF + 1 + 2 * i) = .rL i ∧
      (ctl X K val t (kF + 2 + 2 * i) = .rR i ∨ ctl X K val t (kF + 2 + 2 * i) = .rS i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h1 : ctl X K val t (kF + 1 + 2 * 0) = .rL 0 := by rw [show kF + 1 + 2 * 0 = kF + 1 by omega, ctl_succ, h]; rfl
    refine ⟨h1, ?_⟩
    rw [show kF + 2 + 2 * 0 = (kF + 1 + 2 * 0) + 1 by omega, ctl_succ, h1]; simp only [next]; split <;> simp
  | succ i ih =>
    intro hi
    obtain ⟨_, h2⟩ := ih (by omega)
    have h1 : ctl X K val t (kF + 1 + 2 * (i + 1)) = .rL (i + 1) := by
      rw [show kF + 1 + 2 * (i + 1) = (kF + 2 + 2 * i) + 1 by omega, ctl_succ]
      rcases h2 with h2 | h2 <;> rw [h2] <;> simp only [next] <;> rw [if_pos hi]
    refine ⟨h1, ?_⟩
    rw [show kF + 2 + 2 * (i + 1) = (kF + 1 + 2 * (i + 1)) + 1 by omega, ctl_succ, h1]; simp only [next]; split <;> simp

theorem r_fwd_C (hK : 0 < K) {t kF : Nat} (h : ctl X K val t kF = .rF) :
    ctl X K val t (kF + 1 + 2 * K) = .rC := by
  obtain ⟨_, h2⟩ := r_fwd_F h (K - 1) (by omega)
  rw [show kF + 1 + 2 * K = (kF + 2 + 2 * (K - 1)) + 1 by omega, ctl_succ]
  rcases h2 with h2 | h2 <;> rw [h2] <;> simp only [next] <;> rw [if_neg (by omega)]

theorem r_back_C (hK : 0 < K) {t k : Nat} (ht : t ≠ 0) (h : ctl X K val t k = .rC) :
    2 * K + 1 ≤ k ∧ ctl X K val t (k - 1 - 2 * K) = .rF := by
  rcases k with _ | k
  · simp [ctl, start, ht] at h
  · rw [ctl_succ] at h
    obtain ⟨j, hj, h1⟩ := inv_rC h
    have jK : j < K := by
      have := ctl_idx (X := X) (val := val) hK t k
      rcases h1 with h1 | h1 <;> rw [h1] at this <;> exact this
    have hj' : j = K - 1 := by omega
    subst hj'
    have hL : ctl X K val t (k - 1) = .rL (K - 1) := by
      rcases h1 with h1 | h1
      · exact (r_back_R h1 ht).2.1
      · exact (r_back_S h1 ht).2.1
    have k1 : 1 ≤ k := by
      rcases h1 with h1 | h1
      · exact (r_back_R h1 ht).1
      · exact (r_back_S h1 ht).1
    obtain ⟨a, b, _, _⟩ := r_back_L ht (K - 1) (k - 1) hL
    refine ⟨by omega, ?_⟩
    rw [show k + 1 - 1 - 2 * K = k - 1 - 1 - 2 * (K - 1) by omega]; exact b

/-- In a section, `head[j]` is loaded at one position. -/
theorem sec_load {t kF p j : Nat} (h : ctl X K val t kF = .rF) (hp1 : kF + 1 ≤ p) (hp2 : p ≤ kF + 2 * K)
    (hl : ctl X K val t p = .rL j) : p = kF + 1 + 2 * j ∧ j < K := by
  have d2 : (p - kF - 1) % 2 = 0 ∨ (p - kF - 1) % 2 = 1 := by omega
  rcases d2 with d | d
  · have hm := r_fwd_F h ((p - kF - 1) / 2) (by omega)
    rw [show kF + 1 + 2 * ((p - kF - 1) / 2) = p by omega, hl] at hm
    injection hm.1 with e; subst e; omega
  · have hm := r_fwd_F h ((p - kF - 1) / 2) (by omega)
    rw [show kF + 2 + 2 * ((p - kF - 1) / 2) = p by omega, hl] at hm
    rcases hm.2 with e | e <;> cases e

end Ctl

/-! ### The Stake flow's ingredients -/

section Defs
variable (X : Exec) (K : Nat) (val : Nat → Nat)

/-- The node a load of `head[i]` is about (`0` for any other event). -/
def nodeOf (r : Nat) : Nat :=
  match stAt X K val r with
  | .rL i => i
  | _ => 0

/-- A validating load: a reader's load of some `head[i]` that returned `n_i`. -/
def V (r : Nat) : Prop := r < X.N ∧ X.th r ≠ 0 ∧ (∃ i, stAt X K val r = .rL i) ∧ val r = 1

/-- A load of some `head[i]` (validating or not). -/
def isLoad (r : Nat) : Prop := r < X.N ∧ ∃ i, stAt X K val r = .rL i

/-- The unpin that ends a load's section. -/
def Cof (r : Nat) : Nat := X.id (X.th r) (X.ix r + 2 * (K - nodeOf X K val r))

def isUnpin (c : Nat) : Prop := c < X.N ∧ X.th c ≠ 0 ∧ stAt X K val c = .rC

/-- An unpin that returns at least one piece. -/
def Cret (c : Nat) : Prop := isUnpin X K val c ∧ ∃ r, V X K val r ∧ Cof X K val r = c

/-- The reclaimer's step right before its first free. -/
def isW (e : Nat) : Prop :=
  e < X.N ∧ X.th e = 0 ∧ X.ix e + 1 < X.len 0 ∧ ctl X K val 0 (X.ix e + 1) = .b5 0

/-- The reclaimer has collected every piece. -/
def done (e : Nat) : Prop := ∃ k, k ≤ X.ix e + 1 ∧ k < X.len 0 ∧ ctl X K val 0 k = .b5 0

/-- Node `i`'s publishing store exists. -/
def hasB1 (i : Nat) : Prop := 0 < X.nt ∧ K + i < X.len 0

/-- A reader event inside a pinned section (after its fence, before its unpin),
    and where that section's loads start. -/
def inSec (e : Nat) : Prop := ∃ i, stAt X K val e = .rL i ∨ stAt X K val e = .rR i ∨ stAt X K val e = .rS i
def secStart (e : Nat) : Nat :=
  match stAt X K val e with
  | .rL i => X.ix e - 2 * i
  | .rR i => X.ix e - 1 - 2 * i
  | .rS i => X.ix e - 1 - 2 * i
  | _ => 0
end Defs

def piece (r : Nat) : Pc := ⟨fun i => if i = r then 1 else 0⟩
def full : Pc := ⟨fun _ => 1⟩

section Defs2
variable (X : Exec) (K : Nat) (val : Nat → Nat)

/-- A reader holds the pieces its section's validating loads took so far. -/
noncomputable def held (e : Nat) : Pc :=
  ⟨fun key => if inSec X K val e ∧ V X K val key ∧ X.th key = X.th e ∧
    secStart X K val e ≤ X.ix key ∧ X.ix key ≤ X.ix e then 1 else 0⟩

/-- An unpin returns, in one message, the pieces of every load of its section that validated. -/
noncomputable def own (c : Nat) : Pc :=
  ⟨fun key => if isUnpin X K val c ∧ V X K val key ∧ X.th key = X.th c ∧
    X.ix c - 2 * K ≤ X.ix key ∧ X.ix key < X.ix c then 1 else 0⟩

/-- Pieces the reclaimer has deposited by event `e`: those of loads of
    `head[i]`, from node `i`'s publish on. -/
def pubd (e key : Nat) : Prop := key < X.N ∧ ∃ i, stAt X K val key = .rL i ∧ K + i ≤ X.ix e
noncomputable def rest (e : Nat) : Pc := ⟨fun key => if pubd X K val e key then 0 else 1⟩

/-- Every piece of a load, deposited once. -/
noncomputable def stat (key : Nat) : Nat := if isLoad X K val key then 1 else 0

noncomputable def wTarget (key : Nat) : Nat := if V X K val key then Cof X K val key else X.N + key

def wW (m : Nat) : Prop := if m < X.N then Cret X K val m else ¬ V X K val (m - X.N)

/-- The Stake flow. Messages `0..N-1` are the events' own (an unpin
    returns its section's pieces); message `N + r` is piece `r`, deposited
    by the publish of the node load `r` reads. A validating load withdraws
    its piece; the reclaimer's step before its first free withdraws every
    returned piece and every piece no load took. -/
noncomputable def hpFlow : Flow Pc where
  init t := if t = 0 then full else empty
  post e := if X.th e = 0 then (if done X K val e then full else rest X K val e) else held X K val e
  M := X.N + X.N
  msrc m := if m < X.N then m else X.id 0 (K + nodeOf X K val (m - X.N))
  dep m := if m < X.N then own X K val m
    else if isLoad X K val (m - X.N) ∧ hasB1 X K (nodeOf X K val (m - X.N)) then piece (m - X.N) else empty
  wd e := if V X K val e then [X.N + e]
    else if isW X K val e then (List.range (X.N + X.N)).filter (fun m => decide (wW X K val m)) else []

/-- Data accesses need a piece to read and every piece to write; atomics are free. -/
def hpPerm : Perm Pc where
  perm x a := a.size = 1 ∧
    (if a.atomic then a.blk = 0 else
      (a.blk = 1 ∧ (if a.write then ∀ i, 1 ≤ x.f i else ∃ i, 1 ≤ x.f i)))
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
    · obtain ⟨_, pa⟩ := pa
      obtain ⟨_, pb⟩ := pb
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

/-! ### Events, accesses and sources -/

section Facts
variable {X : Exec} {K : Nat} {val : Nat → Nat} {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop}

theorem stAt_id (hX : X.ok) {t j : Nat} (ht : t < X.nt) (hj : j < X.len t) :
    stAt X K val (X.id t j) = ctl X K val t j := by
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

theorem stIdx (G : HPGraph X K val rf mo sc) (e : Nat) : IdxOK K (stAt X K val e) :=
  ctl_idx G.K_pos _ _

/-- Every atomic store is a pin or unpin of a reader, a `head[i]` store
    of the reclaimer, or its epoch advance. -/
theorem store_cases (G : HPGraph X K val rf mo sc) {w : Nat} {b : Access} (wN : w < X.N)
    (hb : X.acc w = some b) (hw : b.write = true) (ha : b.atomic = true) :
    (X.th w ≠ 0 ∧ ((∃ e, stAt X K val w = .rP e) ∨ stAt X K val w = .rC) ∧ b.blk = 0 ∧
      b.off = K + 1 + X.th w) ∨
    (X.th w = 0 ∧ ∃ i, i < K ∧ (stAt X K val w = .b1 i ∨ stAt X K val w = .b2 i) ∧ b.blk = 0 ∧ b.off = i) ∨
    (X.th w = 0 ∧ stAt X K val w = .bE ∧ b.blk = 0 ∧ b.off = K) := by
  have hI := stIdx G w
  rw [G.acc w wN] at hb
  by_cases ht : X.th w = 0
  · have hB : isR (stAt X K val w) = false := by unfold stAt; rw [ht]; exact ctl_B _
    generalize stAt X K val w = s at hB hb hI ⊢
    cases s <;> simp [isR, accOf, pinA, headA, dataA, epA, IdxOK] at hB hb hI <;> subst hb <;> simp_all
  · have hR : isR (stAt X K val w) = true := ctl_R ht _
    generalize stAt X K val w = s at hR hb hI ⊢
    cases s <;> simp [isR, accOf, pinA, headA, dataA, epA, IdxOK] at hR hb hI <;> subst hb <;> simp_all

/-- A load of `head[i]` that returns `n_i` reads node `i`'s publish. -/
theorem vsrc (G : HPGraph X K val rf mo sc) {r i : Nat} (hr : V X K val r) (hi : stAt X K val r = .rL i) :
    rf r = some (X.id 0 (K + i)) ∧ i < K ∧ 0 < X.nt ∧ K + i < X.len 0 ∧ X.id 0 (K + i) < X.N := by
  obtain ⟨rN, rth, _, rv⟩ := hr
  have hacc : X.acc r = some (headA i false) := by rw [G.acc r rN, hi]; rfl
  rcases G.rf_load r _ rN hacc rfl rfl with ⟨_, h0⟩ | ⟨w, b, hrf, wN, hb, bw, ba, bblk, boff, hv⟩
  · rw [rv] at h0; cases h0
  have hX := G.hX
  have iK : i < K := by have := stIdx G r; rw [hi] at this; exact this
  rcases store_cases G wN hb bw ba with ⟨_, _, _, ho⟩ | ⟨ht, j, jK, hs, _, ho⟩ | ⟨_, _, _, ho⟩
  · simp [headA] at boff; omega
  · simp [headA] at boff
    have ji : j = i := by omega
    subst ji
    rcases hs with hs | hs
    · have z : 0 < X.nt := by rw [← ht]; exact hX.th_lt w wN
      have hk := pos_b1 G.K_pos (show ctl X K val 0 (X.ix w) = .b1 j by unfold stAt at hs; rwa [ht] at hs)
      have hid : X.id 0 (K + j) = w := by rw [← ht, ← hk.1]; exact hX.id_th w wN
      have hl := hX.ix_lt w wN
      rw [ht, hk.1] at hl
      exact ⟨by rw [hrf, hid], jK, z, hl, by rw [hid]; exact wN⟩
    · rw [rv, hs] at hv; cases hv
  · simp [headA] at boff
    have := stIdx G r; rw [hi] at this; simp [IdxOK] at this; omega

theorem nodeOf_eq {r i : Nat} (h : stAt X K val r = .rL i) : nodeOf X K val r = i := by
  unfold nodeOf; rw [h]

/-- The one fact epochs add: a round that validates pinned with epoch 0. -/
theorem pin_epoch0 (G : HPGraph X K val rf mo sc) {t k i : Nat} (ht : t < X.nt) (rth : t ≠ 0)
    (hk : k < X.len t) (rst' : ctl X K val t k = .rL i) (rv : val (X.id t k) = 1) :
    val (X.id t (k - 3 - 2 * i)) = 0 := by
  have hX := G.hX
  have hK := G.K_pos
  obtain ⟨k3, _, _, cE⟩ := r_back_L rth i k rst'
  have lE : k - 3 - 2 * i < X.len t := by omega
  have LN : X.id t (k - 3 - 2 * i) < X.N := hX.id_lt _ _ ht lE
  have aL : X.acc (X.id t (k - 3 - 2 * i)) = some (epA K false) := by
    rw [G.acc _ LN, stAt_id hX ht lE, cE, hX.th_id _ _ ht lE]; rfl
  rcases G.rf_load _ _ LN aL rfl rfl with ⟨_, h0⟩ | ⟨w, b, hrf, wN, hb, bw, ba, bblk, boff, hv⟩
  · exact h0
  exfalso
  rcases store_cases G wN hb bw ba with ⟨_, _, _, ho⟩ | ⟨_, j, jK, _, _, ho⟩ | ⟨wth, ws, _, _⟩
  · simp [epA] at boff; omega
  · simp [epA] at boff; omega
  have z : 0 < X.nt := by rw [← wth]; exact hX.th_lt w wN
  have wix : X.ix w = 3 * K := by unfold stAt at ws; rw [wth] at ws; exact pos_bE hK ws
  have wl := hX.ix_lt w wN
  rw [wth, wix] at wl
  have wid : X.id 0 (3 * K) = w := by rw [← wth, ← wix]; exact hX.id_th w wN
  have rN : X.id t k < X.N := hX.id_lt _ _ ht hk
  have rsi : stAt X K val (X.id t k) = .rL i := by rw [stAt_id hX ht hk]; exact rst'
  have hr : V X K val (X.id t k) := ⟨rN, by rw [hX.th_id _ _ ht hk]; exact rth, ⟨i, rsi⟩, rv⟩
  obtain ⟨hsrc, iK, _, l1, B1N⟩ := vsrc G hr rsi
  have l2 : 2 * K + i < X.len 0 := by omega
  have B2N : X.id 0 (2 * K + i) < X.N := hX.id_lt _ _ z l2
  have aB1 : X.acc (X.id 0 (K + i)) = some (headA i true) := by
    rw [G.acc _ B1N, stAt_id hX z l1, ctl0_b1 hK i iK, hX.th_id _ _ z l1]; rfl
  have aB2 : X.acc (X.id 0 (2 * K + i)) = some (headA i true) := by
    rw [G.acc _ B2N, stAt_id hX z l2, ctl0_b2 hK i iK, hX.th_id _ _ z l2]; rfl
  have h12 : X.hb (X.id 0 (K + i)) (X.id 0 (2 * K + i)) := hb_po hX z l2 (by omega)
  have h2r : X.hb (X.id 0 (2 * K + i)) (X.id t k) := by
    have a1 : X.hb (X.id 0 (2 * K + i)) w := by rw [← wid]; exact hb_po hX z wl (by omega)
    have a2 : X.hb w (X.id t (k - 3 - 2 * i)) := Relation.TransGen.single ⟨wN, LN, Or.inr (G.sw _ _ LN hrf)⟩
    exact a1.trans (a2.trans (hb_po hX ht hk (by omega)))
  exact G.coh _ _ _ _ _ rN hsrc aB1 aB2 rfl rfl rfl rfl h12 h2r

theorem HPGraph.scF (G : HPGraph X K val rf mo sc) :
    FenceLog.SCFences X rf mo sc (fun e => isFence (stAt X K val e) = true) where
  total f g fN gN hf hg hne := G.sc_total f g fN gN hf hg hne
  rule w f g r wN fN gN rN hwr hf hg h1 h2 h3 := by
    obtain ⟨x, y, hx, xw, xa, hy, yw, ya, hb, ho⟩ := hwr
    exact G.fence w f g r x y wN fN gN rN hx xw xa hy yw ya hb ho hf hg h1 h2 h3

/-- The reader's side: a validating load of `head[i]` cannot see node `i`'s unlink. -/
theorem reader_side (G : HPGraph X K val rf mo sc) {r i : Nat} (hr : V X K val r)
    (hi : stAt X K val r = .rL i) (l2 : 2 * K + i < X.len 0) :
    ¬ FenceLog.sees rf mo r (X.id 0 (2 * K + i)) := by
  have hX := G.hX
  have hK := G.K_pos
  intro ⟨w', hrf, hw'⟩
  obtain ⟨hsrc, iK, z, l1, B1N⟩ := vsrc G hr hi
  have B2N : X.id 0 (2 * K + i) < X.N := hX.id_lt _ _ z l2
  have aB2 : X.acc (X.id 0 (2 * K + i)) = some (headA i true) := by
    rw [G.acc _ B2N, stAt_id hX z l2, ctl0_b2 hK i iK, hX.th_id _ _ z l2]; rfl
  rw [hsrc] at hrf; cases hrf
  have aB1 : X.acc (X.id 0 (K + i)) = some (headA i true) := by
    rw [G.acc _ B1N, stAt_id hX z l1, ctl0_b1 hK i iK, hX.th_id _ _ z l1]; rfl
  rcases hw' with h | h
  · have := congrArg X.ix h
    rw [hX.ix_id _ _ z l2, hX.ix_id _ _ z l1] at this; omega
  · have m := G.mo_po _ _ _ _ B1N B2N aB1 aB2 rfl rfl rfl rfl rfl rfl (po_id hX z l1 l2 (by omega))
    exact absurd h (G.mo_asym _ _ m)

/-- Inside a section (from its fence to just before its unpin) a reader stores nothing. -/
theorem sec_nostore (hK : 0 < K) {t kF p : Nat} (h : ctl X K val t kF = .rF) (hp1 : kF ≤ p)
    (hp2 : p ≤ kF + 2 * K) : (∀ e, ctl X K val t p ≠ .rP e) ∧ ctl X K val t p ≠ .rC := by
  by_cases h0 : p = kF
  · subst h0; rw [h]; exact ⟨fun e => by simp, by simp⟩
  have d2 : (p - kF - 1) % 2 = 0 ∨ (p - kF - 1) % 2 = 1 := by omega
  rcases d2 with d | d
  · have hm := (r_fwd_F h ((p - kF - 1) / 2) (by omega)).1
    rw [show kF + 1 + 2 * ((p - kF - 1) / 2) = p by omega] at hm
    rw [hm]; exact ⟨fun e => by simp, by simp⟩
  · have hm := (r_fwd_F h ((p - kF - 1) / 2) (by omega)).2
    rw [show kF + 2 + 2 * ((p - kF - 1) / 2) = p by omega] at hm
    rcases hm with hm | hm <;> rw [hm] <;> exact ⟨fun e => by simp, by simp⟩

/-- The reader's certificate for its own pin cell: a scan that sees the
    section's pin but reads something other than `n`'s epoch-0 pin read a
    later store, so the section's unpin happens before the scan. -/
theorem hazard_cert (G : HPGraph X K val rf mo sc) {t kF S : Nat} (ht : t < X.nt) (rth : t ≠ 0)
    (hF : kF < X.len t) (k1 : 1 ≤ kF) (cF : ctl X K val t kF = .rF) (cP : ctl X K val t (kF - 1) = .rP 0)
    (SN : S < X.N) (aS : X.acc S = some (pinA K t false)) (cSv : val S ≠ 1)
    (hs : FenceLog.sees rf mo S (X.id t (kF - 1))) :
    kF + 1 + 2 * K < X.len t ∧ X.hb (X.id t (kF + 1 + 2 * K)) S := by
  have hX := G.hX
  have hK := G.K_pos
  have hs' := hs
  obtain ⟨w', hrf, hw'⟩ := hs
  have lP : kF - 1 < X.len t := by omega
  let P := X.id t (kF - 1)
  have PN : P < X.N := hX.id_lt _ _ ht lP
  have aP : X.acc P = some (pinA K t true) := by
    rw [G.acc P PN]; show accOf K (X.th P) (stAt X K val (X.id t (kF - 1))) = _
    rw [stAt_id hX ht lP, cP]; simp only [P]; rw [hX.th_id _ _ ht lP]; rfl
  rcases G.rf_load S _ SN aS rfl rfl with ⟨h0, _⟩ | ⟨w, b, hrf2, wN, hb, bw, ba, bblk, boff, hv⟩
  · rw [hrf] at h0; cases h0
  rw [hrf] at hrf2; cases hrf2
  have wt : X.th w' = t ∧ ((∃ e, stAt X K val w' = .rP e) ∨ stAt X K val w' = .rC) := by
    rcases store_cases G wN hb bw ba with ⟨wth, hs, _, ho⟩ | ⟨_, j, jK, _, _, ho⟩ | ⟨_, _, _, ho⟩
    · simp [pinA] at boff
      exact ⟨by omega, hs⟩
    · simp [pinA] at boff; omega
    · simp [pinA] at boff; omega
  obtain ⟨wth, wst⟩ := wt
  have wl := hX.ix_lt w' wN
  rw [wth] at wl
  have wid : X.id t (X.ix w') = w' := by rw [← wth]; exact hX.id_th w' wN
  have stw : (∃ e, ctl X K val t (X.ix w') = .rP e) ∨ ctl X K val t (X.ix w') = .rC := by
    rw [← stAt_id hX ht wl, wid]; exact wst
  have neP : w' ≠ P := by
    intro h
    have : stAt X K val w' = .rP 0 := by rw [h]; simp only [P]; rw [stAt_id hX ht lP, cP]
    rw [this] at hv; exact cSv hv
  have ixP : X.ix P = kF - 1 := hX.ix_id _ _ ht lP
  have gt : kF - 1 < X.ix w' := by
    have := FenceLog.single_writer (X := X) G.mo_asym hs' hrf neP
      (fun h => G.mo_po w' P _ _ wN PN hb aP bw rfl ba rfl (by rw [bblk]; rfl) (by rw [boff]; simp [pinA])
        (by rw [← wid]; rw [ixP] at h; exact po_id hX ht wl lP h))
      (by intro h; rw [ixP] at h; exact neP (by rw [← wid, h]))
    rw [ixP] at this; exact this
  have ge : kF + 1 + 2 * K ≤ X.ix w' := by
    apply Classical.byContradiction; intro hlt
    have := sec_nostore hK cF (show kF ≤ X.ix w' by omega) (show X.ix w' ≤ kF + 2 * K by omega)
    rcases stw with ⟨e, h'⟩ | h'
    · exact this.1 e h'
    · exact this.2 h'
  refine ⟨by omega, ?_⟩
  apply FenceLog.cert_hb G.sw SN wN hrf
  rcases Nat.lt_or_eq_of_le ge with h | h
  · refine Or.inr ⟨hX.id_lt _ _ ht (by omega), ?_⟩
    rw [← wid]; exact po_id hX ht (by omega) wl h
  · exact Or.inl (by rw [h, wid])

/-- The fence argument: when the reclaimer is at the step before its first
    free, every validating load's unpin exists and happens before it. -/
theorem fence_lemma (G : HPGraph X K val rf mo sc) {r W : Nat} (hr : V X K val r) (hW : isW X K val W) :
    X.ix r + 2 * (K - nodeOf X K val r) < X.len (X.th r) ∧ Cof X K val r < X.N ∧
      isUnpin X K val (Cof X K val r) ∧ X.hb (Cof X K val r) W := by
  have hX := G.hX
  have hK := G.K_pos
  have hr0 := hr
  obtain ⟨rN, rth, ⟨i, rsi⟩, rv⟩ := hr
  have nd := nodeOf_eq rsi
  rw [nd]
  obtain ⟨_, iK, _, _, _⟩ := vsrc G hr0 rsi
  obtain ⟨WN, Wth, Wlen, Wst⟩ := hW
  have ht : X.th r < X.nt := hX.th_lt r rN
  have hk : X.ix r < X.len (X.th r) := hX.ix_lt r rN
  have rid : X.id (X.th r) (X.ix r) = r := hX.id_th r rN
  unfold Cof; rw [nd]
  generalize X.th r = t at ht hk rid rth ⊢
  generalize X.ix r = k at hk rid ⊢
  have rst' : ctl X K val t k = .rL i := by rw [← stAt_id hX ht hk, rid]; exact rsi
  obtain ⟨k3, cF, cP0, _⟩ := r_back_L rth i k rst'
  have cP : ctl X K val t (k - 2 - 2 * i) = .rP 0 := by
    rw [cP0, pin_epoch0 G ht rth hk rst' (by rw [rid]; exact rv)]
  have nt1 : 1 ≤ X.nt := by have := hX.th_lt W WN; omega
  have tnt : t < X.nt := ht
  obtain ⟨hnk, cB, cS⟩ := free_round hK nt1 Wst
  have kB : 3 * K + 1 ≤ X.ix W + 1 - X.nt := (ctl0_loop hK _).1 cB
  have z : 0 < X.nt := by omega
  have Wid : X.id 0 (X.ix W) = W := by rw [← Wth]; exact hX.id_th W WN
  let kF := k - 1 - 2 * i
  have lP : kF - 1 < X.len t := by omega
  have lF : kF < X.len t := by omega
  let P := X.id t (kF - 1)
  let Fr := X.id t kF
  have PN : P < X.N := hX.id_lt _ _ ht lP
  have FrN : Fr < X.N := hX.id_lt _ _ ht lF
  let kb := X.ix W + 1 - X.nt
  have lb : kb < X.len 0 := by omega
  have lS : kb + t < X.len 0 := by omega
  have l2 : 2 * K + i < X.len 0 := by omega
  let B2 := X.id 0 (2 * K + i)
  let Fb := X.id 0 kb
  let S := X.id 0 (kb + t)
  have B2N : B2 < X.N := hX.id_lt _ _ z l2
  have FbN : Fb < X.N := hX.id_lt _ _ z lb
  have SN : S < X.N := hX.id_lt _ _ z lS
  obtain ⟨cSt, cSv⟩ := cS t (by omega) tnt
  have cF' : ctl X K val t kF = .rF := cF
  have cP' : ctl X K val t (kF - 1) = .rP 0 := by
    rw [show kF - 1 = k - 2 - 2 * i by omega]; exact cP
  have fFr : isFence (stAt X K val Fr) = true := by
    show isFence (stAt X K val (X.id t kF)) = true
    rw [stAt_id hX ht lF, cF']; rfl
  have fFb : isFence (stAt X K val Fb) = true := by
    show isFence (stAt X K val (X.id 0 kb)) = true
    rw [stAt_id hX z lb, cB]; rfl
  have neF : Fr ≠ Fb := by
    intro h
    have := congrArg X.th h
    simp only [Fr, Fb] at this
    rw [hX.th_id _ _ ht lF, hX.th_id _ _ z lb] at this
    exact rth this
  have aP : X.acc P = some (pinA K t true) := by
    rw [G.acc P PN]; show accOf K (X.th P) (stAt X K val (X.id t (kF - 1))) = _
    rw [stAt_id hX ht lP, cP']; simp only [P]; rw [hX.th_id _ _ ht lP]; rfl
  have aS : X.acc S = some (pinA K t false) := by
    rw [G.acc S SN]; show accOf K (X.th S) (stAt X K val (X.id 0 (kb + t))) = _
    rw [stAt_id hX z lS, cSt]; rfl
  have aB2 : X.acc B2 = some (headA i true) := by
    rw [G.acc B2 B2N]; show accOf K (X.th B2) (stAt X K val (X.id 0 (2 * K + i))) = _
    rw [stAt_id hX z l2, ctl0_b2 hK i iK]; rfl
  have ar : X.acc r = some (headA i false) := by
    rw [G.acc r rN, ← rid]; show accOf K _ (stAt X K val (X.id t k)) = _
    rw [stAt_id hX ht hk, rst']; rfl
  have hpo : X.po Fr r := by rw [← rid]; exact po_id hX ht lF hk (by omega)
  rcases FenceLog.dekker G.scF PN FrN rN B2N FbN SN fFr fFb neF
      (po_id hX ht lP lF (by omega)) hpo (po_id hX z l2 lb (by omega)) (po_id hX z lb lS (by omega))
      ⟨_, _, aP, rfl, rfl, aS, rfl, rfl, rfl, rfl⟩ ⟨_, _, aB2, rfl, rfl, ar, rfl, rfl, rfl, rfl⟩ with h | h
  · obtain ⟨lC, hCS⟩ := hazard_cert G ht rth lF (by omega) cF' cP' SN aS cSv h
    have e1 : kF + 1 + 2 * K = k + 2 * (K - i) := by omega
    rw [e1] at lC hCS
    have CN : X.id t (k + 2 * (K - i)) < X.N := hX.id_lt _ _ ht lC
    refine ⟨lC, CN, ⟨CN, ?_, ?_⟩, ?_⟩
    · rw [hX.th_id _ _ ht lC]; exact rth
    · rw [stAt_id hX ht lC, ← e1]; exact r_fwd_C hK cF'
    · rw [← Wid]
      exact hb_po_le hX z (by omega) (show kb + t ≤ X.ix W by omega) hCS
  · exact absurd h (reader_side G (by rw [← rid] at hr0 ⊢; exact hr0) (by rw [← rid] at rsi ⊢; exact rsi) l2)

end Facts

/-! ### The flow is valid -/

section FlowProof
variable {X : Exec} {K : Nat} {val : Nat → Nat} {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop}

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

theorem stat_le (i : Nat) : stat X K val i ≤ 1 := by unfold stat; split <;> omega

theorem nodeOf_lt (G : HPGraph X K val rf mo sc) (r : Nat) : nodeOf X K val r < K := by
  unfold nodeOf
  have := stIdx G r
  split
  · rename_i i h; rw [h] at this; exact this
  · exact G.K_pos

/-- The same event, named by thread and index. -/
theorem eq_of_th_ix (hX : X.ok) {a b : Nat} (ha : a < X.N) (hb : b < X.N) (ht : X.th a = X.th b)
    (hi : X.ix a = X.ix b) : a = b := by
  rw [← hX.id_th a ha, ← hX.id_th b hb, ht, hi]

/-- Once the reclaimer is past its first fence, every node is published. -/
theorem late_hasB1 (G : HPGraph X K val rf mo sc) {e : Nat} (eN : e < X.N) (t0 : X.th e = 0)
    (hk : 3 * K + 1 ≤ X.ix e) (i : Nat) (iK : i < K) : hasB1 X K i := by
  have hX := G.hX
  have := hX.ix_lt e eN; rw [t0] at this
  exact ⟨by have := hX.th_lt e eN; omega, by omega⟩

theorem isW_late (G : HPGraph X K val rf mo sc) {e : Nat} (hw : isW X K val e) : 3 * K + 1 ≤ X.ix e := by
  have := (ctl0_loop (X := X) (val := val) G.K_pos _).2.2 hw.2.2.2; omega

theorem out_f (G : HPGraph X K val rf mo sc) (e key : Nat) : ((hpFlow X K val).out e).f key =
    (if e < X.N then (own X K val e).f key else 0) +
    (if isLoad X K val key ∧ hasB1 X K (nodeOf X K val key) ∧ e = X.id 0 (K + nodeOf X K val key)
      then 1 else 0) := by
  unfold Flow.out Flow.msgs
  rw [← big_filter, big_f]
  have key' : ∀ m ∈ List.range (hpFlow X K val).M,
      (if decide ((hpFlow X K val).msrc m = e) = true then (hpFlow X K val).dep m else empty).f key =
      (if m = e then (if e < X.N then (own X K val e).f key else 0) else 0) +
      (if m = X.N + key then (if isLoad X K val key ∧ hasB1 X K (nodeOf X K val key) ∧
        e = X.id 0 (K + nodeOf X K val key) then 1 else 0) else 0) := by
    intro m _
    dsimp only [hpFlow]
    by_cases hm : m < X.N
    · have h1 : ¬ m = X.N + key := by omega
      rw [if_neg h1, Nat.add_zero]
      by_cases hme : m = e
      · subst hme; simp [hm]
      · simp [hm, hme]
    · have h0 : (if m = e then (if e < X.N then (own X K val e).f key else 0) else 0) = 0 := by
        by_cases hme : m = e
        · subst hme; simp [hm]
        · simp [hme]
      rw [h0, Nat.zero_add]
      simp only [hm, if_false]
      by_cases hmi : m = X.N + key
      · subst hmi
        simp only [if_true, show X.N + key - X.N = key by omega]
        by_cases hB : X.id 0 (K + nodeOf X K val key) = e
        · by_cases hb : isLoad X K val key ∧ hasB1 X K (nodeOf X K val key)
          · simp [hB, hb]
          · simp only [hB, decide_true, if_true, hb, if_false, empty_f]
            rw [if_neg (fun h => hb ⟨h.1, h.2.1⟩)]
        · simp [hB, Ne.symm hB]
      · simp only [hmi, if_false]
        by_cases hB : X.id 0 (K + nodeOf X K val (m - X.N)) = e
        · by_cases hb : isLoad X K val (m - X.N) ∧ hasB1 X K (nodeOf X K val (m - X.N))
          · simp only [hB, decide_true, if_true]; rw [if_pos hb, piece_f, if_neg (by omega)]
          · simp only [hB, decide_true, if_true]; rw [if_neg hb]; rfl
        · simp [hB]
  rw [List.map_congr_left key', sum_map_add, sum_ite_single _ List.nodup_range,
    sum_ite_single _ List.nodup_range]
  congr 1
  · by_cases he : e < X.N
    · rw [if_pos (List.mem_range.mpr (show e < (hpFlow X K val).M from show e < X.N + X.N by omega))]
    · simp [he]
  · by_cases hi : key < X.N
    · rw [if_pos (List.mem_range.mpr (show X.N + key < (hpFlow X K val).M from
        show X.N + key < X.N + X.N by omega))]
    · have : ¬ isLoad X K val key := fun h => hi h.1
      simp [this]

/-- An unpin returns exactly the pieces of the validating loads whose unpin it is. -/
theorem own_iff (G : HPGraph X K val rf mo sc) {c key : Nat} (hc : isUnpin X K val c)
    (hk : V X K val key → X.ix key + 2 * (K - nodeOf X K val key) < X.len (X.th key)) :
    (own X K val c).f key = if V X K val key ∧ Cof X K val key = c then 1 else 0 := by
  have hX := G.hX
  have hK := G.K_pos
  show (if isUnpin X K val c ∧ V X K val key ∧ X.th key = X.th c ∧
    X.ix c - 2 * K ≤ X.ix key ∧ X.ix key < X.ix c then 1 else 0) = _
  have ⟨cN, cth, cst⟩ := hc
  obtain ⟨c1, cF⟩ := r_back_C hK cth cst
  by_cases hv : V X K val key
  · have ⟨kN, _, ⟨i, ki⟩, _⟩ := hv
    have nd := nodeOf_eq ki
    have iK := nodeOf_lt G key; rw [nd] at iK
    have lk := hk hv; rw [nd] at lk
    have kt := hX.th_lt key kN
    have cofth : X.th (Cof X K val key) = X.th key := by unfold Cof; rw [nd]; exact hX.th_id _ _ kt lk
    have cofix : X.ix (Cof X K val key) = X.ix key + 2 * (K - i) := by
      unfold Cof; rw [nd]; exact hX.ix_id _ _ kt lk
    have cofN : Cof X K val key < X.N := by unfold Cof; rw [nd]; exact hX.id_lt _ _ kt lk
    by_cases hcof : Cof X K val key = c
    · have hin : isUnpin X K val c ∧ V X K val key ∧ X.th key = X.th c ∧
          X.ix c - 2 * K ≤ X.ix key ∧ X.ix key < X.ix c := by
        refine ⟨hc, hv, by rw [← hcof, cofth], ?_, ?_⟩ <;> rw [← hcof, cofix] <;> omega
      rw [if_pos hin, if_pos (⟨hv, hcof⟩ : V X K val key ∧ Cof X K val key = c)]
    · have hout : ¬ (isUnpin X K val c ∧ V X K val key ∧ X.th key = X.th c ∧
          X.ix c - 2 * K ≤ X.ix key ∧ X.ix key < X.ix c) := by
        rintro ⟨_, _, sth, lo, hi⟩
        apply hcof
        have kst : ctl X K val (X.th c) (X.ix key) = .rL i := by unfold stAt at ki; rw [← sth]; exact ki
        obtain ⟨pp, _⟩ := sec_load cF (by omega) (by omega) kst
        apply eq_of_th_ix hX cofN cN (by rw [cofth]; exact sth)
        rw [cofix]; omega
      rw [if_neg hout, if_neg (fun h => hcof h.2 : ¬ (V X K val key ∧ Cof X K val key = c))]
  · rw [if_neg (fun h => hv h.2.1 : ¬ (isUnpin X K val c ∧ V X K val key ∧ X.th key = X.th c ∧
          X.ix c - 2 * K ≤ X.ix key ∧ X.ix key < X.ix c)),
      if_neg (fun h => hv h.1 : ¬ (V X K val key ∧ Cof X K val key = c))]

theorem wd_f (G : HPGraph X K val rf mo sc) (e key : Nat) :
    (big ((hpFlow X K val).wd e) (hpFlow X K val).dep).f key =
      if V X K val e then (if key = e then 1 else 0) else if isW X K val e then stat X K val key else 0 := by
  by_cases hv : V X K val e
  · have eN := hv.1
    have ⟨_, _, ⟨i, ei⟩, _⟩ := hv
    obtain ⟨_, _, z, l1, _⟩ := vsrc G hv ei
    have nd := nodeOf_eq ei
    dsimp only [hpFlow]
    rw [if_pos hv, if_pos hv, big_cons, big_nil, join_f, empty_f, Nat.add_zero,
      if_neg (by omega), show X.N + e - X.N = e by omega, nd,
      if_pos ⟨⟨eN, i, ei⟩, z, l1⟩, piece_f]
  · by_cases hw : isW X K val e
    · have late := isW_late G hw
      have hB : ∀ r, hasB1 X K (nodeOf X K val r) := fun r =>
        late_hasB1 G hw.1 hw.2.1 late _ (nodeOf_lt G r)
      dsimp only [hpFlow]
      rw [if_neg hv, if_neg hv, if_pos hw, if_pos hw, ← big_filter, big_f]
      have key' : ∀ m ∈ List.range (X.N + X.N),
          (if decide (wW X K val m) = true then
            (if m < X.N then own X K val m else
              if isLoad X K val (m - X.N) ∧ hasB1 X K (nodeOf X K val (m - X.N)) then piece (m - X.N)
              else empty)
            else empty).f key = if m = wTarget X K val key then stat X K val key else 0 := by
        intro m hm
        by_cases mN : m < X.N
        · have ww : wW X K val m ↔ Cret X K val m := by unfold wW; rw [if_pos mN]
          by_cases hC : Cret X K val m
          · simp only [ww.mpr hC, decide_true, if_true, mN]
            rw [own_iff G hC.1 (fun h => (fence_lemma G h hw).1)]
            by_cases hvk : V X K val key
            · have st1 : stat X K val key = 1 := by unfold stat; rw [if_pos ⟨hvk.1, hvk.2.2.1⟩]
              unfold wTarget; rw [if_pos hvk, st1]
              by_cases hc : Cof X K val key = m
              · rw [if_pos ⟨hvk, hc⟩, if_pos hc.symm]
              · rw [if_neg (fun h => hc h.2), if_neg (Ne.symm hc)]
            · rw [if_neg (fun h => hvk h.1)]
              unfold wTarget; rw [if_neg hvk, if_neg (by omega)]
          · have nw : ¬ wW X K val m := fun h => hC (ww.mp h)
            simp only [nw, decide_false, Bool.false_eq_true, if_false, empty_f]
            by_cases hvk : V X K val key
            · have : ¬ m = wTarget X K val key := by
                unfold wTarget; rw [if_pos hvk]; intro hm'
                have := (fence_lemma G hvk hw).2.2.1; rw [← hm'] at this
                exact hC ⟨this, key, hvk, hm'.symm⟩
              rw [if_neg this]
            · have : ¬ m = wTarget X K val key := by unfold wTarget; rw [if_neg hvk]; omega
              rw [if_neg this]
        · have ww : wW X K val m ↔ ¬ V X K val (m - X.N) := by unfold wW; rw [if_neg mN]
          simp only [mN, if_false]
          by_cases hmi : m = X.N + key
          · have mi : m - X.N = key := by omega
            rw [mi] at ww
            by_cases hvk : V X K val key
            · have nw : ¬ wW X K val m := fun h => ww.mp h hvk
              have : ¬ m = wTarget X K val key := by
                unfold wTarget; rw [if_pos hvk]; have := (fence_lemma G hvk hw).2.1; omega
              simp only [nw, decide_false, Bool.false_eq_true, if_false, empty_f]; rw [if_neg this]
            · have yw : wW X K val m := ww.mpr hvk
              have : m = wTarget X K val key := by unfold wTarget; rw [if_neg hvk]; exact hmi
              simp only [yw, decide_true, if_true, mi]; rw [if_pos this]
              unfold stat
              by_cases hl : isLoad X K val key
              · rw [if_pos ⟨hl, hB key⟩, if_pos hl, piece_f, if_pos rfl]
              · rw [if_neg (fun h => hl h.1), if_neg hl, empty_f]
          · have : ¬ m = wTarget X K val key := by
              unfold wTarget; split
              · rename_i hvk; have := (fence_lemma G hvk hw).2.1; omega
              · exact hmi
            rw [if_neg this]
            by_cases yw : wW X K val m
            · simp only [yw, decide_true, if_true]
              split
              · rw [piece_f, if_neg (by omega)]
              · rfl
            · simp only [yw, decide_false, Bool.false_eq_true, if_false, empty_f]
      rw [List.map_congr_left key', sum_ite_single _ List.nodup_range]
      by_cases hi : key < X.N
      · rw [if_pos (List.mem_range.mpr ?_)]
        unfold wTarget; split
        · rename_i hvk; have := (fence_lemma G hvk hw).2.1; omega
        · omega
      · have nl : ¬ isLoad X K val key := fun h => hi h.1
        unfold stat; rw [if_neg nl]; split <;> rfl
    · dsimp only [hpFlow]; rw [if_neg hv, if_neg hv, if_neg hw, if_neg hw]; rfl

theorem pre_eq (e : Nat) :
    Flow.pre X (hpFlow X K val) e = if X.ix e = 0 then (if X.th e = 0 then full else empty)
      else (hpFlow X K val).post (X.id (X.th e) (X.ix e - 1)) := rfl

theorem post_B_f {e : Nat} (h : X.th e = 0) (key : Nat) :
    ((hpFlow X K val).post e).f key =
      if done X K val e then 1 else if pubd X K val e key then 0 else 1 := by
  show (if X.th e = 0 then _ else _ : Pc).f key = _; rw [if_pos h]
  by_cases d : done X K val e
  · rw [if_pos d, if_pos d]; rfl
  · rw [if_neg d, if_neg d]; rfl

theorem post_R {e : Nat} (h : X.th e ≠ 0) : (hpFlow X K val).post e = held X K val e := by
  show (if X.th e = 0 then _ else _) = _; rw [if_neg h]

theorem prev_st (hX : X.ok) {e : Nat} (he : e < X.N) (h0 : X.ix e ≠ 0) :
    X.id (X.th e) (X.ix e - 1) < X.N ∧ X.th (X.id (X.th e) (X.ix e - 1)) = X.th e ∧
      X.ix (X.id (X.th e) (X.ix e - 1)) = X.ix e - 1 ∧
      stAt X K val e = next K X.nt (stAt X K val (X.id (X.th e) (X.ix e - 1)))
        (val (X.id (X.th e) (X.ix e - 1))) := by
  have ht := hX.th_lt e he
  have hl := hX.ix_lt e he
  refine ⟨hX.id_lt _ _ ht (by omega), hX.th_id _ _ ht (by omega), hX.ix_id _ _ ht (by omega), ?_⟩
  rw [stAt_id hX ht (by omega)]
  unfold stAt
  rw [show X.ix e = (X.ix e - 1) + 1 by omega, ctl_succ, show X.ix e - 1 + 1 - 1 = X.ix e - 1 by omega]

theorem pubd_iff (e key : Nat) :
    pubd X K val e key ↔ isLoad X K val key ∧ K + nodeOf X K val key ≤ X.ix e := by
  constructor
  · rintro ⟨kN, i, h, le⟩; exact ⟨⟨kN, i, h⟩, by rw [nodeOf_eq h]; exact le⟩
  · rintro ⟨⟨kN, i, h⟩, le⟩; exact ⟨kN, i, h, by rw [nodeOf_eq h] at le; exact le⟩

theorem b50_pos (G : HPGraph X K val rf mo sc) {k : Nat} (h : ctl X K val 0 k = .b5 0) : 3 * K + 2 ≤ k :=
  (ctl0_loop (X := X) (val := val) G.K_pos k).2.2 h

theorem secStart_L {e i : Nat} (h : stAt X K val e = .rL i) : secStart X K val e = X.ix e - 2 * i := by
  unfold secStart; rw [h]
theorem secStart_R {e i : Nat} (h : stAt X K val e = .rR i) : secStart X K val e = X.ix e - 1 - 2 * i := by
  unfold secStart; rw [h]
theorem secStart_S {e i : Nat} (h : stAt X K val e = .rS i) : secStart X K val e = X.ix e - 1 - 2 * i := by
  unfold secStart; rw [h]

/-- A section event's holdings: those of the loads before it, plus its own piece if it validates. -/
theorem held_split (hX : X.ok) {e : Nat} (he : e < X.N) (hs : inSec X K val e)
    (hle : secStart X K val e ≤ X.ix e) (key : Nat) :
    (held X K val e).f key =
      (if V X K val key ∧ X.th key = X.th e ∧ secStart X K val e ≤ X.ix key ∧ X.ix key + 1 ≤ X.ix e
        then 1 else 0) + (if V X K val e ∧ key = e then 1 else 0) := by
  show (if inSec X K val e ∧ V X K val key ∧ X.th key = X.th e ∧ secStart X K val e ≤ X.ix key ∧
    X.ix key ≤ X.ix e then 1 else 0) = _
  by_cases ke : key = e
  · subst ke
    by_cases hv : V X K val key
    · rw [if_pos (show inSec X K val key ∧ V X K val key ∧ X.th key = X.th key ∧
          secStart X K val key ≤ X.ix key ∧ X.ix key ≤ X.ix key from ⟨hs, hv, rfl, hle, Nat.le_refl _⟩),
        if_neg (show ¬ (V X K val key ∧ X.th key = X.th key ∧ secStart X K val key ≤ X.ix key ∧
          X.ix key + 1 ≤ X.ix key) from fun h => by omega),
        if_pos (show V X K val key ∧ key = key from ⟨hv, rfl⟩)]
    · rw [if_neg (show ¬ (inSec X K val key ∧ V X K val key ∧ X.th key = X.th key ∧
          secStart X K val key ≤ X.ix key ∧ X.ix key ≤ X.ix key) from fun h => hv h.2.1),
        if_neg (show ¬ (V X K val key ∧ X.th key = X.th key ∧ secStart X K val key ≤ X.ix key ∧
          X.ix key + 1 ≤ X.ix key) from fun h => hv h.1),
        if_neg (show ¬ (V X K val key ∧ key = key) from fun h => hv h.1)]
  · rw [if_neg (show ¬ (V X K val e ∧ key = e) from fun h => ke h.2), Nat.add_zero]
    by_cases c : V X K val key ∧ X.th key = X.th e ∧ secStart X K val e ≤ X.ix key ∧ X.ix key + 1 ≤ X.ix e
    · rw [if_pos (show inSec X K val e ∧ V X K val key ∧ X.th key = X.th e ∧ secStart X K val e ≤ X.ix key ∧
        X.ix key ≤ X.ix e from ⟨hs, c.1, c.2.1, c.2.2.1, by omega⟩), if_pos c]
    · rw [if_neg c, if_neg]
      rintro ⟨_, hv, ht, h1, h2⟩
      apply c
      refine ⟨hv, ht, h1, ?_⟩
      have : X.ix key ≠ X.ix e := fun hi => ke (eq_of_th_ix hX hv.1 he ht hi)
      omega

theorem held_prev {p e : Nat} (hs : inSec X K val p) (ht : X.th p = X.th e) (hi : X.ix p + 1 = X.ix e)
    (hss : secStart X K val p = secStart X K val e) (key : Nat) :
    (held X K val p).f key =
      if V X K val key ∧ X.th key = X.th e ∧ secStart X K val e ≤ X.ix key ∧ X.ix key + 1 ≤ X.ix e
        then 1 else 0 := by
  show (if _ then 1 else 0) = _
  rw [ht, hss]
  by_cases c : V X K val key ∧ X.th key = X.th e ∧ secStart X K val e ≤ X.ix key ∧ X.ix key + 1 ≤ X.ix e
  · rw [if_pos ⟨hs, c.1, c.2.1, c.2.2.1, by omega⟩, if_pos c]
  · rw [if_neg c, if_neg]
    rintro ⟨_, hv, ht', h1, h2⟩
    exact c ⟨hv, ht', h1, by omega⟩

theorem held_out {e : Nat} (hs : ¬ inSec X K val e) : held X K val e = empty := by
  ext key; show (if _ then 1 else 0) = 0; rw [if_neg (fun h => hs h.1)]

theorem own_out {c : Nat} (hc : ¬ isUnpin X K val c) (key : Nat) : (own X K val c).f key = 0 := by
  show (if _ then 1 else 0) = 0; rw [if_neg (fun h => hc h.1)]

theorem exch_eq (G : HPGraph X K val rf mo sc) {e : Nat} (he : e < X.N) (key : Nat) :
    ((hpFlow X K val).post e).f key + ((hpFlow X K val).out e).f key =
      (Flow.pre X (hpFlow X K val) e).f key + (big ((hpFlow X K val).wd e) (hpFlow X K val).dep).f key := by
  have hX := G.hX
  have hK := G.K_pos
  rw [out_f G, wd_f G, pre_eq, if_pos he]
  have ht := hX.th_lt e he
  have hl := hX.ix_lt e he
  by_cases t0 : X.th e = 0
  · have nV : ¬ V X K val e := fun h => h.2.1 t0
    have nU : ¬ isUnpin X K val e := fun h => h.2.1 t0
    rw [if_neg nV, own_out nU, Nat.zero_add, post_B_f t0]
    have eid : X.id 0 (X.ix e) = e := by rw [← t0]; exact hX.id_th e he
    have z : 0 < X.nt := by omega
    rw [t0] at hl
    -- the publish term: node `nodeOf key`'s publish is this event
    have pubE : (isLoad X K val key ∧ hasB1 X K (nodeOf X K val key) ∧ e = X.id 0 (K + nodeOf X K val key)) ↔
        (isLoad X K val key ∧ K + nodeOf X K val key = X.ix e) := by
      constructor
      · rintro ⟨hl', hb, h⟩
        refine ⟨hl', ?_⟩
        have := hX.ix_id 0 _ hb.1 hb.2; rw [← h] at this; exact this.symm
      · rintro ⟨hl', h⟩
        exact ⟨hl', ⟨z, by omega⟩, by rw [h, eid]⟩
    simp only [pubE]
    have nlt := nodeOf_lt G key
    by_cases k0 : X.ix e = 0
    · have nd : ¬ done X K val e := fun ⟨k, hk, _, h⟩ => by have := b50_pos G h; omega
      have np : ¬ pubd X K val e key := fun h => by have := ((pubd_iff e key).mp h).2; omega
      have nW : ¬ isW X K val e := fun h => by have := isW_late G h; omega
      rw [if_neg nd, if_neg np, if_neg nW, if_pos k0, if_pos t0, if_neg (by omega)]; rfl
    · rw [if_neg k0]
      obtain ⟨pN, pth, pix, _⟩ := prev_st (K := K) (val := val) hX he k0
      rw [post_B_f (by rw [pth]; exact t0)]
      have dp : done X K val e ↔ (done X K val (X.id (X.th e) (X.ix e - 1)) ∨ isW X K val e) := by
        unfold done; rw [pix]
        constructor
        · rintro ⟨k, hk, hkl, hb⟩
          by_cases kk : k = X.ix e + 1
          · subst kk; exact Or.inr ⟨he, t0, hkl, hb⟩
          · exact Or.inl ⟨k, by omega, hkl, hb⟩
        · rintro (⟨k, hk, hkl, hb⟩ | ⟨_, _, hkl, hb⟩)
          · exact ⟨k, by omega, hkl, hb⟩
          · exact ⟨_, Nat.le_refl _, hkl, hb⟩
      rw [pubd_iff, pubd_iff, pix]
      by_cases hw : isW X K val e
      · have late := isW_late G hw
        have nd : ¬ done X K val (X.id (X.th e) (X.ix e - 1)) := by
          rintro ⟨k, hk, _, hb⟩
          have := b50_unique hK hb hw.2.2.2; rw [pix] at hk; omega
        rw [if_pos (dp.mpr (Or.inr hw)), if_pos hw, if_neg nd]
        unfold stat
        by_cases hl' : isLoad X K val key
        · simp only [hl', true_and, if_true, ite_true]
          (repeat' split) <;> omega
        · simp only [hl', false_and, if_false]
      · rw [if_neg hw, Nat.add_zero]
        by_cases d : done X K val (X.id (X.th e) (X.ix e - 1))
        · have late : 3 * K + 2 ≤ X.ix e := by
            obtain ⟨k, hk, _, hb⟩ := d; have := b50_pos G hb; rw [pix] at hk; omega
          rw [if_pos (dp.mpr (Or.inl d)), if_pos d]
          split
          · rename_i h; have := h.2; omega
          · rfl
        · have nd : ¬ done X K val e := fun h => (dp.mp h).elim d hw
          rw [if_neg nd, if_neg d]
          by_cases hl' : isLoad X K val key
          · simp only [hl', true_and]
            (repeat' split) <;> omega
          · simp only [hl', false_and, if_false]
  · -- a reader
    have nB : ¬ (isLoad X K val key ∧ hasB1 X K (nodeOf X K val key) ∧ e = X.id 0 (K + nodeOf X K val key)) :=
      fun ⟨_, hb, h⟩ => t0 (by rw [h]; exact hX.th_id 0 _ hb.1 hb.2)
    have nW : ¬ isW X K val e := fun h => t0 h.2.1
    have vk : (if V X K val e then (if key = e then 1 else 0) else 0) =
        (if V X K val e ∧ key = e then 1 else 0) := by
      by_cases h : V X K val e
      · by_cases h' : key = e
        · rw [if_pos h, if_pos h', if_pos (⟨h, h'⟩ : V X K val e ∧ key = e)]
        · rw [if_pos h, if_neg h', if_neg (fun h2 => h' h2.2 : ¬ (V X K val e ∧ key = e))]
      · rw [if_neg h, if_neg (fun h2 => h h2.1 : ¬ (V X K val e ∧ key = e))]
    rw [if_neg nB, Nat.add_zero, if_neg nW, vk, post_R t0, if_neg t0]
    have hR : isR (stAt X K val e) = true := ctl_R t0 _
    -- facts about `e`'s state
    have nVs : (∀ i, stAt X K val e ≠ .rL i) → (if V X K val e ∧ key = e then 1 else 0) = 0 := fun hall => by
      rw [if_neg (fun h => by obtain ⟨j, h3⟩ := h.1.2.2.1; exact hall j h3 : ¬ (V X K val e ∧ key = e))]
    have nUs : stAt X K val e ≠ .rC → (own X K val e).f key = 0 := fun hne =>
      own_out (fun h => hne h.2.2) key
    have nSs : (∀ i, stAt X K val e ≠ .rL i ∧ stAt X K val e ≠ .rR i ∧ stAt X K val e ≠ .rS i) →
        held X K val e = empty := fun hall => held_out (fun ⟨i, h⟩ => by
          rcases h with h | h | h
          · exact (hall i).1 h
          · exact (hall i).2.1 h
          · exact (hall i).2.2 h)
    by_cases k0 : X.ix e = 0
    · have s0 : stAt X K val e = .rE := by unfold stAt; rw [k0]; simp [ctl, start, t0]
      rw [if_pos k0, nVs (fun i => by rw [s0]; intro h; cases h), nUs (by rw [s0]; intro h; cases h),
        nSs (fun i => by rw [s0]; exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)]
    · rw [if_neg k0]
      obtain ⟨pN, pth, pix, pst⟩ := prev_st (K := K) (val := val) hX he k0
      rw [post_R (by rw [pth]; exact t0)]
      generalize hp : X.id (X.th e) (X.ix e - 1) = p at pN pth pix pst ⊢
      have pI := stIdx G p
      have pNS : (∀ i, stAt X K val p ≠ .rL i ∧ stAt X K val p ≠ .rR i ∧ stAt X K val p ≠ .rS i) →
          held X K val p = empty := fun hall => held_out (fun ⟨i, h⟩ => by
            rcases h with h | h | h
            · exact (hall i).1 h
            · exact (hall i).2.1 h
            · exact (hall i).2.2 h)
      generalize hs : stAt X K val e = s at hR pst nVs nUs nSs
      cases s with
      | rE =>
        have hpC := inv_rE pst.symm
        rw [nVs (fun _ h => by cases h), nUs (fun h => by cases h),
          nSs (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩),
          pNS (fun _ => by rw [hpC]; exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)]
      | rP ep =>
        have hpC := (inv_rP pst.symm).1
        rw [nVs (fun _ h => by cases h), nUs (fun h => by cases h),
          nSs (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩),
          pNS (fun _ => by rw [hpC]; exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)]
      | rF =>
        obtain ⟨_, hpC⟩ := inv_rF pst.symm
        rw [nVs (fun _ h => by cases h), nUs (fun h => by cases h),
          nSs (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩),
          pNS (fun _ => by rw [hpC]; exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩)]
      | rL i =>
        have eS : inSec X K val e := ⟨i, Or.inl hs⟩
        obtain ⟨b3, _, _, _⟩ := r_back_L t0 i _ (show ctl X K val (X.th e) (X.ix e) = .rL i from hs)
        have ss := secStart_L hs
        rw [nUs (fun h => by cases h), Nat.add_zero, held_split hX he eS (by omega)]
        rcases inv_rL pst.symm with ⟨i0, hpF⟩ | ⟨i1, _, hpRS⟩
        · rw [pNS (fun _ => by rw [hpF]; exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩),
            empty_f, Nat.zero_add]
          rw [if_neg (fun h => by have := h.2.2.1; have := h.2.2.2; rw [ss, i0] at *; omega :
            ¬ (V X K val key ∧ X.th key = X.th e ∧ secStart X K val e ≤ X.ix key ∧ X.ix key + 1 ≤ X.ix e)),
            Nat.zero_add]
        · have pS : inSec X K val p := ⟨i - 1, by rcases hpRS with h | h <;> simp [h]⟩
          have pss : secStart X K val p = secStart X K val e := by
            rcases hpRS with h | h
            · rw [secStart_R h, ss, pix]; omega
            · rw [secStart_S h, ss, pix]; omega
          rw [held_prev pS pth (by omega) pss]
      | rR i =>
        have eS : inSec X K val e := ⟨i, Or.inr (Or.inl hs)⟩
        obtain ⟨hpL, _⟩ := inv_rR pst.symm
        have ss := secStart_R hs
        have pS : inSec X K val p := ⟨i, Or.inl hpL⟩
        have pss : secStart X K val p = secStart X K val e := by
          rw [secStart_L hpL, ss, pix]; try omega
        rw [nUs (fun h => by cases h), Nat.add_zero, held_split hX he eS (by omega),
          held_prev pS pth (by omega) pss, nVs (fun _ h => by cases h)]
      | rS i =>
        have eS : inSec X K val e := ⟨i, Or.inr (Or.inr hs)⟩
        obtain ⟨hpL, _⟩ := inv_rS pst.symm
        have ss := secStart_S hs
        have pS : inSec X K val p := ⟨i, Or.inl hpL⟩
        have pss : secStart X K val p = secStart X K val e := by
          rw [secStart_L hpL, ss, pix]; try omega
        rw [nUs (fun h => by cases h), Nat.add_zero, held_split hX he eS (by omega),
          held_prev pS pth (by omega) pss, nVs (fun _ h => by cases h)]
      | rC =>
        obtain ⟨c1, _⟩ := r_back_C hK t0 (show ctl X K val (X.th e) (X.ix e) = .rC from hs)
        obtain ⟨j, jK, hpRS⟩ := inv_rC pst.symm
        have hU : isUnpin X K val e := ⟨he, t0, hs⟩
        have pS : inSec X K val p := ⟨j, by rcases hpRS with h | h <;> simp [h]⟩
        have jlt : j < K := by rcases hpRS with h | h <;> rw [h] at pI <;> exact pI
        have pss : secStart X K val p = X.ix e - 2 * K := by
          rcases hpRS with h | h
          · rw [secStart_R h, pix]; omega
          · rw [secStart_S h, pix]; omega
        rw [nSs (fun _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩), empty_f,
          Nat.zero_add, nVs (fun _ h => by cases h), Nat.add_zero]
        show (if isUnpin X K val e ∧ V X K val key ∧ X.th key = X.th e ∧
            X.ix e - 2 * K ≤ X.ix key ∧ X.ix key < X.ix e then 1 else 0) =
          (if inSec X K val p ∧ V X K val key ∧ X.th key = X.th p ∧
            secStart X K val p ≤ X.ix key ∧ X.ix key ≤ X.ix p then 1 else 0)
        rw [pth, pss, pix]
        by_cases c : V X K val key ∧ X.th key = X.th e ∧ X.ix e - 2 * K ≤ X.ix key ∧ X.ix key < X.ix e
        · rw [if_pos (⟨hU, c⟩ : isUnpin X K val e ∧ _), if_pos (⟨pS, c.1, c.2.1, c.2.2.1, by omega⟩ :
            inSec X K val p ∧ V X K val key ∧ X.th key = X.th e ∧ X.ix e - 2 * K ≤ X.ix key ∧
              X.ix key ≤ X.ix e - 1)]
        · rw [if_neg (fun h => c h.2 : ¬ (isUnpin X K val e ∧ V X K val key ∧ X.th key = X.th e ∧
            X.ix e - 2 * K ≤ X.ix key ∧ X.ix key < X.ix e)), if_neg]
          rintro ⟨_, hv, ht', h1, h2⟩; exact c ⟨hv, ht', h1, by omega⟩
      | _ => simp [isR] at hR

theorem hp_wf (G : HPGraph X K val rf mo sc) : (hpFlow X K val).wf X where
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
      rw [if_neg (by omega), show X.N + e - X.N = e by omega]
      have ⟨_, _, ⟨i, ei⟩, _⟩ := hv
      obtain ⟨hrf, _, _, _, B1N⟩ := vsrc G hv ei
      rw [nodeOf_eq ei]
      exact Relation.TransGen.single ⟨B1N, he, Or.inr (G.sw e _ he hrf)⟩
    · split at hw
      · rename_i _ hW
        obtain ⟨_, hc⟩ := List.mem_filter.mp hw
        have hc' : wW X K val w := by simpa using hc
        by_cases wN : w < X.N
        · have hC : Cret X K val w := by unfold wW at hc'; rwa [if_pos wN] at hc'
          rw [if_pos wN]
          obtain ⟨_, r, hvr, hCr⟩ := hC
          have := (fence_lemma G hvr hW).2.2.2
          rw [hCr] at this; exact this
        · -- the publishing store precedes the reclaimer's step in program order
          rw [if_neg wN]
          have late := isW_late G hW
          obtain ⟨WN, Wth, Wlen, _⟩ := hW
          have hX := G.hX
          have nl := nodeOf_lt G (w - X.N)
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
        have hc' : wW X K val (X.N + e) := by simpa using (List.mem_filter.mp hw').2
        unfold wW at hc'; rw [if_neg (by omega), show X.N + e - X.N = e by omega] at hc'
        exact absurd hv hc'
      · simp at hw'
    · rename_i _ hv'
      split at hw
      · simp at hw'; subst hw'
        have hc' : wW X K val (X.N + e') := by simpa using (List.mem_filter.mp hw).2
        unfold wW at hc'; rw [if_neg (by omega), show X.N + e' - X.N = e' by omega] at hc'
        exact absurd hv' hc'
      · simp at hw
    · split at hw <;> split at hw' <;> try simp at hw hw'
      rename_i hW hW'
      obtain ⟨_, t1, _, b1⟩ := hW
      obtain ⟨_, t2, _, b2⟩ := hW'
      have k := b50_unique G.K_pos b1 b2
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

theorem hp_permits (G : HPGraph X K val rf mo sc) {e : Nat} {a : Access} (he : e < X.N)
    (ha : X.acc e = some a) : hpPerm.perm (Flow.pre X (hpFlow X K val) e) a := by
  have hX := G.hX
  have hK := G.K_pos
  rw [G.acc e he] at ha
  rw [pre_eq]
  by_cases t0 : X.th e = 0
  · have hB : isR (stAt X K val e) = false := by unfold stAt; rw [t0]; exact ctl_B _
    have st0 : ctl X K val 0 (X.ix e) = stAt X K val e := by unfold stAt; rw [t0]
    generalize hs : stAt X K val e = s at hB ha st0
    cases s with
    | b0 i =>
      obtain ⟨k0, iK⟩ := pos_b0 hK st0
      simp [accOf, dataA] at ha; subst ha
      simp only [hpPerm, dataA, Bool.false_eq_true, if_false, if_true, true_and]
      intro key
      by_cases z : X.ix e = 0
      · rw [if_pos z, if_pos t0]; exact Nat.le_refl _
      · rw [if_neg z]
        obtain ⟨pN, pth, pix, _⟩ := prev_st (K := K) (val := val) hX he z
        rw [post_B_f (by rw [pth]; exact t0), pubd_iff, pix]
        split
        · exact Nat.le_refl _
        · rw [if_neg (fun h => by have := h.2; omega)]; exact Nat.le_refl _
    | b5 i =>
      obtain ⟨ki, s0⟩ := free_back hK i _ st0
      have k4 := b50_pos G s0
      obtain ⟨pN, pth, pix, _⟩ := prev_st (K := K) (val := val) hX he (by omega)
      have hl := hX.ix_lt e he
      rw [t0] at hl
      have dn : done X K val (X.id (X.th e) (X.ix e - 1)) := ⟨X.ix e - i, by rw [pix]; omega, by omega, s0⟩
      simp [accOf, dataA] at ha; subst ha
      rw [if_neg (by omega)]
      simp only [hpPerm, dataA, Bool.false_eq_true, if_false, if_true, true_and]
      intro key
      rw [post_B_f (by rw [pth]; exact t0), if_pos dn]; exact Nat.le_refl _
    | b1 i => simp [accOf, headA] at ha; subst ha; simp [hpPerm, headA]
    | b2 i => simp [accOf, headA] at ha; subst ha; simp [hpPerm, headA]
    | bE => simp [accOf, epA] at ha; subst ha; simp [hpPerm, epA]
    | b4 j sn => simp [accOf, pinA] at ha; subst ha; simp [hpPerm, pinA]
    | b3 => simp [accOf] at ha
    | b6 => simp [accOf] at ha
    | _ => simp [isR] at hB
  · have hR : isR (stAt X K val e) = true := ctl_R t0 _
    have hs0 := (rfl : stAt X K val e = stAt X K val e)
    generalize hs : stAt X K val e = s at hR ha hs0
    cases s with
    | rR i =>
      have k0 : X.ix e ≠ 0 := by
        intro k0; unfold stAt at hs; rw [k0] at hs; simp [ctl, start, t0] at hs
      obtain ⟨pN, pth, pix, pst⟩ := prev_st (K := K) (val := val) hX he k0
      rw [hs] at pst
      obtain ⟨hpL, hpv⟩ := inv_rR pst.symm
      simp [accOf, dataA] at ha; subst ha
      rw [if_neg k0, post_R (by rw [pth]; exact t0)]
      simp only [hpPerm, dataA, Bool.false_eq_true, if_false, if_true, true_and]
      refine ⟨X.id (X.th e) (X.ix e - 1), ?_⟩
      generalize X.id (X.th e) (X.ix e - 1) = p at pN pth pix hpL hpv ⊢
      have hv : V X K val p := ⟨pN, by rw [pth]; exact t0, ⟨i, hpL⟩, hpv⟩
      show 1 ≤ (if _ then 1 else 0)
      rw [if_pos ⟨⟨i, Or.inl hpL⟩, hv, rfl, by rw [secStart_L hpL]; omega, Nat.le_refl _⟩]
      exact Nat.le_refl _
    | rE => simp [accOf, epA] at ha; subst ha; simp [hpPerm, epA]
    | rP _ => simp [accOf, pinA] at ha; subst ha; simp [hpPerm, pinA]
    | rL i => simp [accOf, headA] at ha; subst ha; simp [hpPerm, headA]
    | rC => simp [accOf, pinA] at ha; subst ha; simp [hpPerm, pinA]
    | rF => simp [accOf] at ha
    | rS _ => simp [accOf] at ha
    | _ => simp [isR] at hR

theorem hp_ok (G : HPGraph X K val rf mo sc) : (hpFlow X K val).ok X hpPerm where
  towf := hp_wf G
  exch e he f hv := by
    intro i
    have h1 := hv i
    rw [show (hpFlow X K val).cp e = [] from rfl, big_nil] at h1
    simp only [join_f, empty_f] at h1 ⊢
    have := exch_eq G he i
    omega
  permits e a he ha := hp_permits G he ha

end FlowProof

/-! ### Results -/

/-- No data race in any execution: no read of any node races with its
    initialization or its free. -/
theorem hp_drf {X : Exec} {K : Nat} {val : Nat → Nat} {rf : Nat → Option Nat} {mo sc : Nat → Nat → Prop}
    (G : HPGraph X K val rf mo sc) (e1 e2 : Nat) (h1 : e1 < X.N) (h2 : e2 < X.N) (hth : X.th e1 ≠ X.th e2)
    (a1 a2 : Access) (ha1 : X.acc e1 = some a1) (ha2 : X.acc e2 = some a2)
    (n12 : ¬ X.hb e1 e2) (n21 : ¬ X.hb e2 e1) : ¬ conflict a1 a2 :=
  drf X G.hX hpPerm (hpFlow X K val) (hp_ok G) e1 e2 h1 h2 hth a1 a2 ha1 ha2 n12 n21

/-- No use after free: every read of every node happens before every free. -/
theorem hp_read_before_free {X : Exec} {K : Nat} {val : Nat → Nat} {rf : Nat → Option Nat}
    {mo sc : Nat → Nat → Prop} (G : HPGraph X K val rf mo sc) {e f i j : Nat} (he : e < X.N) (hf : f < X.N)
    (hre : X.th e ≠ 0) (hse : stAt X K val e = .rR i) (hsf : stAt X K val f = .b5 j) : X.hb e f := by
  have hX := G.hX
  have hK := G.K_pos
  have tf : X.th f = 0 := by
    apply Classical.byContradiction; intro h
    have := ctl_R (X := X) (K := K) (val := val) h (X.ix f); unfold stAt at hsf; rw [hsf] at this
    cases this
  have stf : ctl X K val 0 (X.ix f) = .b5 j := by unfold stAt at hsf; rw [tf] at hsf; exact hsf
  obtain ⟨jk, s0⟩ := free_back hK j _ stf
  have k4 := b50_pos G s0
  have hlf := hX.ix_lt f hf
  rw [tf] at hlf
  have z : 0 < X.nt := by have := hX.th_lt f hf; omega
  let W := X.id 0 (X.ix f - j - 1)
  have WN : W < X.N := hX.id_lt _ _ z (by omega)
  have hW : isW X K val W := ⟨WN, hX.th_id _ _ z (by omega), by rw [hX.ix_id _ _ z (by omega)]; omega,
    by rw [hX.ix_id _ _ z (by omega), show X.ix f - j - 1 + 1 = X.ix f - j by omega]; exact s0⟩
  have ht := hX.th_lt e he
  have hl := hX.ix_lt e he
  have se : ctl X K val (X.th e) (X.ix e) = .rR i := hse
  obtain ⟨k1, cL, cv⟩ := r_back_R se hre
  let r := X.id (X.th e) (X.ix e - 1)
  have rst : stAt X K val r = .rL i := by rw [stAt_id hX ht (by omega)]; exact cL
  have hr : V X K val r := ⟨hX.id_lt _ _ ht (by omega), by rw [hX.th_id _ _ ht (by omega)]; exact hre,
    ⟨i, rst⟩, cv⟩
  have iK : i < K := by have := stIdx G r; rw [rst] at this; exact this
  obtain ⟨lC, _, _, hCW⟩ := fence_lemma G hr hW
  have rth : X.th r = X.th e := hX.th_id _ _ ht (by omega)
  have rix : X.ix r = X.ix e - 1 := hX.ix_id _ _ ht (by omega)
  have hC : Cof X K val r = X.id (X.th e) (X.ix e - 1 + 2 * (K - i)) := by
    unfold Cof; rw [rth, rix, nodeOf_eq rst]
  rw [hC] at hCW
  rw [rth, rix, nodeOf_eq rst] at lC
  have h1 : X.hb e (X.id (X.th e) (X.ix e - 1 + 2 * (K - i))) := by
    have := hb_po hX ht lC (show X.ix e < X.ix e - 1 + 2 * (K - i) by omega)
    rw [hX.id_th e he] at this; exact this
  have h2 : X.hb W f := by
    have := hb_po hX z hlf (show X.ix f - j - 1 < X.ix f by omega)
    have fid : X.id 0 (X.ix f) = f := by rw [← tf]; exact hX.id_th f hf
    rw [fid] at this; exact this
  exact h1.trans (hCW.trans h2)

/-! ### A concrete execution: one pin protects two nodes

Two nodes (`K = 2`). Thread 0 is the reclaimer (events 0..10): it
initializes both nodes' data, publishes both, unlinks both, advances the
epoch, fences, scans the reader's pin and frees both. Thread 1 is a reader
(events 11..18): one pin in epoch 0, a fence, then it validates and reads
node 0 and node 1, and one unpin. The scan reads that unpin, so the frees
go ahead. Fence order: the reader's fence, then the reclaimer's. The one
unpin (event 18) returns the pieces of both loads (events 14 and 16). -/

def mSt (e : Nat) : St :=
  [.b0 0, .b0 1, .b1 0, .b1 1, .b2 0, .b2 1, .bE, .b3, .b4 1 false, .b5 0, .b5 1,
   .rE, .rP 0, .rF, .rL 0, .rR 0, .rL 1, .rR 1, .rC].getD e .b6

def mTh (e : Nat) : Nat := if e < 11 then 0 else 1

def mX : Exec where
  nt := 2
  len t := if t = 0 then 11 else 8
  N := 19
  th := mTh
  ix e := if e < 11 then e else e - 11
  id t j := if t = 0 then j else j + 11
  acc e := accOf 2 (mTh e) (mSt e)
  sw a b := (a = 2 ∧ b = 14) ∨ (a = 3 ∧ b = 16) ∨ (a = 18 ∧ b = 8)
  rank e := if e < 4 then e else if e < 11 then e + 8 else e - 7

def mVal (e : Nat) : Nat := if e = 14 ∨ e = 16 then 1 else 0
def mRf (e : Nat) : Option Nat :=
  if e = 14 then some 2 else if e = 16 then some 3 else if e = 8 then some 18 else none
def mMo (a b : Nat) : Prop := (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 5) ∨ (a = 12 ∧ b = 18)
def mSc (a b : Nat) : Prop := a = 13 ∧ b = 7

theorem nineteen {e : Nat} (h : e < 19) :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9 ∨ e = 10 ∨
    e = 11 ∨ e = 12 ∨ e = 13 ∨ e = 14 ∨ e = 15 ∨ e = 16 ∨ e = 17 ∨ e = 18 := by
  omega

theorem mX_ok : mX.ok where
  th_lt e h := by simp only [mX, mTh] at *; split <;> omega
  ix_lt e h := by simp only [mX, mTh] at *; by_cases h0 : e < 11 <;> simp [h0] <;> omega
  id_lt t j ht hj := by simp only [mX] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> omega
  th_id t j ht hj := by
    simp only [mX, mTh] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> (try split) <;> omega
  ix_id t j ht hj := by
    simp only [mX] at *; by_cases h0 : t = 0 <;> simp [h0] at hj ⊢ <;> (try split) <;> omega
  id_th e h := by simp only [mX, mTh] at *; by_cases h0 : e < 11 <;> simp [h0] <;> omega
  rank_po e e' h h' hp := by
    simp only [mX, mTh, Exec.po] at *
    by_cases h0 : e < 11 <;> by_cases h1 : e' < 11 <;> simp [h0, h1] at hp ⊢ <;> (repeat' split) <;> omega
  rank_sw e e' h := by
    simp only [mX] at *
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem mX_st {e : Nat} (he : e < 19) : stAt mX 2 mVal e = mSt e := by
  rcases nineteen he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mX_acc (e : Nat) : mX.acc e = accOf 2 (mX.th e) (mSt e) := rfl

theorem mX_graph : HPGraph mX 2 mVal mRf mMo mSc where
  hX := mX_ok
  K_pos := by decide
  acc e he := by rw [mX_acc, mX_st he]
  rf_load e a he hacc hat hw := by
    have he' : e < 19 := he
    rw [mX_acc] at hacc
    rcases nineteen he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mX, mTh, mSt, accOf, pinA, headA, dataA, epA] at hacc <;> subst hacc <;> simp at hat hw
    · exact Or.inr ⟨18, pinA 2 1 true, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨2, headA 0 true, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨3, headA 1 true, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sw e w he hrf := by
    have he' : e < 19 := he
    rcases nineteen he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mRf] at hrf <;> subst hrf <;> simp [mX]
  mo_asym a b h := by simp only [mMo] at *; omega
  mo_po a b x y ha hb hx hy wx wy ax ay bl ol hp := by
    have ha' : a < 19 := ha
    have hb' : b < 19 := hb
    rw [mX_acc] at hx hy
    simp only [mX, mTh, Exec.po] at hp
    rcases nineteen ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mX, mTh, mSt, accOf, pinA, headA, dataA, epA] at hx <;> subst hx <;> simp at wx ax <;>
    rcases nineteen hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mX, mTh, mSt, accOf, pinA, headA, dataA, epA] at hy <;> subst hy <;>
      simp at wy ay bl ol hp <;> simp [mMo]
  sc_total f g hf hg ff fg ne := by
    have hf' : f < 19 := hf
    have hg' : g < 19 := hg
    rw [mX_st hf'] at ff; rw [mX_st hg'] at fg
    rcases nineteen hf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mSt, isFence] at ff <;>
    rcases nineteen hg' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mSt, isFence] at fg ne <;> simp [mSc]
  fence w f g r x y hw hf hg hr ax wx atx ay wy aty bl ol ff fg pwf hsc pgr := by
    have hw' : w < 19 := hw
    have hr' : r < 19 := hr
    rw [mX_acc] at ax ay
    simp only [mX, mTh, Exec.po] at pwf pgr
    obtain ⟨rfl, rfl⟩ := hsc
    rcases nineteen hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at pwf <;>
      simp [mX, mTh, mSt, accOf, pinA, headA, dataA, epA] at ax <;> subst ax <;> simp at wx atx <;>
    rcases nineteen hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at pgr <;>
      simp [mX, mTh, mSt, accOf, pinA, headA, dataA, epA] at ay <;> subst ay <;>
      simp at wy aty bl ol <;> simp [mRf, mMo]
  coh r w w' x y hr hrf hx hy yw ya bl ol h1 h2 := by
    have r1 := rank_hb mX_ok h1
    have r2 := rank_hb mX_ok h2
    have w'N : w' < 19 := (hb_dom mX_ok h1).2
    have hr' : r < 19 := hr
    rw [mX_acc] at hx hy
    rcases nineteen hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mRf] at hrf <;> subst hrf <;>
      simp [mX, mTh, mSt, accOf, pinA, headA, dataA, epA] at hx <;> subst hx <;>
    rcases nineteen w'N with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mX, mTh, mSt, accOf, pinA, headA, dataA, epA] at hy <;> subst hy <;>
      simp at yw ya bl ol <;> simp [mX] at r1 r2

/-- The theorems apply: the reads of node 0 (event 15) and node 1 (event 17)
    happen before the frees of node 0 (event 9) and node 1 (event 10). -/
example : mX.hb 15 9 ∧ mX.hb 17 10 :=
  ⟨hp_read_before_free mX_graph (by decide) (by decide) (by decide) (mX_st (by decide)) (mX_st (by decide)),
   hp_read_before_free mX_graph (by decide) (by decide) (by decide) (mX_st (by decide)) (mX_st (by decide))⟩

/-- The one unpin (event 18) returns the pieces of both validating loads. -/
example : (own mX 2 mVal 18).f 14 = 1 ∧ (own mX 2 mVal 18).f 16 = 1 := by
  have hU : isUnpin mX 2 mVal 18 := ⟨by decide, by decide, mX_st (by decide)⟩
  have v14 : V mX 2 mVal 14 := ⟨by decide, by decide, ⟨0, mX_st (by decide)⟩, rfl⟩
  have v16 : V mX 2 mVal 16 := ⟨by decide, by decide, ⟨1, mX_st (by decide)⟩, rfl⟩
  constructor
  · show (if _ then 1 else 0) = 1
    rw [if_pos ⟨hU, v14, by decide, by decide, by decide⟩]
  · show (if _ then 1 else 0) = 1
    rw [if_pos ⟨hU, v16, by decide, by decide, by decide⟩]

end Storage.Many
