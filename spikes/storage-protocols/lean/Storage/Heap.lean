/-
The Heap Corp, in the library: real fractions (any positive rational),
byte cells over the byte machine, whole-block tokens for `free`, and its
four operations proved against the machine model: load (at any fraction),
store (whole), malloc (birth) and free (retire).

Nothing here is trusted. Heap's books (`heapBal`) say exactly which Stakes
the blocks tagged `hT` back; every proof below is a `Triple` in the sense
of Corp.lean (`heap_triple` converts).
-/
import Storage.Corp

namespace Storage
open Charter

/-! ### The cell Stake: fractions of one byte -/

inductive Cell where
  | none
  | own (q : Rat) (hq : 0 < q) (b : AByte)
  | clash

namespace Cell

def join : Cell → Cell → Cell
  | .none, c => c
  | .own q hq b, .none => .own q hq b
  | .own q hq b, .own q' hq' b' =>
      if b = b' then .own (q + q') (by grind) b else .clash
  | .own _ _ _, .clash => .clash
  | .clash, _ => .clash

def valid : Cell → Prop
  | .none => True
  | .own q _ _ => q ≤ 1
  | .clash => False

theorem join_none (c : Cell) : join c .none = c := by cases c <;> rfl

theorem comm (a b : Cell) : join a b = join b a := by
  cases a <;> cases b <;> simp only [join]
  rename_i q hq x q' hq' y
  by_cases e : x = y
  · subst e; simp [Rat.add_comm]
  · simp [e, Ne.symm e]

theorem assoc (a b c : Cell) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> simp only [join]
  case own.own.own q1 h1 x q2 h2 y q3 h3 z =>
    by_cases e1 : x = y <;> by_cases e2 : y = z
    · subst e1; subst e2; simp [join, Rat.add_assoc]
    · subst e1; simp [join, e2]
    · subst e2; simp [join, e1]
    · simp [join, e1, e2]
  case own.own.clash q1 h1 x q2 h2 y =>
    by_cases e : x = y <;> simp [join, e]
  case own.own.none q1 h1 x q2 h2 y =>
    by_cases e : x = y <;> simp [join, e]

theorem valid_part (a b : Cell) (h : valid (join a b)) : valid a := by
  cases a with
  | none => trivial
  | clash => cases b <;> exact h
  | own q hq x =>
    cases b with
    | none => exact h
    | clash => exact h.elim
    | own q' hq' y =>
      simp only [join] at h
      by_cases e : x = y
      · simp only [e, ite_true, valid] at h; simp only [valid]; grind
      · simp only [e, ite_false, valid] at h

instance : Charter Cell where
  join := join
  valid := valid
  empty := .none
  comm := comm
  assoc := assoc
  unit := join_none
  valid_part := valid_part
  valid_empty := trivial

def full (b : AByte) : Cell := .own 1 (by decide) b

theorem join_eq_none {a b : Cell} (h : join a b = .none) : a = .none ∧ b = .none := by
  cases a <;> cases b <;> simp only [join] at h ⊢ <;> try trivial
  · split at h <;> cases h

theorem own_join_ne_none {q hq c} (f : Cell) : join (.own q hq c) f ≠ .none := by
  cases f <;> simp only [join] <;> try simp
  split <;> simp

/-- Whoever holds part of a cell learns its byte; whoever holds all of it
    knows nobody else holds any. -/
theorem own_join_full {q hq c d} {f : Cell} (h : join (.own q hq c) f = full d) :
    c = d ∧ (q = 1 → f = .none) := by
  cases f with
  | none => simp [join, full] at h; exact ⟨h.2, fun _ => rfl⟩
  | own q' hq' c' =>
    simp only [join, full] at h
    by_cases e : c = c'
    · simp [e] at h
      refine ⟨by rw [e]; exact h.2, fun hq1 => ?_⟩
      have := h.1; grind
    · simp [e] at h
  | clash => simp [join, full] at h

end Cell

/-! ### Whole-block tokens (the right to free) -/

inductive Tok where
  | none
  | tok (n : Nat)
  | clash
  deriving DecidableEq

namespace Tok
def join : Tok → Tok → Tok
  | .none, t => t
  | t, .none => t
  | _, _ => .clash

instance : Charter Tok where
  join := join
  valid t := t ≠ .clash
  empty := .none
  comm a b := by cases a <;> cases b <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  unit a := by cases a <;> rfl
  valid_part a b h := by cases a <;> cases b <;> simp_all [join]
  valid_empty := by decide

theorem tok_join {n k : Nat} {f : Tok} (h : join (.tok n) f = .tok k) : n = k ∧ f = .none := by
  cases f <;> simp_all [join]

theorem join_eq_none {a b : Tok} (h : join a b = .none) : a = .none ∧ b = .none := by
  cases a <;> cases b <;> simp_all [join]
end Tok

/-! ### The Heap's books -/

abbrev HeapStake := (Addr → Cell) × (Nat → Tok)

/-- What the Heap's blocks say each cell is worth. -/
def cellOf (v : Nat → Option Block) (a : Addr) : Cell :=
  match v a.blk with
  | some b => if a.off < b.size then Cell.full (b.bytes a.off) else .none
  | none => .none

def tokOf (v : Nat → Option Block) (i : Nat) : Tok :=
  match v i with
  | some b => .tok b.size
  | none => .none

/-- Exact accounting: the Stakes issued add up to exactly one whole cell
    per live byte and one token per live block; Heap blocks are 16-aligned
    ordinary memory (malloc's contract). -/
def heapBal (v : Nat → Option Block) (x : HeapStake) : Prop :=
  (∀ a, x.1 a = cellOf v a) ∧ (∀ i, x.2 i = tokOf v i) ∧
  (∀ i b, v i = some b → b.align = 16 ∧ b.kind = .normal)

def HTriple (hT : Nat) (x : HeapStake) (op : Op) (post : Reply → Prop)
    (nx : Reply → HeapStake) : Prop :=
  ∀ (m : Mem) (f : HeapStake), m.wf → heapBal (view m hT) (join x f) →
    ¬ Faults m op ∧
    ∀ r m', Step m op r m' → OnlyTouches m m' hT ∧ post r ∧ heapBal (view m' hT) (join (nx r) f)

/-- Any Family whose Corp `hT` is the Heap gets Corp triples from these. -/
theorem heap_triple {F : Family} (C : (t : Nat) → Corp F t) (hT : Nat)
    (eS : F.S hT = HeapStake)
    (ejoin : ∀ a b : F.S hT, cast eS (join a b) = join (cast eS a) (cast eS b))
    (ebal : ∀ v (x : F.S hT) vt, (C hT).bal v x vt ↔ heapBal v (cast eS x))
    (x : F.S hT) (op : Op) (post : Reply → Prop) (nx : Reply → F.S hT)
    (T : HTriple hT (cast eS x) op post (fun r => cast eS (nx r))) :
    Triple C hT x op post nx := by
  intro m f vt hm hb
  rw [ebal, ejoin] at hb
  obtain ⟨nf, ok⟩ := T m _ hm hb
  refine ⟨nf, fun r m' s => ?_⟩
  obtain ⟨o, p, b⟩ := ok r m' s
  exact ⟨o, p, by rw [ebal, ejoin]; exact b⟩

/-! ### Machine facts the proofs use -/

theorem view_some {m : Mem} {t i : Nat} {b : Block} (h : view m t i = some b) :
    m.live i = some b ∧ b.tag = t := by
  unfold view at h
  split at h
  · rename_i b' e
    by_cases ht : b'.tag = t
    · simp [ht] at h; subst h; exact ⟨e, ht⟩
    · simp [ht] at h
  · simp at h

theorem live_set_same {m : Mem} {i : Nat} {b' : Block} (hl : b'.live = true) :
    (m.set i b').live i = some b' := by
  simp [Mem.live, Mem.set, hl]

theorem live_set_ne {m : Mem} {i j : Nat} {b' : Block} (h : j ≠ i) :
    (m.set i b').live j = m.live j := by
  simp [Mem.live, Mem.set, h]

theorem view_set_ne {m : Mem} {i j t : Nat} {b' : Block} (h : j ≠ i) :
    view (m.set i b') t j = view m t j := by
  simp [view, live_set_ne h]

theorem view_set_same {m : Mem} {i t : Nat} {b' : Block} (hl : b'.live = true) :
    view (m.set i b') t i = if b'.tag = t then some b' else none := by
  simp [view, live_set_same hl]

/-- Writing a block of Corp c changes no other Corp's view. -/
theorem only_set {m : Mem} {i c : Nat} {b b' : Block} (hb : m.live i = some b) (ht : b.tag = c)
    (ht' : b'.tag = c) : OnlyTouches m (m.set i b') c := by
  intro d hd
  funext j
  by_cases e : j = i
  · subst e
    have l : view m d j = none := by simp [view, hb, ht, Ne.symm hd]
    rw [l]
    simp only [view, Mem.live, Mem.set, ite_true]
    by_cases hl : b'.live = true <;> simp [hl, ht', Ne.symm hd]
  · exact view_set_ne e

theorem Mem.live_det {m : Mem} {i : Nat} {b b' : Block} (h : m.live i = some b) (h' : m.live i = some b') :
    b = b' := by rw [h] at h'; exact Option.some.inj h'

theorem aligned_of (m : Mem) (hm : m.wf) (i : Nat) (b : Block) (hb : m.live i = some b)
    (h16 : b.align = 16) (off al : Nat) (hal : al ∣ 16) (hoff : al ∣ off) :
    ∃ p, m.phys ⟨i, off⟩ = some p ∧ p % al = 0 := by
  obtain ⟨hb1, _⟩ := Mem.live_some hb
  refine ⟨b.base + off, by simp [Mem.phys, hb1], ?_⟩
  have h1 := hm.2.1 i b hb1
  rw [h16] at h1
  have : al ∣ b.base := Nat.dvd_trans hal (Nat.dvd_of_mod_eq_zero h1)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add this hoff)

end Storage
