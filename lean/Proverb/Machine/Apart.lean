/-
Which accesses a Corp's stakes allow (RFC 0134 `corp.apart`), and the
rights of the race theorem (`Race.lean`) that follow from it for all Corps
of a program at once.

Two stakes are out together when some memory and some rest exist whose books
accept them. That their join is valid in the charter says less: the Heap's
charter takes two cells that overlap, and only its books refuse them
(`ByteHeap.valid_overlap`).
-/
import Proverb.Machine.Corp
import Proverb.Machine.Race
import Proverb.Machine.ByteHeap

namespace Proverb.Machine
open Charter Race

inductive Access where
  | read
  | write
  | atomic
  deriving DecidableEq

/-- Two accesses to one byte that must not be made at the same time. -/
def Access.clash : Access → Access → Prop
  | .read, .read | .atomic, .atomic => False
  | _, _ => True

theorem Access.clash_comm {a b : Access} (h : a.clash b) : b.clash a := by
  cases a <;> cases b <;> trivial

/-- `corp.apart` with `Reach = ()`. -/
structure Apart {Vs : Values} {F : Family} {t : Nat} (C : Corp Vs F t) where
  allows : F.S t → Addr → Access → Prop
  /-- Only to blocks of its own. -/
  inside : ∀ {v x rest b a}, C.books v (join x rest) → allows x b a → ∃ blk, v b.blk = some blk
  apart : ∀ {v x y rest b a a'}, C.books v (join (join x y) rest) → allows x b a → allows y b a' →
    ¬ a.clash a'
  /-- Who may retire a block may write all of it. -/
  whole : ∀ {i n al off}, off < n → allows (C.born ⟨i, 0⟩ n al) ⟨i, off⟩ .write

/-- What may be out at the same time, in all Corps: one memory has it in its
    books. -/
def Out (S : Setting) (x : Holding S.F) : Prop :=
  ∃ m : Mem S.Vs, m.wf ∧ ∃ rest : Holding S.F, ∀ t, (S.C t).books (m.view t) (join (x t) (rest t))

theorem view_tag {Vs : Values} {m : Mem Vs} {c d i : Nat} {b b' : Block Vs}
    (h : m.view c i = some b) (h' : m.view d i = some b') : c = d := by
  unfold Mem.view at h h'
  split at h
  · rename_i a hl
    rw [hl] at h'
    simp only at h h'
    split at h <;> split at h'
    · rename_i e e'; exact e.symm.trans e'
    all_goals simp_all
  · cases h

/-- The rights that all Corps give together. -/
def rights (S : Setting) (A : ∀ t, Apart (S.C t)) : Rights (Holding S.F) (Addr × Access) where
  ok := Out S
  part a b h := by
    obtain ⟨m, wf, rest, h⟩ := h
    exact ⟨m, wf, join b rest, fun t => by
      have := h t; rwa [Holding.join_apply, assoc] at this⟩
  clash a b := a.1 = b.1 ∧ a.2.clash b.2
  allows x a := ∃ t, (A t).allows (x t) a.1 a.2
  apart x y a b h ha hb := by
    obtain ⟨m, _, rest, h⟩ := h
    obtain ⟨t, ha⟩ := ha
    obtain ⟨u, hb⟩ := hb
    rintro ⟨e, cl⟩
    have ht := h t
    have hu := h u
    rw [Holding.join_apply] at ht hu
    obtain ⟨_, h1⟩ := (A t).inside (rest := join (y t) (rest t)) (by rwa [← assoc]) ha
    obtain ⟨_, h2⟩ := (A u).inside (rest := join (x u) (rest u))
      (by rwa [← assoc, comm (y u)]) hb
    rw [← e] at h2
    obtain rfl := view_tag h1 h2
    exact (A t).apart ht ha (e ▸ hb) cl

/-! ### The Heap -/

namespace ByteHeap
open RunCells
variable {V : Values}

/-- `l`'s `w` bytes have `b` among them. An empty cell has none. -/
def Covers (l : Loc) (w : Nat) (b : Addr) : Prop :=
  b.blk = l.addr.blk ∧ l.addr.off ≤ b.off ∧ b.off < l.addr.off + w

theorem Covers.spans {l : Loc} {w : Nat} {b : Addr} (h : Covers l w b) : Spans l w b :=
  ⟨h.1, h.2.1, by have := h.2.2; simp only [span]; omega⟩

/-- Its owner may use the byte itself: no cell has it. -/
def Free : Carve → Prop
  | .raw => True
  | .cells _ size count => count * size = 0

def Owned (x : Stake V) (b : Addr) : Prop := ∃ h, x.byte b = .held h ∧ Free h.use

/-- A cell held whole allows a write to its bytes, a part of it a read. -/
def accesses (x : Stake V) (b : Addr) : Access → Prop
  | .read => Owned x b ∨ ∃ l t f s, x.cell l = .part t f s ∧ Covers l (V.size t) b
  | .write => Owned x b ∨ ∃ l t s, x.cell l = .part t .one s ∧ Covers l (V.size t) b
  | .atomic => False

theorem accesses.reads {x : Stake V} {b : Addr} {a : Access} (h : accesses x b a) :
    accesses x b .read := by
  cases a with
  | read => exact h
  | write => exact h.imp id fun ⟨l, t, s, h⟩ => ⟨l, t, _, s, h⟩
  | atomic => exact h.elim

theorem Owned.not_cell {v : View V} {x : Stake V} (h : books v x) {b : Addr} (o : Owned x b) {l : Loc} {t f s}
    (e : x.cell l = .part t f s) : ¬ Covers l (V.size t) b := by
  intro c
  obtain ⟨⟨al, real, use⟩, hb, fr⟩ := o
  have := h.laid.fits (.inr ⟨t, f, s, e, rfl⟩) c.spans
  rw [hb] at this
  cases use with
  | raw => exact this
  | cells base size count =>
    obtain ⟨w, i, hi, _⟩ := this
    have pos : 0 < V.size t := by have := c.2; omega
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) (w ▸ pos)) fr

theorem cell_left {v : View V} {x y : Stake V} (h : books v (join x y)) {l t f s} (e : x.cell l = .part t f s) :
    ∃ g, (join x y).cell l = .part t g s := cell_part (b := y.cell l) (h.ok.2.2 l) e

theorem Owned.left {v : View V} {x y : Stake V} (h : books v (join x y)) {b : Addr} (o : Owned x b) :
    Owned (join x y) b :=
  let ⟨p, e, f⟩ := o; ⟨p, Own.keep (h.ok.2.1 b) e, f⟩

theorem write_alone {v : View V} {x y : Stake V} (h : books v (join x y)) {b : Addr}
    (hx : accesses x b .write) (hy : accesses y b .read) : False := by
  have h' : books v (join y x) := comm x y ▸ h
  rcases hx with ox | ⟨l, t, s, ex, cx⟩
  · rcases hy with ⟨_, ey, _⟩ | ⟨l', t', f', s', ey, cy⟩
    · obtain ⟨_, ex, _⟩ := ox
      have := h.ok.2.1 b
      rw [show (join x y).byte b = join (x.byte b) (y.byte b) from rfl, ey] at this
      rw [Own.alone this] at ex; cases ex
    · obtain ⟨g, e⟩ := cell_left h' ey
      exact Owned.not_cell h (ox.left h) (by rw [comm x y]; exact e) cy
  · obtain ⟨g, e⟩ := cell_left h ex
    rcases hy with oy | ⟨l', t', f', s', ey, cy⟩
    · exact Owned.not_cell h' (oy.left h') (by rw [comm y x]; exact e) cx
    · by_cases el : l = l'
      · subst el
        have := h.ok.2.2 l
        rw [show (join x y).cell l = join (x.cell l) (y.cell l) from rfl, ex] at this
        rw [cell_whole this] at ey; cases ey
      · obtain ⟨g', e'⟩ := cell_left h' ey
        rw [comm y x] at e'
        refine h.laid.apart (.inr ⟨t, g, s, e, rfl⟩) (.inr ⟨t', g', s', e', rfl⟩) el (.inr ?_)
        have := cx.2; have := cy.2
        exact ⟨cx.1.symm.trans cy.1, by omega, by omega, by simp only [span]; omega⟩

theorem accesses_live {v : View V} {x : Stake V} (h : books v x) {b : Addr} (a : accesses x b .read) :
    ∃ k, v b.blk = some k ∧ b.off < span k.size := by
  rcases a with ⟨_, e, _⟩ | ⟨l, t, f, s, e, c⟩
  · obtain ⟨k, hk, lt, _⟩ := h.byte b _ e; exact ⟨k, hk, lt⟩
  · obtain ⟨k, hk, ⟨le, _⟩, _⟩ := h.cell l t f s e
    exact ⟨k, c.1 ▸ hk, by have := c.2.2; simp only [span]; omega⟩

/-- Charters look at one location at a time. The whole claims to two cells that
    overlap are valid together, and both allow a write to byte 1. -/
theorem valid_overlap (t : V.Ty) (two : 2 ≤ V.size t) :
    let x : Loc → Stake V := fun a => ⟨fun _ => .none, fun _ => .none, fun l => if l = a then .part t .one none else .none⟩
    valid (join (x ⟨⟨0, 0⟩, 0⟩) (x ⟨⟨0, 1⟩, 0⟩)) ∧
      accesses (x ⟨⟨0, 0⟩, 0⟩) ⟨0, 1⟩ .write ∧ accesses (x ⟨⟨0, 1⟩, 0⟩) ⟨0, 1⟩ .write := by
  refine ⟨⟨fun _ => by simp [join, valid, Own.combine], fun _ => by simp [join, valid, Own.combine], fun l => ?_⟩,
    .inr ⟨_, t, none, ite_eq_left rfl, rfl, by decide, by show 1 < 0 + _; omega⟩,
    .inr ⟨_, t, none, ite_eq_left rfl, rfl, by decide, by show 1 < 1 + _; omega⟩⟩
  show CellPart.valid (CellPart.join (if _ then _ else _) (if _ then _ else _))
  by_cases a : l = ⟨⟨0, 0⟩, 0⟩
  · subst a; simp [CellPart.valid, PFrac.one]
  · by_cases b : l = ⟨⟨0, 1⟩, 0⟩ <;> simp [a, b, CellPart.valid, PFrac.one]

noncomputable def apart (V : Values) (R : Nat → Type _) [∀ i, Charter (R i)] : Apart (corp V R) where
  allows := accesses
  inside h a := by
    obtain ⟨k, hk, _⟩ := accesses_live (drop h.1) a.reads
    exact ⟨k, hk⟩
  apart {v x y rest b a a'} h hx hy cl := by
    have h := drop h.1
    cases a with
    | write => exact write_alone h hx hy.reads
    | atomic => exact hx
    | read => cases a' with
      | write => exact write_alone (comm x y ▸ h) hy hx
      | read => exact cl
      | atomic => exact hy
  whole {i n al off} lt := .inl ⟨⟨al, min n 1, .raw⟩, by
    refine (unit_left _).trans (ite_eq_left ?_)
    exact ⟨rfl, Nat.zero_le _, by simp only [span]; omega⟩, trivial⟩

end ByteHeap

end Proverb.Machine
