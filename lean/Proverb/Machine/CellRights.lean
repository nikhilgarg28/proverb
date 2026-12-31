/-
Trial: one cell type for any value, whose bytes a `&` doesn't cover at all.

A cell has a name, which is all that proofs see of it: it stays the same when
the bytes change and when the cell moves. The right to the bytes is a stake of
its own, tied to the name: whole, a part of it for reading, or a part of it for
atomic steps. An access of a cell's bytes needs both a part of the claim to the
value that the cell lies in and the right.

`Mutex<T>` is then an atomic cell beside a plain one, and the right to the
plain one lies at the word while the lock is free.
-/
import Proverb.Machine.CellTrial

namespace Proverb.Machine
open Charter Race

namespace CellRights
open ByteHeap
variable {V : Values}

/-- What a stake says of one name. -/
inductive Right where
  | none
  | plain (f : PFrac)
  | atomic (f : PFrac)
  | bad

def Right.join : Right → Right → Right
  | .none, x | x, .none => x
  | .plain f, .plain g => .plain (f + g)
  | .atomic f, .atomic g => .atomic (f + g)
  | _, _ => .bad

def Right.valid : Right → Prop
  | .none => True
  | .plain f | .atomic f => f.q ≤ 1
  | .bad => False

/-- `cellAt t s o`: the name of the cell that has byte `o` of a value `s` of type `t`. -/
abbrev Names (V : Values) := V.Ty → Option V.V → Nat → Option Nat

/-- A part of the claim to a value whose byte `b` is in the cell `i`. -/
def Reaches (cellAt : Names V) (x : Stake V) (b : Addr) (i : Nat) : Prop :=
  ∃ l t f s, x.cell l = .part t f s ∧ Covers l (V.size t) b ∧ cellAt t s (b.off - l.addr.off) = some i

def rightTo (r : Nat → Right) (i : Nat) : Access → Prop
  | .read => ∃ f, r i = .plain f
  | .write => r i = .plain .one
  | .atomic => ∃ f, r i = .atomic f

/-- The claims to values, and the rights to cells. -/
def allows (cellAt : Names V) (x : Stake V) (r : Nat → Right) (b : Addr) (a : Access) : Prop :=
  -- all of the value is the owner's, cells included: to move it, say
  accesses x b .write ∨
  -- a byte outside the cells
  (a = .read ∧ ∃ l t f s, x.cell l = .part t f s ∧ Covers l (V.size t) b ∧ cellAt t s (b.off - l.addr.off) = none) ∨
  -- a byte in one
  ∃ i, Reaches cellAt x b i ∧ rightTo r i a

theorem allows.touches {cellAt : Names V} {x : Stake V} {r} {b : Addr} {a : Access} (h : allows cellAt x r b a) :
    accesses x b .read := by
  rcases h with h | ⟨_, l, t, f, s, e, c, _⟩ | ⟨_, ⟨l, t, f, s, e, c, _⟩, _⟩
  · exact accesses.reads (a := .write) h
  · exact .inr ⟨l, t, f, s, e, c⟩
  · exact .inr ⟨l, t, f, s, e, c⟩

/-- Two parts of one claim agree on the value, so on the names of its cells. -/
theorem same_value {v : View V} {x y : Stake V} (h : books v (join x y)) {b : Addr} {l l' t t' f f' s s'}
    (ex : x.cell l = .part t f s) (cx : Covers l (V.size t) b)
    (ey : y.cell l' = .part t' f' s') (cy : Covers l' (V.size t') b) : l = l' ∧ t = t' ∧ s = s' := by
  obtain ⟨g, e⟩ := cell_left h ex
  obtain ⟨g', e'⟩ := cell_left (comm x y ▸ h : books v (join y x)) ey
  rw [comm y x] at e'
  have el := (same_cell h ex cx ey cy).1
  subst el; rw [e] at e'; cases e'; exact ⟨rfl, rfl, rfl⟩

theorem one_alone (f : PFrac) : ¬ (PFrac.one + f).q ≤ 1 := by
  have := f.pos
  rw [PFrac.add_q]
  simp only [PFrac.one]
  intro h; grind

theorem rights_apart {r r' : Nat → Right} {i : Nat} (h : (Right.join (r i) (r' i)).valid) {a a' : Access}
    (ha : rightTo r i a) (ha' : rightTo r' i a') : ¬ a.clash a' := by
  intro cl
  cases a <;> cases a' <;> simp only [rightTo, Access.clash] at ha ha' cl
  all_goals
    first
    | (rw [ha, ha'] at h; exact one_alone _ h)
    | (obtain ⟨f, ha⟩ := ha; rw [ha, ha'] at h; first | exact h | (rw [Right.join, PFrac.add_comm] at h; exact one_alone _ h))
    | (obtain ⟨g, ha'⟩ := ha'; rw [ha, ha'] at h; first | exact h | exact one_alone _ h)
    | (obtain ⟨f, ha⟩ := ha; obtain ⟨g, ha'⟩ := ha'; rw [ha, ha'] at h; exact h)

/-- Cells of any size: what may be out together makes no clashing accesses. -/
theorem apart (cellAt : Names V) {v : View V} {x y : Stake V} {r r' : Nat → Right} (h : books v (join x y))
    (hr : ∀ i, (Right.join (r i) (r' i)).valid) {b : Addr} {a a' : Access}
    (hx : allows cellAt x r b a) (hy : allows cellAt y r' b a') : ¬ a.clash a' := by
  have h' : books v (join y x) := comm x y ▸ h
  have tx := hx.touches
  have ty := hy.touches
  rcases hx with hx | ⟨rfl, l, t, f, s, ex, cx, nx⟩ | ⟨i, ⟨l, t, f, s, ex, cx, nx⟩, rx⟩
  · exact (write_alone h hx ty).elim
  all_goals
    rcases hy with hy | ⟨rfl, l', t', f', s', ey, cy, ny⟩ | ⟨j, ⟨l', t', f', s', ey, cy, ny⟩, ry⟩
    · exact (write_alone h' hy tx).elim
    all_goals
      obtain ⟨rfl, rfl, rfl⟩ := same_value h ex cx ey cy
      rw [nx] at ny
  · exact id
  · cases ny
  · cases ny
  · cases ny; exact rights_apart (hr i) rx ry

/-! ### Cells inside a cell's content

`Mutex<Atomic<u64>>`, say. A plain right also tells the content, as a claim to a location does, so parts of it agree
on the names of the cells inside. `at` gives the name of a byte's cell and the byte's place in it. -/
namespace Nested

inductive Right (V : Values) where
  | none
  | plain (f : PFrac) (t : V.Ty) (s : Option V.V)
  | atomic (f : PFrac)

/-- What the two sides may have of one name at once. -/
def Fit : Right V → Right V → Prop
  | .none, _ | _, .none => True
  | .plain f t s, .plain g t' s' => (f + g).q ≤ 1 ∧ t = t' ∧ s = s'
  | .atomic f, .atomic g => (f + g).q ≤ 1
  | _, _ => False

abbrev Places (V : Values) := V.Ty → Option V.V → Nat → Option (Nat × Nat)

/-- What the rights `r` allow at byte `o` of a value `s` that is borrowed with `&`. -/
inductive Allows (at_ : Places V) (r : Nat → Right V) : V.Ty → Option V.V → Nat → Access → Prop
  | outside {t s o} : at_ t s o = none → Allows at_ r t s o .read
  | write {t s o i o' t' s'} : at_ t s o = some (i, o') → r i = .plain .one t' s' → Allows at_ r t s o .write
  | atomic {t s o i o' f} : at_ t s o = some (i, o') → r i = .atomic f → Allows at_ r t s o .atomic
  | inside {t s o i o' f t' s' a} : at_ t s o = some (i, o') → r i = .plain f t' s' →
      Allows at_ r t' s' o' a → Allows at_ r t s o a

theorem apart (at_ : Places V) {r r' : Nat → Right V} (hr : ∀ i, Fit (r i) (r' i)) {t s o a a'}
    (hx : Allows at_ r t s o a) (hy : Allows at_ r' t s o a') : ¬ a.clash a' := by
  induction hx with
  | outside n =>
    cases hy with
    | outside _ => exact id
    | write m _ => rw [n] at m; cases m
    | atomic m _ => rw [n] at m; cases m
    | inside m _ _ => rw [n] at m; cases m
  | @write t s o i o' t' s' n e =>
    have h := hr i
    cases hy with
    | outside m => rw [n] at m; cases m
    | write m e' => rw [n] at m; cases m; rw [e, e'] at h; exact (one_alone _ h.1).elim
    | atomic m e' => rw [n] at m; cases m; rw [e, e'] at h; exact h.elim
    | inside m e' _ => rw [n] at m; cases m; rw [e, e'] at h; exact (one_alone _ h.1).elim
  | @atomic t s o i o' f n e =>
    have h := hr i
    cases hy with
    | outside m => rw [n] at m; cases m
    | write m e' => rw [n] at m; cases m; rw [e, e'] at h; exact h.elim
    | atomic _ _ => exact id
    | inside m e' _ => rw [n] at m; cases m; rw [e, e'] at h; exact h.elim
  | @inside t s o i o' f t' s' a n e _ ih =>
    have h := hr i
    cases hy with
    | outside m => rw [n] at m; cases m
    | write m e' =>
      rw [n] at m; cases m; rw [e, e', Fit, PFrac.add_comm] at h; exact (one_alone _ h.1).elim
    | atomic m e' => rw [n] at m; cases m; rw [e, e'] at h; exact h.elim
    | inside m e' k =>
      rw [n] at m; cases m; rw [e, e'] at h; obtain ⟨_, rfl, rfl⟩ := h; exact ih k

end Nested

/-! ### Without the name it breaks -/

/-- If proofs saw nothing at all of a cell, the right to one cell would pass for that to another: here both cells of a
pair have one name, and two threads that have the two whole rights write one byte. -/
theorem no_name (f : PFrac) (r r' : Nat → Right) (i : Nat) (a : rightTo r i .write) (b : rightTo r' i .write) :
    ¬ (Right.join (r i) (r' i)).valid := fun h => rights_apart h a b trivial

end CellRights
end Proverb.Machine
