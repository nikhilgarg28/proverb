/-
Trial: values with cells inside that atomic steps may change behind a `&`.

`marks t o` says that byte `o` of a value of type `t` belongs to such a cell.
Whoever has a part of the claim to the value may read its other bytes and make
atomic steps on the marked ones; only who has all of it may use the marked
bytes plainly.
-/
import Proverb.Machine.Apart

namespace Proverb.Machine
open Charter Race

namespace ByteHeap
open RunCells
variable {V : Values}

def Marked (V : Values) (marks : V.Ty → Nat → Prop) (l : Loc) (t : V.Ty) (b : Addr) : Prop :=
  Covers l (V.size t) b ∧ marks t (b.off - l.addr.off)

def cellAccesses (marks : V.Ty → Nat → Prop) (x : Stake V) (b : Addr) : Access → Prop
  | .read => accesses x b .write ∨
      ∃ l t f s, x.cell l = .part t f s ∧ Covers l (V.size t) b ∧ ¬ marks t (b.off - l.addr.off)
  | .write => accesses x b .write
  | .atomic => accesses x b .write ∨
      ∃ l t f s, x.cell l = .part t f s ∧ Covers l (V.size t) b ∧ marks t (b.off - l.addr.off)

/-- Every such access is by someone whom the old rule lets read there. -/
theorem cellAccesses.touches {marks : V.Ty → Nat → Prop} {x : Stake V} {b : Addr} {a : Access}
    (h : cellAccesses marks x b a) : accesses x b .read := by
  cases a with
  | write => exact accesses.reads (a := .write) h
  | read =>
    rcases h with h | ⟨l, t, f, s, e, c, _⟩
    · exact accesses.reads (a := .write) h
    · exact .inr ⟨l, t, f, s, e, c⟩
  | atomic =>
    rcases h with h | ⟨l, t, f, s, e, c, _⟩
    · exact accesses.reads (a := .write) h
    · exact .inr ⟨l, t, f, s, e, c⟩

/-- Two parts that cover one byte are parts of one claim, so they agree on what is marked. -/
theorem same_cell {v : View V} {x y : Stake V} (h : books v (join x y)) {b : Addr} {l l' t t' f f' s s'}
    (ex : x.cell l = .part t f s) (cx : Covers l (V.size t) b)
    (ey : y.cell l' = .part t' f' s') (cy : Covers l' (V.size t') b) : l = l' ∧ t = t' := by
  obtain ⟨g, e⟩ := cell_left h ex
  obtain ⟨g', e'⟩ := cell_left (comm x y ▸ h : books v (join y x)) ey
  rw [comm y x] at e'
  by_cases el : l = l'
  · subst el; rw [e] at e'; cases e'; exact ⟨rfl, rfl⟩
  · exfalso
    refine h.laid.apart (.inr ⟨t, g, s, e, rfl⟩) (.inr ⟨t', g', s', e', rfl⟩) el (.inr ?_)
    have := cx.2; have := cy.2
    exact ⟨cx.1.symm.trans cy.1, by omega, by omega, by simp only [span]; omega⟩

/-- `corp.apart` with cells: nothing races that the old rule kept apart. -/
noncomputable def cellApart (V : Values) (marks : V.Ty → Nat → Prop) (R : Nat → Type _) [∀ i, Charter (R i)] :
    Apart (corp V R) where
  allows := cellAccesses marks
  inside h a := by
    obtain ⟨k, hk, _⟩ := accesses_live (drop h.1) a.touches
    exact ⟨k, hk⟩
  apart {v x y rest b a a'} h hx hy cl := by
    have h := drop h.1
    have h' : books v (join y x) := comm x y ▸ h
    have wx : accesses x b .write → False := fun w => write_alone h w hy.touches
    have wy : accesses y b .write → False := fun w => write_alone h' w hx.touches
    cases a <;> cases a' <;> try exact cl
    all_goals first
      | exact wx hx
      | exact wy hy
      | (rcases hx with hx | ⟨l, t, f, s, ex, cx, mx⟩
         · exact wx hx
         rcases hy with hy | ⟨l', t', f', s', ey, cy, my⟩
         · exact wy hy
         obtain ⟨rfl, rfl⟩ := same_cell h ex cx ey cy
         first | exact mx my | exact my mx)
  whole lt := (apart V R).whole lt

/-- With no marks it is the rule of today. -/
theorem cellAccesses_none (x : Stake V) (b : Addr) :
    cellAccesses (fun _ _ => False) x b .read ↔ accesses x b .read :=
  ⟨cellAccesses.touches, fun h => by
    rcases h with h | ⟨l, t, f, s, e, c⟩
    · exact .inl (.inl h)
    · exact .inr ⟨l, t, f, s, e, c, id⟩⟩

end ByteHeap
end Proverb.Machine
