import Proverb.Machine.CellTurns
/-! Trial for RFC 0217: what a key type `K` of `RefCell<K, T>` must promise.

Every key belongs to a lane, and every cell stays in one lane. In a lane one
key can be used at a time, and that changes only while nothing is lent from it.
A `Group<g>` is alone in its lane, so nothing ever changes. The `Suspend`s of
one thread's fibers form a lane, and a wait is the change. A pool fiber that
moves between threads is a lane of its own. -/

namespace Proverb.Machine.CellKeys
open CellTurns

abbrev Lanes := Nat → CellTurns.State

def set (s : Lanes) (l : Nat) (v : CellTurns.State) : Lanes := fun x => if x = l then v else s x

/-- `home c` is the lane of a cell; a key opens only cells of its lane. -/
def Home (home : Nat → Nat) (s : Lanes) : Prop := ∀ l, ∀ b ∈ (s l).open_, home b.cell = l

inductive Step (home : Nat → Nat) : Lanes → Lanes → Prop
  | lane (s l v) (h : CellTurns.Step (s l) v) (at_ : ∀ b ∈ v.open_, home b.cell = l) :
      Step home s (set s l v)

inductive Steps (home : Nat → Nat) : Lanes → Lanes → Prop
  | refl (s) : Steps home s s
  | tail {s t u} : Steps home s t → Step home t u → Steps home s u

theorem always {home : Nat → Nat} {i s : Lanes} (e : ∀ l, (i l).open_ = [])
    (r : Steps home i s) : (∀ l, Good (s l)) ∧ Home home s := by
  induction r with
  | refl => exact ⟨fun l => ⟨by simp [e l], .inl (by simp [e l])⟩, fun l b hb => by simp [e l] at hb⟩
  | tail _ st ih =>
    cases st with
    | lane l v h at_ =>
      constructor
      · intro x
        by_cases q : x = l
        · subst q; simpa [set] using good_step (ih.1 x) h
        · simpa [set, q] using ih.1 x
      · intro x b hb
        by_cases q : x = l
        · subst q; exact at_ b (by simpa [set] using hb)
        · exact ih.2 x b (by simpa [set, q] using hb)

/-- A cell that is borrowed with `&mut` has no other open borrow, in any lane. -/
theorem no_clash {home : Nat → Nat} {i s : Lanes} (e : ∀ l, (i l).open_ = [])
    (r : Steps home i s) {l m : Nat} {b c : Borrow} (hb : b ∈ (s l).open_) (hc : c ∈ (s m).open_)
    (x : b.mode = .excl) (same : b.cell = c.cell) : l = m ∧ (s l).open_ = [b] := by
  obtain ⟨g, h⟩ := always e r
  have lm : l = m := by rw [← h l b hb, ← h m c hc, same]
  refine ⟨lm, ?_⟩
  rcases (g l).2 with a | ⟨d, q⟩
  · exact absurd (a b hb) (by simp [x])
  · rw [q] at hb ⊢
    rw [List.mem_singleton.mp hb]

/-- Without "a cell stays in one lane" it fails: a key type that hides its
group, or a cell with the key `Suspend` that reaches another thread. -/
example : ∃ s t u : Lanes, (∀ l, (s l).open_ = []) ∧
    CellTurns.Step (s 0) (t 0) ∧ CellTurns.Step (t 1) (u 1) ∧ u 0 = t 0 ∧
    (u 0).open_ = [⟨0, 7, .excl⟩] ∧ (u 1).open_ = [⟨0, 7, .excl⟩] := by
  let s : Lanes := fun _ => ⟨0, []⟩
  let v : CellTurns.State := ⟨0, [⟨0, 7, .excl⟩]⟩
  exact ⟨s, set s 0 v, set (set s 0 v) 1 v, fun _ => rfl,
    .borrowMut _ 7 rfl, .borrowMut _ 7 rfl, rfl, rfl, rfl⟩

end Proverb.Machine.CellKeys
