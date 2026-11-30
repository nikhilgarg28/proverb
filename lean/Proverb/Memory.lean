/-
The memory primitives of the interpreter against their permissions
(core.sound.trusted, second obligation), for one-cell blocks.

`Agree` is heap agreement (core.ghost.heap): what the permissions say about
each block is true of the machine's heap. Each primitive, called with the
permission its contract needs, is not stuck and leaves the heap in agreement
with the permissions its contract gives.
-/
import Proverb.Dyn

namespace Proverb

/-- The permission that exists for a block, if any. A function, so a block
has at most one. -/
inductive PK where
  | pointsTo
  | uninit
  deriving DecidableEq, Repr

abbrev Perms := Nat → Option PK

def Perms.set (ps : Perms) (b : Nat) (k : Option PK) : Perms :=
  fun b' => if b' = b then k else ps b'

/-- Heap agreement. -/
def Agree (heap : Array (Option Val)) (ps : Perms) : Prop :=
  ∀ b k, ps b = some k →
    ∃ v, heap[b]? = some (some v) ∧ (v.isEmpty = true ↔ k = .uninit)

theorem agree_bound {heap : Array (Option Val)} {ps : Perms} (h : Agree heap ps)
    {b : Nat} {k : PK} (hb : ps b = some k) : b < heap.size := by
  obtain ⟨v, hv, _⟩ := h b k hb
  have : heap[b]?.isSome := by simp [hv]
  simpa using this

/-- `alloc` needs nothing and gives `Uninit` for the new block. -/
theorem alloc_ok (st : MState) (ps : Perms) (h : Agree st.heap ps) :
    ∃ st', callTrusted "alloc" [] st = .ok (.ptr st.heap.size, st')
      ∧ Agree st'.heap (ps.set st.heap.size (some .uninit))
      ∧ st'.heap.size = st.heap.size + 1 := by
  refine ⟨{ st with heap := st.heap.push (some .empty) }, rfl, ?_, by simp⟩
  intro b k hb
  by_cases e : b = st.heap.size
  · subst e
    simp [Perms.set] at hb
    subst hb
    exact ⟨.empty, by simp, by simp [Val.isEmpty]⟩
  · simp [Perms.set, e] at hb
    obtain ⟨v, hv, hk⟩ := h b k hb
    have lt := agree_bound h hb
    refine ⟨v, ?_, hk⟩
    simp [Array.getElem?_push, e, hv]

theorem agree_set {heap : Array (Option Val)} {ps : Perms} (h : Agree heap ps)
    (b : Nat) (lt : b < heap.size) (w : Option Val) (k' : Option PK)
    (hk : ∀ k, k' = some k → ∃ v, w = some v ∧ (v.isEmpty = true ↔ k = .uninit)) :
    Agree (heap.set! b w) (ps.set b k') := by
  intro c k hc
  by_cases e : c = b
  · subst e
    simp [Perms.set] at hc
    obtain ⟨v, hw, hv⟩ := hk k hc
    exact ⟨v, by simp [Array.set!, lt, hw], hv⟩
  · simp [Perms.set, e] at hc
    obtain ⟨v, hv, hk⟩ := h c k hc
    refine ⟨v, ?_, hk⟩
    have : b ≠ c := fun x => e x.symm
    simp [Array.set!, this, hv]

/-- `init` needs `Uninit` and gives `PointsTo`. -/
theorem init_ok (st : MState) (ps : Perms) (h : Agree st.heap ps) (b : Nat) (v : Val)
    (hp : ps b = some .uninit) (hv : v.isEmpty = false) :
    ∃ st', callTrusted "init" [.ptr b, v] st = .ok (.unit, st')
      ∧ Agree st'.heap (ps.set b (some .pointsTo))
      ∧ st'.heap.size = st.heap.size := by
  obtain ⟨w, hw, _⟩ := h b _ hp
  refine ⟨{ st with heap := st.heap.set! b (some v) }, by simp [callTrusted, hw]; rfl, ?_, by simp [Array.set!]⟩
  apply agree_set h b (agree_bound h hp)
  intro k hk
  cases hk
  exact ⟨v, rfl, by simp [hv]⟩

/-- `read` needs `&PointsTo`; it changes nothing and reads a value. -/
theorem read_ok (st : MState) (ps : Perms) (h : Agree st.heap ps) (b : Nat)
    (hp : ps b = some .pointsTo) :
    ∃ v, callTrusted "read" [.ptr b] st = .ok (v, st) ∧ v.isEmpty = false := by
  obtain ⟨w, hw, hk⟩ := h b _ hp
  have ne : w.isEmpty = false := by
    cases hwe : w.isEmpty
    · rfl
    · have := hk.mp hwe; cases this
  exact ⟨w, by simp [callTrusted, hw, ne]; rfl, ne⟩

/-- `take` needs `PointsTo` and gives `Uninit`. -/
theorem take_ok (st : MState) (ps : Perms) (h : Agree st.heap ps) (b : Nat)
    (hp : ps b = some .pointsTo) :
    ∃ v st', callTrusted "take" [.ptr b] st = .ok (v, st')
      ∧ Agree st'.heap (ps.set b (some .uninit))
      ∧ st'.heap.size = st.heap.size := by
  obtain ⟨w, hw, hk⟩ := h b _ hp
  have ne : w.isEmpty = false := by
    cases hwe : w.isEmpty
    · rfl
    · have := hk.mp hwe; cases this
  refine ⟨w, { st with heap := st.heap.set! b (some .empty) }, by simp [callTrusted, hw, ne]; rfl, ?_, by simp [Array.set!]⟩
  apply agree_set h b (agree_bound h hp)
  intro k hk'
  cases hk'
  exact ⟨.empty, rfl, by simp [Val.isEmpty]⟩

/-- `free` needs `Uninit` and gives nothing: no permission for the block
remains, so nothing can reach it again. -/
theorem free_ok (st : MState) (ps : Perms) (h : Agree st.heap ps) (b : Nat)
    (hp : ps b = some .uninit) :
    ∃ st', callTrusted "free" [.ptr b] st = .ok (.unit, st')
      ∧ Agree st'.heap (ps.set b none)
      ∧ st'.heap.size = st.heap.size := by
  obtain ⟨w, hw, _⟩ := h b _ hp
  refine ⟨{ st with heap := st.heap.set! b none }, by simp [callTrusted, hw]; rfl, ?_, by simp [Array.set!]⟩
  apply agree_set h b (agree_bound h hp)
  intro k hk
  cases hk

/-- The empty heap agrees with no permissions. -/
theorem agree_initial : Agree #[] (fun _ => none) := by
  intro b k hb; cases hb

end Proverb
