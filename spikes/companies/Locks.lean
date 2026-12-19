import Companies

namespace Companies.Mutex

/-- Only an atomic instruction supplies the first two stakes, matching its
    physical transition. Ordinary clients hold only the unlock right. -/
inductive Right where
  | unlocked | locked | unlockRight
  deriving DecidableEq
open Right

def balanced (P : Int → Prop) (value : Int) (p : Stakes Right) (s : Nat) :=
  (p unlocked = 1 ∧ p locked = 0 ∧ p unlockRight = 0 ∧ s = 1 ∧ P value) ∨
  (p unlocked = 0 ∧ p locked = 1 ∧ p unlockRight = 1 ∧ s = 0)

theorem acquire (i : Cell) (P : Int → Prop) (v : Int) :
    Exchange (At i (balanced P v)) (issue unlocked) (single i 0)
      (issue locked + issue unlockRight) (single i 1) := by
  apply exactCell
  intro f n h
  refine ⟨0, ?_⟩
  simp [balanced,issue] at *
  omega

theorem acquiredValue (P : Int → Prop) (v : Int) (n : Nat) (f : Stakes Right)
    (ok : balanced P v (issue unlocked + f) n) : P v := by
  simp [balanced,issue] at ok
  exact ok.2.2.2.2

theorem release (i : Cell) (P : Int → Prop) (v : Int) :
    Exchange (At i (balanced P v)) (issue locked + issue unlockRight) (single i 1)
      (issue unlocked) (single i 0) ↔ P v := by
  constructor
  · intro h
    have ok : At i (balanced P v) (issue locked + issue unlockRight + issue locked 0)
        (single i 0) := ⟨0,by simp [balanced,issue],rfl⟩
    obtain ⟨_,⟨_,new,_⟩,_⟩ := h _ _ ok
    exact acquiredValue _ _ _ _ new
  · intro inv
    apply exactCell
    intro f n h
    refine ⟨1,?_⟩
    simp [balanced,issue,inv] at *
    omega

theorem noTwoGuards (P : Int → Prop) (v : Int) (n : Nat) (f : Stakes Right) :
    ¬ balanced P v (issue unlockRight 2 + f) n := by
  simp [balanced,issue]
  omega

/-- A failed CAS leaves the bit and all ownership untouched. It cannot
    withdraw the cell using the locked bit. -/
theorem failedCAS (i : Cell) (P : Int → Prop) (v : Int) :
    ¬ Exchange (At i (balanced P v)) (issue locked) (single i 0)
      (issue locked + issue unlockRight) (single i 1) := by
  intro h
  have ok : At i (balanced P v) (issue locked + issue unlockRight)
      (single i 0) := ⟨0,by simp [balanced,issue],rfl⟩
  obtain ⟨_,⟨_,bad,_⟩,_⟩ := h _ _ ok
  simp [balanced,issue] at bad

end Companies.Mutex

namespace Companies.Order
/-- One common ranking across the entire blocking domain. A task's unique
    permit carries its complete set of locks. Before blocking, the requested
    rank must exceed every held rank. A waiter cannot change its holdings. -/
abbrev Task := Nat
abbrev Lock := Nat

structure Board where
  rank : Lock → Nat
  owner : Lock → Option Task
  waiting : Task → Option Lock

def Allowed (b : Board) (t : Task) (requested : Lock) :=
  ∀ held, b.owner held = some t → b.rank held < b.rank requested

def Balanced (b : Board) :=
  ∀ t requested, b.waiting t = some requested → Allowed b t requested

def Wait (b : Board) (t : Task) (l : Lock) :=
  { b with waiting := fun u => if u = t then some l else b.waiting u }

theorem request (b : Board) (ok : Balanced b) (t : Task) (l : Lock)
    (safe : Allowed b t l) : Balanced (Wait b t l) := by
  intro u x h
  by_cases e : u = t
  · simp [Wait,e] at h
    subst u x
    exact safe
  · exact ok u x (by simpa [Wait,e] using h)

/-- A successful acquisition clears the request and records the new owner. -/
def Grant (b : Board) (t : Task) (l : Lock) :=
  { b with waiting := fun u => if u = t then none else b.waiting u
           owner := fun k => if k = l then some t else b.owner k }

theorem grant (b : Board) (ok : Balanced b) (t : Task) (l : Lock)
    (_free : b.owner l = none) (_requested : b.waiting t = some l) :
    Balanced (Grant b t l) := by
  intro u x h held hh
  by_cases e : u = t
  · simp [Grant,e] at h
  have wh : b.waiting u = some x := by simpa [Grant,e] using h
  by_cases same : held = l
  · simp [Grant,same,Ne.symm e] at hh
  exact ok u x wh held (by simpa [Grant,same] using hh)

def Release (b : Board) (l : Lock) :=
  { b with owner := fun k => if k = l then none else b.owner k }

theorem release (b : Board) (ok : Balanced b) (l : Lock) :
    Balanced (Release b l) := by
  intro u x h held hh
  by_cases same : held = l
  · simp [Release,same] at hh
  exact ok u x h held (by simpa [Release,same] using hh)

/-- An edge from a held lock to one its owner is waiting for. -/
def Edge (b : Board) (a z : Lock) :=
  ∃ t, b.owner a = some t ∧ b.waiting t = some z

inductive Path (b : Board) : Lock → Lock → Prop where
  | edge {a z} : Edge b a z → Path b a z
  | more {a m z} : Path b a m → Edge b m z → Path b a z

theorem climbs {b : Board} (ok : Balanced b) {a z} (path : Path b a z) :
    b.rank a < b.rank z := by
  induction path with
  | edge h =>
    obtain ⟨t,o,w⟩ := h
    exact ok _ _ w _ o
  | more _ h ih =>
    obtain ⟨t,o,w⟩ := h
    exact Nat.lt_trans ih (ok _ _ w _ o)

theorem noCycle {b : Board} (ok : Balanced b) (l : Lock) : ¬ Path b l l :=
  fun p => Nat.lt_irrefl _ (climbs ok p)

/-- If equal ranks were allowed, two distinct mutexes at rank 7 suffice. -/
def tie : Board :=
  ⟨fun _ => 7, fun i => some i, fun t => some (if t = 0 then 1 else 0)⟩

theorem equalRanksFail :
    (∀ t wanted, tie.waiting t = some wanted →
      ∀ held, tie.owner held = some t → tie.rank held ≤ tie.rank wanted) ∧
    Path tie 0 0 ∧ ¬ Balanced tie := by
  have p : Path tie 0 0 := .more (.edge (z := 1) ⟨0,rfl,rfl⟩) ⟨1,rfl,rfl⟩
  exact ⟨fun _ _ _ _ _ => Nat.le_refl _,p,fun ok => noCycle ok 0 p⟩
end Companies.Order
