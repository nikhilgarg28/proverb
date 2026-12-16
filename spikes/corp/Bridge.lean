import Machine
import Proverb.Dyn

/- Relate successful ordinary operations on our u32 blocks to the
   reference interpreter. Dyn has no atomic operations or scheduler.
   This direction is intentionally one-way. -/
namespace Bridge
open Native Proverb

def scalar (v : Word) : Val := .int (Int.ofNat v.toNat)
def encode : Option Cell → Option Val
  | none => none
  | some .vacant => some .empty
  | some (.value _ v) => some (scalar v)

def Matches (m : Memory) (s : MState) :=
  s.heap.size = m.next ∧
  ∀ i : Ptr, i.block < m.next → s.heap[i.block]? = some (encode (m.get i))

theorem start : Matches initial {} := ⟨rfl, fun _ h => by simp [initial] at h⟩

variable {m : Memory} {s : MState} {p : Ptr} {c : Cell}

theorem live (h : m.get p = some c) : p.block < m.next := by
  by_cases e : m.next ≤ p.block
  · rw [m.fresh p e] at h; cases h
  · omega

theorem update (r : Matches m s) (h : m.get p = some c) (d : Option Cell) :
    Matches (m.put p d) {s with heap := s.heap.set! p.block (encode d)} := by
  have b := live h
  have sz := r.1
  have hi : p.block < s.heap.size := by omega
  have le : max m.next (p.block + 1) = m.next := by omega
  constructor
  · simp [Array.set!,sz,Memory.put,le]
  · intro i lt
    change i.block < max m.next (p.block + 1) at lt
    rw [le] at lt
    by_cases eq : i = p
    · subst i; simp [Array.set!,hi,Memory.put]
    · have ne : p.block ≠ i.block := by
        intro e; apply eq; cases p; cases i; simp_all
      simp [Array.set!,ne,Memory.put,eq,r.2 i lt]

theorem allocation (r : Matches m s) :
    ∃ t, Native.exec m .alloc = some (⟨m.next⟩,m.put ⟨m.next⟩ (some .vacant)) ∧
      callTrusted "alloc" [] s = .ok (.ptr m.next,t) ∧
      Matches (m.put ⟨m.next⟩ (some .vacant)) t := by
  refine ⟨{s with heap := s.heap.push (some .empty)},rfl,?_,?_,?_⟩
  · simp [callTrusted,r.1]; rfl
  · simp [Memory.put,r.1]
  · rintro ⟨i⟩ lt
    simp [Memory.put] at lt
    by_cases e : i = m.next
    · subst i; simp [Memory.put,← r.1,encode]
    · have old := r.2 ⟨i⟩ (by change i < m.next; omega)
      simpa [Memory.put,Array.getElem?_push,r.1,e] using old

theorem read (r : Matches m s) {v : Word} (h : m.get p = some (.value .plain v)) :
    Native.exec m (.load p .plain) = some (v,m) ∧
      callTrusted "read" [.ptr p.block] s = .ok (scalar v,s) := by
  have hit := r.2 p (live h)
  rw [h] at hit
  exact ⟨by simp [Native.exec,h],by simp [callTrusted,hit,encode,scalar,Val.isEmpty]; rfl⟩

theorem write (r : Matches m s) (h : m.get p = some c) (v : Word) :
    ∃ t, callTrusted "init" [.ptr p.block,scalar v] s = .ok (.unit,t) ∧
      Matches (m.put p (some (.value .plain v))) t := by
  have hit := r.2 p (live h)
  rw [h] at hit
  refine ⟨_,?_,update r h _⟩
  cases c <;> simp [callTrusted,hit,encode] <;> rfl

theorem init (r : Matches m s) (h : m.get p = some .vacant) (v : Word) :
    Native.exec m (.init p .plain v) = some ((),m.put p (some (.value .plain v))) ∧
    ∃ t, callTrusted "init" [.ptr p.block,scalar v] s = .ok (.unit,t) ∧
      Matches (m.put p (some (.value .plain v))) t :=
  ⟨by simp [Native.exec,h],write r h v⟩

/-- Dyn's actual init opcode physically overwrites any live cell. Here it
    describes only the bit-level store of a Copy word. This is no claim
    that the source contract for init permits overwriting ownership. -/
theorem store (r : Matches m s) {old : Word} (h : m.get p = some (.value .plain old))
    (v : Word) :
    Native.exec m (.store p .plain v) = some ((),m.put p (some (.value .plain v))) ∧
    ∃ t, callTrusted "init" [.ptr p.block,scalar v] s = .ok (.unit,t) ∧
      Matches (m.put p (some (.value .plain v))) t :=
  ⟨by simp [Native.exec,h],write r h v⟩

theorem take (r : Matches m s) {v : Word} (h : m.get p = some (.value .plain v)) :
    Native.exec m (.take p .plain) = some (v,m.put p (some .vacant)) ∧
    ∃ t, callTrusted "take" [.ptr p.block] s = .ok (scalar v,t) ∧
      Matches (m.put p (some .vacant)) t := by
  have hit := r.2 p (live h)
  rw [h] at hit
  refine ⟨by simp [Native.exec,h],_,?_,update r h _⟩
  simp [callTrusted,hit,encode,scalar,Val.isEmpty]; rfl

theorem free (r : Matches m s) (h : m.get p = some .vacant) :
    Native.exec m (.free p) = some ((),m.put p none) ∧
    ∃ t, callTrusted "free" [.ptr p.block] s = .ok (.unit,t) ∧
      Matches (m.put p none) t := by
  have hit := r.2 p (live h)
  rw [h] at hit
  refine ⟨by simp [Native.exec,h],_,?_,update r h _⟩
  simp [callTrusted,hit,encode]; rfl
end Bridge
