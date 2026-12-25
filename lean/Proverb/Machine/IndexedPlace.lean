/- Indexed access to a run. The selected permission and the rest of the
   run may themselves carry shares in arbitrary other Corps. -/
import Proverb.Machine.Place

namespace Proverb.Machine.IndexedPlace
open Charter

variable {S : Setting} {c : Nat} {t : S.Vs.Ty} {n : Nat}
    {addr : Fin n → Loc} {A : Type} {P : Fin n → Type}
    (cell : ∀ i, TypedPlaceMut S c t (addr i) A (P i))

abbrev Run (P : Fin n → Type) := ∀ i, P i

def stakes (p : Run P) (d : Nat) : S.F.S d :=
  big (List.finRange n) fun j => (cell j).read.stakes (p j) d

def set (i : Fin n) (p : Run P) (x : A) : Run P :=
  fun j => if h : i = j then h ▸ (cell i).set (p i) x else p j

@[simp] theorem here (i : Fin n) (p : Run P) (x : A) :
    set cell i p x i = (cell i).set (p i) x := by simp [set]

theorem other {i j : Fin n} (ne : j ≠ i) (p : Run P) (x : A) :
    set cell i p x j = p j := by simp [set, Ne.symm ne]

def rest (i : Fin n) (p : Run P) (d : Nat) : S.F.S d :=
  big ((List.finRange n).erase i) fun j => (cell j).read.stakes (p j) d

theorem decompose (i : Fin n) (p : Run P) (d : Nat) :
    stakes cell p d = join ((cell i).read.stakes (p i) d) (rest cell i p d) :=
  big_erase _ _ i (by simp) (List.nodup_finRange n)

theorem unchanged (i : Fin n) (p : Run P) (x : A) (d : Nat) :
    rest cell i (set cell i p x) d = rest cell i p d := by
  apply big_congr
  intro j hj
  have ne : j ≠ i := by
    intro e
    subst j
    exact List.Nodup.not_mem_erase (List.nodup_finRange n) hj
  rw [other cell ne]

/-- The element's own read and write obligations suffice for the entire run.
    Bounds are supplied by Fin and readiness is required only at the focus. -/
def focus (i : Fin n) : TypedPlaceMut S c t (addr i) A (Run P) where
  read := {
    stakes := stakes cell
    ready := fun p => (cell i).read.ready (p i)
    value := fun p h => (cell i).read.value (p i) h
    load_ok := by
      intro p h m r wf books
      rw [decompose cell i, assoc] at books
      exact (cell i).read.load_ok _ h m _ wf books }
  repr := (cell i).repr
  typed := (cell i).typed
  set := set cell i
  ready p x := by
    simp only [here]
    exact (cell i).ready _ _
  result p x := by
    have v : ∀ h, (cell i).read.value (set cell i p x i) h = (cell i).repr x := by
      rw [here]
      exact fun _ => (cell i).result _ _
    exact v _
  frame p x d ne := by
    change stakes cell (set cell i p x) d = stakes cell p d
    rw [decompose cell i, decompose cell i p, unchanged, here, (cell i).frame _ _ d ne]
  write p x h := by
    change writes S c t (stakes cell p c) (addr i) ((cell i).repr x) (stakes cell (set cell i p x) c)
    intro m r wf books
    rw [decompose cell i, assoc] at books
    obtain ⟨live,old,room,post⟩ := (cell i).write _ x h m _ wf books
    refine ⟨live,old,room,?_⟩
    intro y m' step
    rw [decompose cell i, assoc, unchanged, here]
    exact post y m' step

/-- A write through i also preserves the actual observation at every
    other ready index j, even if the two byte offsets coincide. -/
theorem write_neighbor {i j : Fin n} (ne : j ≠ i) {w : World S} (hw : Inv S w)
    (p : Run P) (x : A) (hi : (cell i).read.ready (p i)) (hj : (cell j).read.ready (p j))
    (o : Holding S.F)
    (own : w.own = join (stakes cell p) (join (S.gst (S.Vs.ghost ((cell i).repr x))) o)) :
    ∃ m, Replace w.mem t (addr i) ((cell i).repr x) ((cell i).read.value (p i) hi) m ∧
      observe m t (addr i) = some ((cell i).repr x) ∧
      observe m t (addr j) = some ((cell j).read.value (p j) hj) := by
  obtain ⟨⟨m,step⟩,post⟩ := via_write_typed hw (focus cell i) p x hi o own
  obtain ⟨_,inv,back⟩ := post _ m step
  refine ⟨m,step,back,?_⟩
  have ready : (cell j).read.ready (set cell i p x j) := by rw [other cell ne]; exact hj
  have read := via_read inv (focus cell j).read (s := set cell i p x) ready
    (o := join (S.gst (S.Vs.ghost ((cell i).read.value (p i) hi))) o) rfl
  change observe m t (addr j) = some ((cell j).read.value (set cell i p x j) ready) at read
  simpa only [other cell ne] using read

end Proverb.Machine.IndexedPlace
