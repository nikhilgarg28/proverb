import Reference.Validity.ClosureInference
import Reference.Validity.ModeAdapter
import Reference.Validity.ClosureParameter

/-! RFC 0049 fixes two different associated names for a library callback.
Each projection independently uses its bound or its own subsequence of
the written closure entries. Ordinary type and kind checks precede use
of the resulting pair as a library trait implementation. -/
namespace Reference.Validity.ClosureMapper
open ClosureRoute ClosureInference
open UnitOperand (Need)
open ModePair (Pair)

-- spec: fn.closure.needs.type gen.trait.perm.modes
def slots (bounds : ModePair.Slots) : List Slot :=
  [⟨0,.read,bounds.needs⟩,⟨1,.write,bounds.needsMut⟩]

-- spec: fn.closure.needs.type
def Borrowed (xs : List Need) := ∀ q ∈ xs, q.mode ≠ .take

-- spec: fn.closure.needs.type gen.trait.perm.modes
theorem unique (b : ModePair.Slots) (xs : List Need) :
    Unique (slots b) xs ↔ Borrowed xs := by
  constructor
  · intro ok q m e
    obtain ⟨s,h⟩ := ok q m
    rw [e] at h; cases h
  · intro ok q m
    have ne := ok _ m
    cases h : q.mode with
    | read => exact ⟨⟨0,.read,b.needs⟩,rfl⟩
    | write => exact ⟨⟨1,.write,b.needsMut⟩,rfl⟩
    | take => exact (ne h).elim

-- spec: fn.closure.needs.type gen.trait.perm.modes
theorem projects (f : ClosureFixed.Facts) (b : ModePair.Slots) (xs : List Need)
    (ds : List Definition) :
    (pipeline f (slots b)).check xs = .ok ds ↔
    Borrowed xs ∧ Agrees ds ∧ ∃ r w, ds = [r,w] ∧
      Defines f ⟨⟨0,.read,b.needs⟩,select .read xs⟩ r ∧
      Defines f ⟨⟨1,.write,b.needsMut⟩,select .write xs⟩ w := by
  rw [Stage.accepts]
  change (∃ gs, Valid (slots b) xs gs ∧ Solves f gs ds) ↔ _
  simp only [Valid,unique,← grouped,Solves]
  constructor
  · rintro ⟨_,⟨ok,rfl⟩,aligned,agree⟩
    cases aligned with
    | cons l tail =>
      cases tail with
      | cons r last => cases last; exact ⟨ok,agree,_,_,rfl,l,r⟩
  · rintro ⟨ok,agree,r,w,rfl,left,right⟩
    exact ⟨_,⟨ok,rfl⟩,.cons left (.cons right .nil),agree⟩

-- spec: fn.closure.needs.type gen.trait.perm.modes
def pair (xs : List Need) : Pair := ⟨pack (select .read xs),pack (select .write xs)⟩

-- spec: fn.closure.needs.type gen.trait.perm.modes
def result (m : Pair) : List Definition := [⟨0,m.read,none⟩,⟨1,m.write,none⟩]

-- spec: fn.closure.needs.type gen.trait.perm.modes
theorem two (f : ClosureFixed.Facts) (xs : List Need) :
    (pipeline f (slots ⟨none,none⟩)).check xs = .ok (result (pair xs)) ↔
      Borrowed xs := by
  rw [projects]
  refine ⟨And.left,fun h => ⟨h,?_,_,_,rfl,.inferred ((packed ..).mp rfl),
    .inferred ((packed ..).mp rfl)⟩⟩
  intro x a y b e
  simp only [result,List.mem_cons,List.not_mem_nil,or_false] at a b
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> first | rfl | cases e

-- spec: fn.closure.needs.type gen.trait.perm.modes
theorem stored (f : ClosureFixed.Facts) (xs : List Need) (source : Pair)
    (h : Borrowed xs) :
    (pipeline f (slots ⟨none,none⟩)).check xs = .ok (result (pair xs)) ∧
    ModeLibrary.check (ModeAdapter.combine source (pair xs)) .iterator
      ⟨some ModeLibrary.bounds,some ModeLibrary.bounds,[ModeLibrary.entries]⟩ =
      .ok [[(.shared,.tuple [source.read,pack (select .read xs)]),
        (.exclusive,.merged source.write (pack (select .write xs)))]] :=
  ⟨(two ..).mpr h,ModeAdapter.iterator ..⟩

-- spec: fn.closure.needs.type gen.trait.perm.modes fn.closure.needs.lent
theorem either_use (f : ClosureFixed.Facts) (a : Nat) (xs : List Need) :
    (∃ ls, ClosureParameter.check ⟨a,.closure [],xs⟩ = .ok ls) ↔
      (pipeline f (slots ⟨none,none⟩)).check xs = .ok (result (pair xs)) := by
  rw [two,ClosureParameter.check]
  constructor
  · rintro ⟨ls,h⟩ q m take
    rw [ClosureParameter.refuses m take a 0] at h; cases h
  · intro ok
    suffices ∀ i, ∃ ls, ClosureParameter.extract a i xs = .ok ls from this 0
    induction xs with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons q xs ih =>
      intro i
      have ne := ok _ List.mem_cons_self
      obtain ⟨ys,tail⟩ := ih (fun _ m => ok _ (List.mem_cons_of_mem _ m)) (i+1)
      rcases q with ⟨t,_|_|_⟩
      · rw [ClosureParameter.extract,tail]; exact ⟨_,rfl⟩
      · rw [ClosureParameter.extract,tail]; exact ⟨_,rfl⟩
      · exact (ne rfl).elim

end Reference.Validity.ClosureMapper
