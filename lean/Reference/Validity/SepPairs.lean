import Reference.Validity.SepSchedule

/-! Representatives of the pair orders. Preserve repeated uses
at their respective positions. A call relates every earlier use
to every later one. A new hold relates to every active hold. -/
namespace Reference.Validity.SepPairs
open SepPair

-- spec: core.check.apart core.check.hold
def against (x : Use) (xs : List Use) := xs.map (x,·)

-- spec: core.check.apart core.check.call
def pairs : List Use → List Pair
  | [] => []
  | x :: xs => against x xs ++ pairs xs

-- spec: core.check.apart core.check.hold
theorem positions (x : Use) (xs : List Use) (i : Nat) :
    (against x xs)[i]? = xs[i]?.map (x,·) :=
  List.getElem?_map

-- spec: core.check.apart core.check.call
theorem located (x y : Use) (xs : List Use) :
    (x,y) ∈ pairs xs ↔
      ∃ pre mid post : List Use, xs = pre ++ x :: (mid ++ y :: post) := by
  induction xs with
  | nil => simp [pairs]
  | cons z zs ih =>
    rw [pairs,List.mem_append,ih]
    constructor
    · rintro (m | ⟨pre,mid,post,rfl⟩)
      · obtain ⟨_,a,h⟩ := List.mem_map.mp m
        cases h
        obtain ⟨_,_,rfl⟩ := List.append_of_mem a
        exact ⟨[],_,_,rfl⟩
      · exact ⟨z :: pre,mid,post,rfl⟩
    · rintro ⟨pre,mid,post,h⟩
      cases pre with
      | nil =>
        cases h
        exact .inl (List.mem_map.mpr ⟨_,List.mem_append_right _ (.head _),rfl⟩)
      | cons w ws =>
        cases h
        exact .inr ⟨_,_,_,rfl⟩

-- spec: core.check.apart core.check.hold
theorem holds (R : Use → Use → Prop) (x : Use) (xs : List Use) :
    (∀ p ∈ against x xs, R p.1 p.2) ↔ ∀ y ∈ xs, R x y := by
  simp [against]

-- spec: core.check.apart core.check.call
theorem coverage (R : Use → Use → Prop) (xs : List Use) :
    (∀ p ∈ pairs xs, R p.1 p.2) ↔ xs.Pairwise R := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [pairs,List.forall_mem_append,holds,ih,List.pairwise_cons]

-- spec: core.check.apart core.check.call
theorem count (xs : List Use) :
    2 * (pairs xs).length = xs.length * (xs.length - 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs,List.length_append,against,List.length_map,List.length_cons,
      Nat.add_sub_cancel,Nat.left_distrib,ih,Nat.add_mul,Nat.one_mul]
    cases xs <;> simp [Nat.mul_add,Nat.add_mul] <;> omega

end Reference.Validity.SepPairs
