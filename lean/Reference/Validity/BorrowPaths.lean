import Reference.Validity.BorrowCall

/-! Two requests of a single well-formed entry first differ at a
tuple field or at opposing sides. In particular, two different top
arms cannot be an artifact of one path stopping early. -/
namespace Reference.Validity.BorrowPaths
open BorrowParts BorrowSearch BorrowGroup MergedPlace

-- spec: perm.merged perm.tuple.parts
def Diverge (x y : Path) := DisjointPaths x y ∨ Opposite x y

-- spec: perm.merged perm.tuple.parts
def Separate (ps : List Part) := ps.Pairwise (fun x y => Diverge x.1 y.1)

-- spec: perm.merged perm.tuple.parts
theorem children (e : Edge) (ok : Separate ps) : Separate (under e ps) := by
  rw [Separate,under,List.pairwise_map]
  apply List.Pairwise.imp _ ok
  intro a b h
  exact Or.imp DisjointPaths.descend Opposite.descend h

-- spec: perm.tuple.parts
theorem field (h : p ∈ fields i xs) : ∃ j ys, p.1 = Edge.slot j :: ys ∧ i ≤ j := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_append.mp h with first | later
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp first
      exact ⟨_,_,rfl,Nat.le_refl _⟩
    · obtain ⟨j,ys,eq,le⟩ := ih later
      exact ⟨j,ys,eq,Nat.le_trans (Nat.le_succ _) le⟩

-- spec: perm.tuple.parts
theorem distinct_fields (ok : ∀ ps ∈ xs, Separate ps) (i : Nat) : Separate (fields i xs) := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    apply List.pairwise_append.mpr
    refine ⟨children _ (ok x List.mem_cons_self),
      ih (fun p m => ok p (List.mem_cons_of_mem _ m)) _,?_⟩
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,ys,eq,le⟩ := field hb
    left
    rw [eq]
    exact .fields (Nat.ne_of_lt le)

-- spec: perm.merged perm.tuple.parts
theorem distinct (ok : Expands k t ps) : Separate ps := by
  induction ok with
  | leaf => exact .cons (by simp) .nil
  | empty => exact .nil
  | tuple _ ih =>
    rw [← numbered]
    apply distinct_fields
    intro ps m
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
    exact ih p h
  | shared _ _ _ l r =>
    apply distinct_fields
    intro ps m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact l
    · exact r
  | exclusive _ _ _ l r =>
    apply List.pairwise_append.mpr
    refine ⟨children _ l,children _ r,?_⟩
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact .inr (.split (by decide))

-- spec: perm.merged perm.tuple.parts
theorem disjoint_arm (h : DisjointPaths p q) : arm p = arm q := by
  induction h with
  | fields => rfl
  | @descend _ _ e _ ih => cases e <;> simp [arm,ih]

-- spec: perm.merged perm.tuple.parts
theorem different_paths (h : Diverge p q) : p ≠ q := by
  rintro rfl
  rcases h with h | h
  · exact overlaps p [] (by simpa using h)
  · have impossible : ∀ r, across r r = false := by
      intro r
      induction r with
      | nil => rfl
      | cons e xs ih => simp [across,ih]
    exact Bool.false_ne_true ((impossible p).symm.trans ((different ..).mpr h))

-- spec: perm.merged perm.tuple.parts
def Distinct (ns : List Need) :=
  ns.Pairwise fun x y => x.entry ≠ y.entry ∨ Diverge x.path y.path

-- spec: perm.merged perm.tuple.parts
theorem entry (i : Nat) (k : UnitOperand.Borrow) (t : PermissionType.Ty) :
    Distinct (requests i k t) := by
  rw [Distinct,requests,List.pairwise_map]
  exact List.Pairwise.imp (fun h => .inr h) (distinct (visits ..))

-- spec: perm.merged perm.tuple.parts
abbrev Header := UnitOperand.Borrow × PermissionType.Ty

-- spec: perm.merged perm.tuple.parts
def block (i : Nat) : List Header → List Need
  | [] => []
  | (k,t) :: xs => requests i k t ++ block (i+1) xs

-- spec: perm.merged perm.tuple.parts
theorem block_order (i : Nat) (xs : List Header) :
    Distinct (block i xs) ∧ (∀ n ∈ block i xs, i ≤ n.entry) := by
  induction xs generalizing i with
  | nil => exact ⟨.nil,by simp [block]⟩
  | cons x xs ih =>
    obtain ⟨k,t⟩ := x
    obtain ⟨d,later⟩ := ih (i+1)
    rw [block]
    constructor
    · apply List.pairwise_append.mpr
      refine ⟨entry ..,d,?_⟩
      intro a ha b hb
      left
      rw [((one_entry i k t).2 _ ha).1]
      exact Nat.ne_of_lt (later b hb)
    · intro n m
      rcases List.mem_append.mp m with a | b
      · rw [((one_entry i k t).2 _ a).1]; exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (later n b)

end Reference.Validity.BorrowPaths
