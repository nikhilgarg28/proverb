import Reference.Validity.RestTypes

/-! The halves of a mutable slice are views at consecutive offsets of the same backing. Lists below are mathematical observations of those locations. Joining the permission returns the original address and length. -/
namespace Reference.Validity.RestSlice
open RestFrame RestLaw RestTypes

variable {A : Type}

-- spec: fn.accessor.restore
def left (a : Address) (n : Nat) : Address := {a with extent := n}

-- spec: fn.accessor.restore
def right (a : Address) (n : Nat) : Address :=
  {a with offset := a.offset + n, extent := a.extent - n}

-- spec: fn.accessor.restore
def parts (a : Address) (n : Nat) (l r : List A) : Store (List A) :=
  [(left a n,l),(right a n,r)]

-- spec: fn.accessor.restore
def observe (xs : Store (List A)) : List A := xs.flatMap Prod.snd

-- spec: fn.accessor.restore
theorem contents (a : Address) (n : Nat) (l r : List A) :
    observe (parts a n l r) = l ++ r := by simp [observe,parts]

-- spec: fn.accessor.restore
def sizes (A : Type) (a : Address) (n : Nat) : Types (List A) :=
  require fun
    | [l,r] => decide (l.length = n ∧ r.length = a.extent - n)
    | _ => false

-- spec: fn.accessor.restore
def parent (A : Type) (a : Address) (n : Nat) : Parent (List A) :=
  ⟨a.origin,
   fun xs => (observe xs).length = a.extent,
   fun xs => xs.map Prod.fst = [left a n,right a n],
   fun xs => (observe xs).take n = (xs[0]?.map Prod.snd).getD []⟩

-- spec: fn.accessor.restore
def split (a : Address) (n : Nat) (old : List A) : Cut (List A) :=
  ⟨[mutablePart (left a n) (old.take n), mutablePart (right a n) (old.drop n)],
    [parent A a n]⟩

-- spec: fn.accessor.restore
theorem allowed (a : Address) (n : Nat) (old : List A) (xs : Store (List A)) :
    Allowed (sizes A a n) (split a n old) xs ↔
      ∃ l r, xs = parts a n l r ∧ l.length = n ∧ r.length = a.extent - n := by
  constructor
  · rintro ⟨h,t⟩
    obtain ⟨l,r,rfl⟩ := two h
    exact ⟨l,r,rfl,of_decide_eq_true t⟩
  · rintro ⟨l,r,rfl,h⟩
    exact ⟨.write rfl (.write rfl .nil),decide_eq_true h⟩

-- spec: fn.accessor.restore
theorem safe (a : Address) (n : Nat) (old : List A) (valid : n ≤ a.extent) :
    Safe (sizes A a n) (split a n old) := by
  intro xs mutation p m
  obtain ⟨l,r,rfl,hl,hr⟩ := (allowed ..).mp mutation
  obtain rfl : p = parent A a n := List.mem_singleton.mp m
  refine ⟨?_,rfl,?_⟩
  · change (observe _).length = _
    rw [contents,List.length_append,hl,hr,Nat.add_sub_of_le valid]
  · change (observe (parts a n l r)).take n = l
    rw [contents,← hl,List.take_left]

-- spec: fn.accessor.restore
theorem original (a : Address) (n : Nat) (old : List A)
    (size : old.length = a.extent) (valid : n ≤ a.extent) :
    Allowed (sizes A a n) (split a n old) (initial (split a n old).parts) ∧
    observe (initial (split a n old).parts) = old := by
  refine ⟨(allowed ..).mpr ⟨old.take n,old.drop n,rfl,?_,?_⟩,?_⟩
  · rw [List.length_take,size,Nat.min_eq_left valid]
  · rw [List.length_drop,size]
  · change observe (parts a n (old.take n) (old.drop n)) = old
    rw [contents,List.take_append_drop]

-- spec: fn.accessor.restore
theorem adjacent (a : Address) (n : Nat) (valid : n ≤ a.extent) :
    (left a n).origin = a.origin ∧ (right a n).origin = a.origin ∧
    (left a n).offset + (left a n).extent = (right a n).offset ∧
    (right a n).offset + (right a n).extent = a.offset + a.extent := by
  exact ⟨rfl,rfl,rfl,by simp only [right,Nat.add_assoc,Nat.add_sub_of_le valid]⟩

end Reference.Validity.RestSlice
