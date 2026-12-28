import Reference.Validity.RestSlice

/-! A memory observation uses absolute addresses in the final store. Re-establishing a parent view never writes, allocates or switches to an equal copy. -/
namespace Reference.Validity.RestBacking
open RestFrame RestLaw RestSlice RestRelease

variable {A : Type}

-- spec: fn.accessor.restore core.check.release
abbrev Memory (A : Type) := Nat → List Nat → Nat → Option A

-- spec: fn.accessor.restore core.check.release
def At (h : Memory A) (a : Address) (xs : List A) :=
  xs.length = a.extent ∧ ∀ i < xs.length, h a.origin a.path (a.offset + i) = xs[i]?

-- spec: fn.accessor.restore core.check.release
theorem join (h : Memory A) (a : Address) (n : Nat) (valid : n ≤ a.extent)
    (l r : List A) (hl : At h (left a n) l) (hr : At h (right a n) r) :
    At h a (l ++ r) := by
  have le : l.length = n := hl.1
  have re : r.length = a.extent - n := hr.1
  refine ⟨by rw [List.length_append,le,re,Nat.add_sub_of_le valid],?_⟩
  intro i hi
  rw [List.length_append] at hi
  by_cases lt : i < l.length
  · rw [List.getElem?_append_left lt]
    exact hl.2 i lt
  · have ge := Nat.le_of_not_lt lt
    rw [List.getElem?_append_right ge]
    have eq : a.offset + i = a.offset + n + (i - l.length) := by omega
    rw [eq]
    exact hr.2 _ (by omega)

-- spec: fn.accessor.restore core.check.release
theorem release (h : Memory A) (a : Address) (n : Nat) (old l r : List A)
    (valid : n ≤ a.extent) (hl : At h (left a n) l) (hr : At h (right a n) r) :
    (stage (sizes A a n) (split a n old)).check
      ⟨.parent,[],[(left a n,some l),(right a n,some r)]⟩ = .ok (parts a n l r) ∧
    Restored (parent A a n) (parts a n l r) ∧ At h a (observe (parts a n l r)) := by
  have ok := (allowed a n old (parts a n l r)).mpr ⟨l,r,rfl,hl.1,hr.1⟩
  exact ⟨arbitrary_write _ _ ok,safe a n old valid _ ok _ List.mem_cons_self,
    by rw [contents]; exact join h a n valid l r hl hr⟩

-- spec: fn.accessor.restore core.check.release
theorem wrong_size (a : Address) (n : Nat) (old l r : List A)
    (bad : ¬(l.length = n ∧ r.length = a.extent - n)) :
    (stage (sizes A a n) (split a n old)).check
      ⟨.parent,[],[(left a n,some l),(right a n,some r)]⟩ = .error (.inr ()) := by
  rw [Stage.errors]
  refine ⟨parts a n l r,⟨_,⟨rfl,rfl,rfl⟩,.write rfl (.write rfl .nil),rfl⟩,?_⟩
  rintro ⟨_,t,_⟩
  exact bad (of_decide_eq_true t)

-- spec: fn.accessor.restore core.check.release
theorem empty_left (h : Memory A) (a : Address) (xs : List A) (atHome : At h a xs) :
    At h (left a 0) [] ∧ At h (right a 0) xs :=
  ⟨⟨rfl,by simp⟩,atHome⟩

-- spec: fn.accessor.restore core.check.release
theorem empty_right (h : Memory A) (a : Address) (xs : List A) (atHome : At h a xs) :
    At h (left a a.extent) xs ∧ At h (right a a.extent) [] :=
  ⟨atHome,⟨by simp [right],by simp⟩⟩

end Reference.Validity.RestBacking
