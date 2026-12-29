import Reference.Validity.DetermineTree

/-! Ordinary operands and the sparse # list are already matched to
declaration positions. Entries on the output side are templates. An
expected result and the search context have no role in collecting
candidates. A declared default includes any earlier substitutions. -/
namespace Reference.Validity.DetermineInputs
open DetermineTree

-- spec: fn.contract.determined
inductive Need where
  | passed (typed : Input)
  | omitted (declared : Term Key)

-- spec: fn.contract.determined fn.contract.determined.gives
def shape : Need → Term Key
  | .passed t => map Prod.fst t
  | .omitted t => t

-- spec: fn.contract.determined fn.contract.determined.gives
structure Call where
  ordinary : List Input
  needs : List Need
  gives : List (Term Key)
  written : Key → Option Nat
  fallback : Key → Option Nat

-- spec: fn.contract.determined
def explicitTypes (xs : List Need) : List Input :=
  xs.filterMap fun
    | .passed a => some a
    | .omitted _ => none

-- spec: fn.contract.determined
theorem passed (xs : List Need) (t : Input) :
    t ∈ explicitTypes xs ↔ .passed t ∈ xs := by
  rw [explicitTypes,List.mem_filterMap]
  constructor
  · rintro ⟨(_|_),m,e⟩ <;> cases e; exact m
  · exact fun m => ⟨_,m,rfl⟩

-- spec: fn.contract.determined
def ordinary (c : Call) (p : Key) := c.ordinary.flatMap (read p)
-- spec: fn.contract.determined
def fromHash (c : Call) (p : Key) := (explicitTypes c.needs).flatMap (read p)

-- spec: fn.contract.determined
def Determined (c : Call) (p : Key) :=
  ∃ t ∈ c.ordinary, Visible p (map Prod.fst t)

-- spec: fn.contract.determined
def Explicit (c : Call) (p : Key) := ¬ Determined c p

-- spec: fn.contract.determined
theorem arguments (c : Call) (p : Key) (v : Nat) :
    v ∈ ordinary c p ↔ ∃ t ∈ c.ordinary, Shows p v t := by
  simp only [ordinary,List.mem_flatMap,shown]

-- spec: fn.contract.determined
theorem entries (c : Call) (p : Key) (v : Nat) :
    v ∈ fromHash c p ↔ ∃ t, Need.passed t ∈ c.needs ∧ Shows p v t := by
  simp only [fromHash,List.mem_flatMap,passed,shown]

-- spec: fn.contract.determined
theorem classified (c : Call) (p : Key) :
    Determined c p ↔ ∃ v, v ∈ ordinary c p := by
  simp only [Determined,visible,arguments]
  constructor
  · rintro ⟨t,m,v,h⟩; exact ⟨v,t,m,h⟩
  · rintro ⟨v,t,m,h⟩; exact ⟨t,m,v,h⟩

-- spec: fn.contract.determined
theorem explicit_iff (c : Call) (p : Key) : Explicit c p ↔ ordinary c p = [] := by
  rw [Explicit,classified]
  cases ordinary c p with
  | nil => simp
  | cons v xs => exact iff_of_false (fun h => h ⟨v,.head _⟩) (by simp)

-- spec: fn.contract.determined
def slot (c : Call) (p : Key) : PermissionInput.Slot Nat :=
  ⟨c.written p,ordinary c p ++ fromHash c p,c.fallback p⟩

-- spec: fn.contract.determined
theorem explicit_slot (c : Call) (p : Key) (h : Explicit c p) :
    slot c p = ⟨c.written p,fromHash c p,c.fallback p⟩ := by
  simp only [slot,(explicit_iff ..).mp h,List.nil_append]

-- spec: fn.contract.determined
theorem fixed (c : Call) (p : Key) (h : Determined c p) :
    ∃ v, ∀ xs, PermissionInput.Sources (slot c p) xs → v ∈ xs := by
  obtain ⟨v,m⟩ := (classified ..).mp h
  exact ⟨v,fun _ xs => (PermissionInput.all_passed xs).1 v (List.mem_append.mpr (.inl m))⟩

-- spec: fn.contract.determined fn.contract.determined.gives
def relevant (c : Call) : List Key :=
  (c.needs.map shape ++ c.gives).flatMap params

-- spec: fn.contract.determined fn.contract.determined.gives
theorem occurrence (c : Call) (p : Key) :
    p ∈ relevant c ↔ (∃ x ∈ c.needs, p ∈ params (shape x)) ∨
      (∃ y ∈ c.gives, p ∈ params y) := by
  simp only [relevant,List.flatMap_append,List.mem_append,List.mem_flatMap,List.mem_map]
  constructor
  · rintro (⟨_,⟨x,m,rfl⟩,h⟩|g)
    · exact .inl ⟨x,m,h⟩
    · exact .inr g
  · rintro (⟨x,m,h⟩|g)
    · exact .inl ⟨_,⟨x,m,rfl⟩,h⟩
    · exact .inr g

end Reference.Validity.DetermineInputs
