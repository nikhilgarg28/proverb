import Reference.Validity.BorrowFields

/-! The leaf environment contains the guarantees of each normalized
permission type. An abstract associated need has a Fungible bound but
no guarantee that it is sized. Emptiness of a request and sizedness
of the type are independent. -/
namespace Reference.Validity.MergedKind
open PermissionType

-- spec: perm.merged gen.trait.perm.modes
structure Facts where
  fungible : Leaf → Bool
  sized : Leaf → Bool

-- spec: perm.merged
inductive Permitted (f : Facts) : Ty → Prop where
  | leaf : f.fungible x = true → Permitted f (.atom x)
  | tuple : (∀ x ∈ ts, Permitted f x) → Permitted f (.tuple ts)
  | merged : Permitted f a → Permitted f b → Permitted f (.merged a b)

-- spec: perm.merged types.static types.param.type
inductive Sized (f : Facts) : Ty → Prop where
  | leaf : f.sized x = true → Sized f (.atom x)
  | tuple : (∀ x ∈ ts, Sized f x) → Sized f (.tuple ts)

-- spec: perm.merged
def eligible (f : Facts) : Ty → Bool
  | .atom x => f.fungible x
  | .tuple ts => ts.all (eligible f)
  | .merged a b => eligible f a && eligible f b

-- spec: perm.merged types.static types.param.type
def sized (f : Facts) : Ty → Bool
  | .atom x => f.sized x
  | .tuple ts => ts.all (sized f)
  | .merged _ _ => false

-- spec: perm.merged
theorem eligible_iff (f : Facts) (t : Ty) : eligible f t = true ↔ Permitted f t := by
  induction t using Shape.rec (motive_2 := fun ts =>
      ∀ x ∈ ts, eligible f x = true ↔ Permitted f x) with
  | nil _ m => cases m
  | cons _ _ head tail x h =>
    rcases List.mem_cons.mp h with rfl | m
    · exact head
    · exact tail x m
  | atom x =>
    rw [eligible]
    exact ⟨Permitted.leaf,fun h => by cases h; assumption⟩
  | tuple ts ih =>
    rw [eligible,List.all_eq_true]
    constructor
    · exact fun h => .tuple fun x m => (ih _ m).mp (h x m)
    · intro h
      cases h with
      | tuple ok => exact fun x m => (ih _ m).mpr (ok x m)
  | merged a b l r =>
    rw [eligible,Bool.and_eq_true,l,r]
    exact ⟨fun h => .merged h.1 h.2,by intro h; cases h; constructor <;> assumption⟩

-- spec: perm.merged types.static types.param.type
theorem sized_iff (f : Facts) (t : Ty) : sized f t = true ↔ Sized f t := by
  induction t using Shape.rec (motive_2 := fun ts =>
      ∀ x ∈ ts, sized f x = true ↔ Sized f x) with
  | nil _ m => cases m
  | cons _ _ head tail x h =>
    rcases List.mem_cons.mp h with rfl | m
    · exact head
    · exact tail x m
  | atom x =>
    rw [sized]
    exact ⟨Sized.leaf,fun h => by cases h; assumption⟩
  | tuple ts ih =>
    rw [sized,List.all_eq_true]
    constructor
    · exact fun h => .tuple fun x m => (ih _ m).mp (h x m)
    · intro h
      cases h with
      | tuple ok => exact fun x m => (ih _ m).mpr (ok x m)
  | merged => rw [sized]; constructor <;> intro h <;> cases h

-- spec: perm.merged types.static
theorem component (h : x ∈ ts) (no : ¬ Sized f x) : ¬ Sized f (.tuple ts) := by
  intro ok
  cases ok with
  | tuple all => exact no (all _ h)

-- spec: perm.merged
inductive Class where
  | fungible
  | other (identity : Nat)

-- spec: perm.merged
inductive Evidence (f : Facts) (a b : Ty) : Class → Unit → Prop where
  | pair : Permitted f a → Permitted f b → Evidence f a b .fungible ()

-- spec: perm.merged
def derive (f : Facts) (a b : Ty) : Class → Except Unit Unit
  | .fungible => if eligible f (.merged a b) then .ok () else .error ()
  | .other _ => .error ()

-- spec: perm.merged
theorem derived (f : Facts) (a b : Ty) (q : Class) (out : Unit) :
    derive f a b q = .ok out ↔ Evidence f a b q out := by
  cases out
  cases q with
  | other => constructor <;> intro h <;> cases h
  | fungible =>
    rw [derive,eligible]
    have pair : (eligible f a && eligible f b) = true ↔ Permitted f a ∧ Permitted f b := by
      rw [Bool.and_eq_true,eligible_iff,eligible_iff]
    constructor
    · split
      · rename_i h; exact fun _ => .pair (pair.mp h).1 (pair.mp h).2
      · intro h; cases h
    · intro h
      cases h with
      | pair l r => rw [ite_eq_left (pair.mpr ⟨l,r⟩)]

-- spec: perm.merged
def stage (f : Facts) (a b : Ty) :=
  Stage.ofDecision (derive f a b) (Evidence f a b) (derived f a b)

-- spec: perm.merged
theorem unique_class (f : Facts) (a b : Ty) (q : Class) :
    (stage f a b).check q = .ok () ↔ q = .fungible ∧ Permitted f (.merged a b) := by
  rw [Stage.accepts]
  change Evidence f a b q () ↔ _
  constructor
  · intro h; cases h with
    | pair l r => exact ⟨rfl,.merged l r⟩
  · rintro ⟨rfl,h⟩; cases h; exact .pair (by assumption) (by assumption)

end Reference.Validity.MergedKind
