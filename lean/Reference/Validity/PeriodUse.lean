import Reference.Validity.PeriodTake

/-! Local availability of each key's slot, after ordinary permission search has selected the source or destination. A move includes packing into a value. A returned token of the right type can have a different identity. -/
namespace Reference.Validity.PeriodUse
open AliasKeys PeriodSlots

-- spec: ops.using.period.one ops.using.deed
inductive Action where
  | borrow | move | fill (token : Nat)

-- spec: ops.using.period.one ops.using.deed
inductive Effect : Option Nat → Action → Option Nat → Prop where
  | read : Effect (some x) .borrow (some x)
  | take : Effect (some x) .move none
  | give : Effect none (.fill y) (some y)

-- spec: ops.using.period.one ops.using.deed
def use : Option Nat → Action → Except Unit (Option Nat)
  | some x,.borrow => .ok (some x)
  | some _,.move => .ok none
  | none,.fill y => .ok (some y)
  | _,_ => .error ()

-- spec: ops.using.period.one ops.using.deed
theorem used (v : Option Nat) (a : Action) (w : Option Nat) :
    use v a = .ok w ↔ Effect v a w := by
  constructor
  · cases a <;> cases v <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: ops.using.period.one ops.using.deed
abbrev Store := Owner → Option Nat

-- spec: ops.using.period.one ops.using.deed
def write (s : Store) (k : Owner) (v : Option Nat) : Store :=
  fun p => if p = k then v else s p

-- spec: ops.using.period.one ops.using.deed
def applyAt (s : Store) (k : Owner) (a : Action) := write s k <$> use (s k) a

-- spec: ops.using.period.one ops.using.deed
def Change (s : Store) (k : Owner) (a : Action) (t : Store) :=
  Effect (s k) a (t k) ∧ ∀ p, p ≠ k → t p = s p

-- spec: ops.using.period.one ops.using.deed
theorem changed (s : Store) (k : Owner) (a : Action) (t : Store) :
    applyAt s k a = .ok t ↔ Change s k a t := by
  rw [applyAt,map_ok]
  simp only [used]
  constructor
  · rintro ⟨w,h,rfl⟩
    exact ⟨by simpa [write] using h,fun _ ne => ite_eq_right ne⟩
  · rintro ⟨h,other⟩
    refine ⟨_,h,?_⟩
    funext p
    by_cases eq : p = k
    · simp [write,eq]
    · simp [write,eq,other p eq]

-- spec: ops.using.period.one ops.using.deed
def stage (s : Store) (k : Owner) := Stage.ofDecision (applyAt s k) (Change s k) (changed s k)

-- spec: ops.using.period.one ops.using.deed
theorem shared (s : Store) (x y : Slot) (same : key x = key y)
    (gone : Change s (key x) .move t) :
    (stage t (key y)).check .borrow = .error () := by
  have empty : t (key y) = none := by
    rw [← same]
    have moved := gone.1
    generalize s (key x) = a at moved
    generalize t (key x) = b at moved ⊢
    cases moved; rfl
  rw [Stage.errors]
  rintro ⟨_,held,_⟩
  rw [empty] at held; cases held

-- spec: ops.using.period.one ops.using.deed
theorem relay (s : Store) (k : Owner) (found : s k = some x) (y : Nat) :
    ((stage s k).check .move >>= fun mid => (stage mid k).check (.fill y)) =
      .ok (write s k (some y)) := by
  have eq : write (write s k none) k (some y) = write s k (some y) := by
    funext p
    by_cases e : p = k <;> simp [write,e]
  have put : write s k none k = none := by simp [write]
  simp [stage,Stage.ofDecision,applyAt,found,use,Except.mapError,Except.map,Functor.map,
    Bind.bind,Except.bind,put,eq]

end Reference.Validity.PeriodUse
