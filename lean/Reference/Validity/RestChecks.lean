import Reference.Validity.RestTypes
import Reference.Validity.RestDefinition
import Reference.Validity.YieldAliases

/-! A disjoint split can violate a dependent invariant. The negative witnesses use allowed final contents, independent of what a particular caller happens to write. -/
namespace Reference.Validity.RestChecks
open RestFrame RestLaw RestTypes RestDefinition YieldExamples YieldAliases

-- spec: fn.accessor.restore core.check.accessor-def
def addr (i : Nat) : Address := ⟨0,[i],0,1⟩

-- spec: fn.accessor.restore core.check.accessor-def
def whereAt (p : SepPath.Place) := match p with
  | ⟨0,[.field i]⟩ => addr i
  | _ => addr 0

-- spec: fn.accessor.restore core.check.accessor-def
def fields (A : Type) (xs : List Address) : Parent A :=
  ⟨0,fun s => s.length = xs.length,fun s => s.map Prod.fst = xs,fun _ => True⟩

-- spec: fn.accessor.restore core.check.accessor-def
def free (ps : List (Part A)) : Cut A :=
  ⟨ps,[fields A (ps.map Part.atHome)]⟩

-- spec: fn.accessor.restore core.check.accessor-def
theorem safe (ps : List (Part A)) (t : Types A) : Safe t (free ps) := by
  intro xs m p hp
  obtain rfl : p = fields A (ps.map Part.atHome) := List.mem_singleton.mp hp
  have h := footprint m.1
  exact ⟨h.2.trans (by simp [free]),h.1,trivial⟩

-- spec: fn.accessor.restore core.check.accessor-def
def ordered : Parent Nat :=
  {fields Nat [addr 0,addr 1] with invariant := fun s =>
    ∃ l r, s = [(addr 0,l),(addr 1,r)] ∧ l ≤ r}

-- spec: fn.accessor.restore core.check.accessor-def
def lower (x y : Nat) := [mutablePart (addr 0) x, savedPart (addr 1) y]

-- spec: fn.accessor.restore core.check.accessor-def
def pairParts (x y : Nat) := [mutablePart (addr 0) x, mutablePart (addr 1) y]

-- spec: fn.accessor.restore core.check.accessor-def
def site (ps : List (Part Nat)) : Site Nat :=
  ⟨parent,both,whereAt,any Nat,⟨ps,[ordered]⟩⟩

-- spec: fn.accessor.restore core.check.accessor-def
theorem counter : ¬Restored ordered [(addr 0,1),(addr 1,0)] := by
  rintro ⟨_,_,l,r,h,bad⟩; cases h; cases bad

-- spec: fn.accessor.restore core.check.accessor-def
theorem unsafe_pair : ¬ Safe (any Nat) ⟨pairParts 0 0,[ordered]⟩ :=
  fun ok => counter (ok _ ⟨.write rfl (.write rfl .nil),rfl⟩ _ List.mem_cons_self)

-- spec: fn.accessor.restore core.check.accessor-def
theorem apart_but_invalid :
    (YieldReturn.stage parent both).check (pair a b) = .ok (made a b) ∧
    (stage (site (pairParts 0 0)) (.isFalse unsafe_pair)).check (pair a b) =
      .error (.inr ()) :=
  ⟨split,invalid _ _ ((YieldReturn.accepted ..).mp split) unsafe_pair⟩

-- spec: fn.accessor.restore core.check.accessor-def
def aliasSite : Site Nat :=
  ⟨heldA,[some .exclusive],whereAt,any Nat,⟨lower 0 0,[ordered]⟩⟩

-- spec: fn.accessor.restore core.check.accessor-def
theorem unsafe_alias : ¬ Safe aliasSite.types aliasSite.cut :=
  fun ok => counter (ok _ ⟨.write rfl (.fixed (by intro h; cases h) .nil),rfl⟩ _ List.mem_cons_self)

-- spec: fn.accessor.restore core.check.accessor-def
theorem alias :
    (YieldReturn.stage heldA [some .exclusive]).check [.place first] =
      .ok ⟨[(.exclusive,first)],[]⟩ ∧
    (stage aliasSite (.isFalse unsafe_alias)).check [.place first] = .error (.inr ()) :=
  ⟨rfl,invalid _ _ ((YieldReturn.accepted _ _ _ ⟨[(.exclusive,first)],[]⟩).mp rfl) unsafe_alias⟩

-- spec: fn.accessor.restore core.check.accessor-def
theorem shared (x y : Nat) (le : x ≤ y) :
    Safe (any Nat) ⟨[sharedPart (addr 0) x,savedPart (addr 1) y],[ordered]⟩ := by
  intro xs m p hp
  obtain ⟨_,rfl,h⟩ := shared_eq m.1
  obtain ⟨_,rfl,k⟩ := retained_eq h
  cases k
  obtain rfl : p = ordered := List.mem_singleton.mp hp
  exact ⟨rfl,rfl,x,y,rfl,le⟩

-- spec: fn.accessor.restore core.check.accessor-def
def bounded (y : Nat) : Types Nat :=
  require fun
    | [x] => decide (x ≤ y)
    | _ => false

-- spec: fn.accessor.restore core.check.accessor-def
theorem refined (x y : Nat) :
    Safe (bounded y) ⟨lower x y,[ordered]⟩ := by
  rintro xs ⟨m,t⟩ p hp
  obtain ⟨v,_,rfl,h⟩ := mutable_eq m
  obtain ⟨_,rfl,k⟩ := retained_eq h
  cases k
  obtain rfl : p = ordered := List.mem_singleton.mp hp
  exact ⟨rfl,rfl,v,y,rfl,of_decide_eq_true t⟩

end Reference.Validity.RestChecks
