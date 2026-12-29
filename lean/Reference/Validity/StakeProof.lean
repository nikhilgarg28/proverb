import Reference.Validity.StakeRename

/-! Explicit proof arguments retain their checked types. Index names
stand for normalized terms, with transported equalities already applied.
An opaque function of a snapshot retains the version it read, even when
opening its body would reveal a constant. -/
namespace Reference.Validity.StakeProof
open Proverb Proverb.Charter StakePlan

-- spec: perm.rules
inductive Term where
  | var (index : Nat)
  | frozen (version : Nat)
  | joined (left right : Term)
  deriving DecidableEq

-- spec: perm.rules
inductive Claim where
  | valid (stake : Term)
  | apart (a b : Term)
  | equal (a b : Term)
  | frame (old new : Term)
  | numeric (x y : Nat)
  deriving DecidableEq

-- spec: perm.rules
def required : Need Term → Option Claim
  | .free => none
  | .valid v => some (.valid v)
  | .whole old a b => some (.equal old (.joined a b))
  | .frame a b => some (.frame a b)

-- spec: perm.rules
def supply (expected got : Claim) : Except Unit Claim :=
  if got = expected then .ok got else .error ()

-- spec: perm.rules
theorem supplied (expected got out : Claim) :
    supply expected got = .ok out ↔ got = expected ∧ got = out := by
  rw [supply,guard_success,Except.ok.injEq]

-- spec: perm.rules
def stage (expected : Claim) :=
  Stage.ofDecision (supply expected) (fun got out => got = expected ∧ got = out) (supplied expected)

variable {R : Type} [Charter R]

-- spec: perm.rules
structure Values (R : Type) where
  name : Nat → R
  function : Nat → R

-- spec: perm.rules
def denote (s : Values R) : Term → R
  | .var n => s.name n
  | .frozen i => s.function i
  | .joined a b => join (denote s a) (denote s b)

-- spec: perm.rules
def Means (s : Values R) : Claim → Prop
  | .valid v => valid (denote s v)
  | .apart x y => denote s x ≠ denote s y
  | .equal x y => denote s x = denote s y
  | .frame a b => ∀ f, valid (join (denote s a) f) → valid (join (denote s b) f)
  | .numeric i j => i = j

-- spec: perm.rules
def meaning (s : Values R) : Need Term → Need R
  | .free => .free
  | .valid v => .valid (denote s v)
  | .whole old a b => .whole (denote s old) (denote s a) (denote s b)
  | .frame a b => .frame (denote s a) (denote s b)

-- spec: perm.rules
theorem exact_goal (s : Values R) (n : Need Term) :
    Holds (meaning s n) ↔ ∀ goal ∈ required n, Means s goal := by
  cases n <;> simp [required,meaning,Holds,Means,denote]

-- spec: perm.rules
theorem certify (s : Values R) (n : Need Term) (req : required n = some expected)
    (h : (stage expected).check got = .ok out) (proof : Means s got) :
    Holds (meaning s n) := by
  have eq : got = expected := ((Stage.accepts ..).mp h).1
  rw [exact_goal,req]; subst got; simpa using proof

-- spec: perm.rules
theorem reject (h : got ≠ expected) : (stage expected).check got = .error () := by
  rw [Stage.errors]; rintro ⟨_,eq,_⟩; exact h eq

-- spec: perm.rules
theorem frozen (old now : Nat) (changed : old ≠ now) :
    let saved := Claim.valid (.frozen old)
    (stage saved).check saved = .ok saved ∧
    (stage (.valid (.frozen now))).check saved = .error () :=
  ⟨(Stage.accepts ..).mpr ⟨rfl,rfl⟩,reject (by simp [changed])⟩

-- spec: perm.rules perm.charter
theorem constant_body (old now : Nat) (diff : old ≠ now) (v : R) (ok : valid v) :
    let s : Values R := ⟨fun _ => v,fun _ => v⟩
    Means s (.valid (.frozen old)) ∧ Means s (.valid (.frozen now)) ∧
      (stage (.valid (.frozen now))).check (.valid (.frozen old)) = .error () :=
  ⟨ok,ok,(frozen old now diff).2⟩

-- spec: perm.asset perm.rules perm.charter
theorem wrong_witness (v : Term) (n m : Nat) :
    (stage (.valid v)).check (.numeric n m) = .error () :=
  reject (by intro h; cases h)

-- spec: perm.rules
theorem no_frame (old new : Term) :
    (stage (.frame old new)).check (.valid old) = .error () ∧
    (stage (.frame old new)).check (.numeric 0 0) = .error () :=
  ⟨reject (by simp),reject (by simp)⟩

-- spec: perm.rules
theorem wrong_pair (h : a ≠ b) :
    (stage (.apart a a)).check (.apart a b) = .error () ∧
    (stage (.apart a b)).check (.equal a a) = .error () :=
  ⟨reject (by simp [Ne.symm h]),reject (by simp)⟩

-- spec: perm.rules
theorem wrong_result (i j : Nat) :
    (stage (.valid (.joined (.var i) (.var j)))).check (.valid (.var i)) = .error () ∧
    (stage (.numeric 0 1)).check (.valid (.var i)) = .error () :=
  ⟨reject (by simp),reject (by simp)⟩

-- spec: perm.rules
theorem wrong_update (h : i ≠ j) :
    (stage (.valid (.var j))).check (.valid (.var i)) = .error () :=
  reject (by simp [h])

end Reference.Validity.StakeProof
