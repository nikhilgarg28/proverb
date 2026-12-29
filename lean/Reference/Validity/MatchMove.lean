import Reference.Validity.ArrivalAccess

/-! A by-value matching problem after pattern typing. Payload parts
are the disjoint leaves of the chosen decomposition. A whole binding
names one subtree. The two readings differ only on a bare wildcard
when another arm moves a nonplain place. -/
namespace Reference.Validity.MatchMove
open ScopeEnd

-- spec: values.match.move
structure Part where
  key : Nat
  duty : Duty
  bound : Bool

-- spec: values.match.move
inductive Pattern where
  | wildcard (key : Nat) (duty : Duty)
  | name (key : Nat) (duty : Duty)
  | inspect (fields : List Part)

-- spec: values.match.move
def fields : Pattern → List Part
  | .wildcard k d => [⟨k,d,false⟩]
  | .name k d => [⟨k,d,true⟩]
  | .inspect fs => fs

-- spec: values.match.move
inductive Origin where
  | copy | plain | nonplain | temporary
  deriving DecidableEq

-- spec: values.match.move
inductive Reading where
  | everyArm | keepWildcard
  deriving DecidableEq

-- spec: values.match.move
def Binds (a : Pattern) := ∃ f ∈ fields a, f.bound = true

-- spec: values.match.move
def binds (a : Pattern) := (fields a).any Part.bound

-- spec: values.match.move
theorem binds_iff (a : Pattern) : binds a = true ↔ Binds a := List.any_eq_true

-- spec: values.match.move
def tests : Pattern → Bool
  | .wildcard .. => false
  | _ => true

-- spec: values.match.move
def triggers (arms : List Pattern) := arms.any binds

-- spec: values.match.move
theorem any_arm (arms : List Pattern) :
    triggers arms = true ↔ ∃ a ∈ arms, Binds a := by
  simp only [triggers,List.any_eq_true,binds_iff]

variable (r : Reading) (o : Origin) (arms : List Pattern)

-- spec: values.match.move
def Moves (a : Pattern) : Prop :=
  o = .temporary ∨ (o ≠ .copy ∧ Binds a) ∨
    (o = .nonplain ∧ (∃ b ∈ arms, Binds b) ∧ (r = .everyArm ∨ tests a = true))

-- spec: values.match.move
def moves (a : Pattern) : Bool :=
  match o with
  | .temporary => true
  | .copy => false
  | .plain => binds a
  | .nonplain => binds a || (triggers arms && (r == .everyArm || tests a))

-- spec: values.match.move
theorem moved (a : Pattern) : moves r o arms a = true ↔ Moves r o arms a := by
  cases o <;> simp [Moves,moves,binds_iff,any_arm]

-- spec: values.match.move
theorem whole (a : Pattern) (t : tests a = true) :
    moves .everyArm o arms a = moves .keepWildcard o arms a := by
  cases o <;> simp [moves,t]

-- spec: values.match.move
theorem split (k : Nat) (d : Duty) (m : ∃ a ∈ arms, Binds a) :
    moves .everyArm .nonplain arms (.wildcard k d) = true ∧
    moves .keepWildcard .nonplain arms (.wildcard k d) = false := by
  simp [moves,(any_arm _).mpr m,tests,binds,fields]

end Reference.Validity.MatchMove
