import Reference.Validity.YieldBase
import Reference.Validity.Traversal

/-! A bare name denotes its current value. The typed input supplies the ordinary Copy decision and whether the place permits moving out. An owned variable and a mutable parameter permit a move at this boundary, a shared parameter does not. -/
namespace Reference.Validity.AliasValue
open YieldBase
variable {V : Type}

-- spec: values.modes.bare
inductive Right where
  | owned
  | loan (m : Loan)
  deriving DecidableEq

-- spec: values.modes.bare
structure Request (V : Type) where
  right : Right
  copy : Bool
  contents : Option V

-- spec: values.modes.bare
structure Out (V : Type) where
  result : V
  remaining : Option V

-- spec: values.modes.bare
inductive Reads : Request V → Out V → Prop where
  | copy : Reads ⟨r,true,some v⟩ ⟨v,some v⟩
  | owned : Reads ⟨.owned,false,some v⟩ ⟨v,none⟩
  | exclusive : Reads ⟨.loan .exclusive,false,some v⟩ ⟨v,none⟩

-- spec: values.modes.bare
def read : Request V → Except Unit (Out V)
  | ⟨_,_,none⟩ => .error ()
  | ⟨_,true,some v⟩ => .ok ⟨v,some v⟩
  | ⟨.loan .shared,false,some _⟩ => .error ()
  | ⟨_,false,some v⟩ => .ok ⟨v,none⟩

-- spec: values.modes.bare
theorem read_iff (r : Request V) (o : Out V) :
    read r = .ok o ↔ Reads r o := by
  constructor
  · rcases r with ⟨_|(_|_),_|_,_|v⟩ <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: values.modes.bare
def stage (V : Type) := Stage.ofDecision (read (V := V)) Reads read_iff

-- spec: values.modes.bare
theorem exactly (r : Request V) (o : Out V) :
    (stage V).check r = .ok o ↔
      r.contents = some o.result ∧
      ((r.copy = true ∧ o.remaining = r.contents) ∨
       (r.copy = false ∧ r.right ≠ .loan .shared ∧ o.remaining = none)) := by
  rw [Stage.accepts]
  constructor
  · intro h
    cases h with
    | copy => exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
    | owned | exclusive => exact ⟨rfl,.inr ⟨rfl,(by intro eq; cases eq),rfl⟩⟩
  · rcases r with ⟨a,b,c⟩
    rcases o with ⟨v,t⟩
    simp only
    rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,h,rfl⟩⟩
    · exact .copy
    · rcases a with _|(_|_)
      · exact .owned
      · exact (h rfl).elim
      · exact .exclusive

-- spec: values.modes.bare
theorem unavailable (r : Request V) :
    (stage V).check r = .error () ↔
      r.contents = none ∨ (r.copy = false ∧ r.right = .loan .shared) := by
  rcases r with ⟨_|(_|_),_|_,_|v⟩ <;>
    simp [stage,Stage.ofDecision,read,Except.mapError]

-- spec: values.alias.not-value values.modes.bare values.alias values.alias.meaning
theorem borrowed (m : Loan) (copy : Bool) (v : V) :
    (stage V).check ⟨.loan m,copy,some v⟩ =
      if copy then .ok ⟨v,some v⟩ else if m = .exclusive then .ok ⟨v,none⟩ else .error () := by
  cases m <;> cases copy <;> rfl

end Reference.Validity.AliasValue
