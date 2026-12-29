import Reference.Validity.AliasPosition

/-! One use of a borrowed parameter or alias. Calls supply the typed operation on the selected part. Its input is the value at this use. Observations in a proof or shared call are mathematical contents, with no transfer of ownership. Ordinary assignment prerequisites such as dropping the previous contents belong to the assignment judgment. -/
namespace Reference.Validity.AliasCell
open YieldBase

-- spec: values.alias values.alias.meaning core.check.hold
inductive Source where
  | argument | methodCall | matchArm | comparison | proof
  deriving DecidableEq

-- spec: values.alias values.alias.meaning core.check.hold
inductive Change where
  | argument | methodCall | matchArm
  deriving DecidableEq

-- spec: values.alias values.alias.meaning core.check.hold
inductive Act (V : Type) where
  | value (copy : Bool)
  | look (kind : Source)
  | mutate (kind : Change) (post : V → V)
  | assign (rhs : V)
  | redirect (p : SepPath.Place)

-- spec: values.alias values.alias.meaning core.check.hold
structure Out (V : Type) where
  observed : Option V
  after : Option V

variable {V : Type}

-- spec: values.alias values.alias.meaning core.check.hold
def fromValue (o : AliasValue.Out V) : Out V := ⟨some o.result,o.remaining⟩

-- spec: values.alias values.alias.meaning core.check.hold
inductive Effect : Loan → Option V → Act V → Out V → Prop where
  | value : AliasValue.Reads ⟨.loan m,c,x⟩ o → Effect m x (.value c) (fromValue o)
  | read : Effect m (some v) (.look k) ⟨some v,some v⟩
  | update : Effect .exclusive (some v) (.mutate k f) ⟨some v,some (f v)⟩
  | replace : Effect .exclusive x (.assign v) ⟨none,some v⟩

-- spec: values.alias values.alias.meaning core.check.hold
def run : Loan → Option V → Act V → Except Unit (Out V)
  | m,x,.value c => fromValue <$> AliasValue.read ⟨.loan m,c,x⟩
  | _,some v,.look _ => .ok ⟨some v,some v⟩
  | .exclusive,some v,.mutate _ f => .ok ⟨some v,some (f v)⟩
  | .exclusive,_,.assign v => .ok ⟨none,some v⟩
  | _,_,_ => .error ()

-- spec: values.alias values.alias.meaning core.check.hold
theorem performed (m : Loan) (x : Option V) (a : Act V) (o : Out V) :
    run m x a = .ok o ↔ Effect m x a o := by
  constructor
  · cases a with
    | value c =>
      rw [run,map_ok]
      rintro ⟨_,h,rfl⟩
      exact .value ((AliasValue.read_iff ..).mp h)
    | _ => cases x <;> cases m <;> intro h <;> cases h <;> constructor
  · intro h
    cases h with
    | value p => rw [run,map_ok]; exact ⟨_,(AliasValue.read_iff ..).mpr p,rfl⟩
    | _ => rfl

-- spec: values.alias values.alias.meaning core.check.hold
def stage (m : Loan) (x : Option V) := Stage.ofDecision (run m x) (Effect m x) (performed m x)

-- spec: values.alias values.alias.meaning core.check.hold values.alias.exclusive
def demand : Act V → PermissionPlan.Mode
  | .value true | .look _ => .read
  | .value false => .take
  | _ => .write

-- spec: values.alias values.alias.meaning core.check.hold values.alias.exclusive
theorem shared (h : Effect .shared x a out) :
    demand a = .read ∧ out.after = x ∧ out.observed = x ∧ x ≠ none := by
  cases h with
  | read => exact ⟨rfl,rfl,rfl,by simp⟩
  | value p => cases p; exact ⟨rfl,rfl,rfl,by simp⟩

-- spec: values.alias values.alias.meaning values.modes.bare values.alias.not-value
theorem bare (m : Loan) (v : V) (c : Bool) (o : Out V) :
    (stage m (some v)).check (.value c) = .ok o ↔
      o.observed = some v ∧ ((c = true ∧ o.after = some v) ∨
        (c = false ∧ m = .exclusive ∧ o.after = none)) := by
  rcases o with ⟨x,y⟩
  cases m <;> cases c <;> simp [stage,Stage.ofDecision,run,AliasValue.read,fromValue,
    Except.mapError,Functor.map,Except.map,eq_comm]

-- spec: values.alias values.alias.fixed values.alias.meaning
theorem assign (m : Loan) (x : Option V) (v : V) :
    (stage m x).check (.assign v) = .ok ⟨none,some v⟩ ↔ m = .exclusive := by
  cases m <;> simp [stage,Stage.ofDecision,run,Except.mapError]

-- spec: values.alias values.alias.fixed values.second-class values.alias.not-value
theorem no_redirect (m : Loan) (x : Option V) (p : SepPath.Place) :
    (stage m x).check (.redirect p) = .error () := by
  rw [Stage.errors]; rintro ⟨_,h⟩
  change Effect _ _ _ _ at h; cases h

end Reference.Validity.AliasCell
