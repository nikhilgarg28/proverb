import Reference.Validity.AliasValue
import Reference.Validity.AliasType
import Reference.Validity.BundleCases

/-! Position check after resolving the expected mode and operand type. A place may itself be a tuple. Accessor return additionally requires a rooted result and a restoration proof. This stage only checks where a resolved loan can be used. -/
namespace Reference.Validity.AliasPosition
open YieldBase

-- spec: values.second-class
inductive Position where
  | argument (mode : Loan)
  | accessor (mode : Loan)
  | alias
  | expression
  | field
  | collection
  | byValue
  deriving DecidableEq

-- spec: values.second-class
inductive Output (P : Type) where
  | pass (mode : Loan) (p : P)
  | yield (mode : Loan) (p : P)
  | bind (mode : Loan) (p : P)

variable {P : Type} (m : Loan) (p : P)

-- spec: values.second-class
inductive Allowed : Position → Output P → Prop where
  | pass : Allowed (.argument m) (.pass m p)
  | yield : Allowed (.accessor m) (.yield m p)
  | bind : Allowed .alias (.bind m p)

-- spec: values.second-class
def route : Position → Except Unit (Output P)
  | .argument a => if a = m then .ok (.pass m p) else .error ()
  | .accessor a => if a = m then .ok (.yield m p) else .error ()
  | .alias => .ok (.bind m p)
  | _ => .error ()

-- spec: values.second-class
theorem routed (s : Position) (o : Output P) :
    route m p s = .ok o ↔ Allowed m p s o := by
  constructor
  · cases s <;> simp only [route,guard_success,Except.ok.injEq]
    all_goals first | rintro ⟨rfl,rfl⟩; constructor | rintro rfl; constructor | simp
  · intro h; cases h <;> simp [route]

-- spec: values.second-class
def stage := Stage.ofDecision (route m p) (Allowed m p) (routed m p)

-- spec: values.second-class
theorem places (s : Position) :
    (∃ out, (stage m p).valid s out) ↔
      s = .argument m ∨ s = .accessor m ∨ s = .alias := by
  constructor
  · rintro ⟨_,h⟩
    change Allowed _ _ _ _ at h
    cases h <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,Allowed.pass⟩
    · exact ⟨_,Allowed.yield⟩
    · exact ⟨_,Allowed.bind⟩

-- spec: values.second-class values.alias.not-value
theorem no_value :
    (stage m p).check .expression = .error () ∧
    (stage m p).check .byValue = .error () ∧
    (stage m p).check .field = .error () ∧
    (stage m p).check .collection = .error () := ⟨rfl,rfl,rfl,rfl⟩

-- spec: values.second-class
theorem tuple :
    (stage .shared (BundleCases.input .read .read 1)).check .byValue = .error () ∧
    (BundleShape.typing BundleCases.plain.reads .take BundleCases.pair).check
      (BundleCases.input .read .read 1) = .error (.inl ()) :=
  ⟨rfl,BundleCases.owned⟩

-- spec: values.alias.not-value values.second-class
theorem expression (m : Loan) (v : V) (copy : Bool)
    (h : (AliasValue.stage V).check ⟨.loan m,copy,some v⟩ = .ok r) :
    r.result = v ∧ (stage m p).check .expression = .error () :=
  ⟨Option.some.inj ((AliasValue.exactly ..).mp h).1.symm,rfl⟩

end Reference.Validity.AliasPosition
