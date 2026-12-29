import Reference.Validity.StrategyGoal
import Reference.Validity.StrategyEquation

/-! Type and access obligations at the boundary of std::proof.
The site already has an ordinary typed context. Only field construction
by the user, use of a symbol as a name, and use of a description as
evidence are at issue here. The kernel judges a reconstructed proof
at the actual goal. No result of a strategy is trusted. -/
namespace Reference.Validity.StrategyAccess
open StrategyGoal StrategyTerm

-- spec: logic.strategy.goal
inductive Private where
  | goal | fact | equation | proof | name | symbol

-- spec: logic.strategy.goal logic.strategy.term
inductive Argument (n : Nat) where
  | permission (name : StrategyEquation.Name n)
  | symbol (symbol : Symbol)

-- spec: logic.strategy.goal
inductive Description (P : Type) where
  | proof (p : P)
  | fact (f : Fact)

-- spec: logic.strategy.goal
structure Kernel (P E : Type) where
  build : Goal → P → Option E
  checks : Goal → E → Bool

-- spec: logic.strategy.goal logic.strategy.term
inductive Request (n : Nat) (P : Type) where
  | fields (kind : Private)
  | openWith (item : Argument n)
  | directly (d : Description P)
  | proveBy (answer : Option P)

-- spec: logic.strategy.goal logic.strategy.term
inductive Result (n : Nat) (E : Type) where
  | name (name : StrategyEquation.Name n)
  | proof (term : E)

-- spec: logic.strategy.goal logic.strategy.term
inductive Error where
  | privateFields (kind : Private)
  | expectedName
  | description
  | noProof
  | invalidProof

variable {n : Nat} {P E : Type} (k : Kernel P E) (g : Goal)

-- spec: logic.strategy.goal logic.strategy.term
def admit : Request n P → Except Error (Result n E)
  | .fields kind => .error (.privateFields kind)
  | .openWith (.symbol _) => .error .expectedName
  | .openWith (.permission name) => .ok (.name name)
  | .directly _ => .error .description
  | .proveBy none => .error .noProof
  | .proveBy (some p) =>
    match k.build g p with
    | none => .error .invalidProof
    | some e => if k.checks g e then .ok (.proof e) else .error .invalidProof

-- spec: logic.strategy.goal logic.strategy.term
def Valid (r : Request n P) (out : Result n E) : Prop :=
  match out with
  | .name name => r = .openWith (.permission name)
  | .proof e => ∃ p, r = .proveBy (some p) ∧ k.build g p = some e ∧ k.checks g e = true

-- spec: logic.strategy.goal logic.strategy.term
def Rejects (r : Request n P) : Error → Prop
  | .privateFields kind => r = .fields kind
  | .expectedName => ∃ s, r = .openWith (.symbol s)
  | .description => ∃ d, r = .directly d
  | .noProof => r = .proveBy none
  | .invalidProof => ∃ p, r = .proveBy (some p) ∧
      ¬ ∃ e, k.build g p = some e ∧ k.checks g e = true

-- spec: logic.strategy.goal logic.strategy.term
theorem accepted (r : Request n P) (out : Result n E) :
    admit k g r = .ok out ↔ Valid k g r out := by
  cases r with
  | openWith a => cases a <;> cases out <;> simp [Valid,admit]
  | proveBy a =>
    cases a with
    | none => cases out <;> simp [Valid,admit]
    | some p =>
      cases h : k.build g p with
      | none => cases out <;> simp [Valid,admit,h]
      | some e =>
        cases chk : k.checks g e <;> cases out <;> simp [Valid,admit,h,chk]
        all_goals rintro rfl; exact chk
  | _ => cases out <;> simp [Valid,admit]

-- spec: logic.strategy.goal logic.strategy.term
theorem rejected (r : Request n P) (error : Error) :
    admit k g r = .error error ↔ Rejects k g r error := by
  cases r with
  | openWith a => cases a <;> cases error <;> simp [Rejects,admit]
  | proveBy a =>
    cases a with
    | none => cases error <;> simp [Rejects,admit]
    | some p =>
      cases h : k.build g p with
      | none => cases error <;> simp [Rejects,admit,h]
      | some e => cases chk : k.checks g e <;> cases error <;> simp [Rejects,admit,h,chk]
  | _ => cases error <;> simp [Rejects,admit]

-- spec: logic.strategy.goal logic.strategy.term
def stage (n : Nat) : Stage (Request n P) (Result n E) Error :=
  ⟨Valid k g,Rejects k g,admit k g,accepted k g,rejected k g⟩

-- spec: logic.strategy.goal
theorem sound (r : Request n P) (e : E) (ok : admit k g r = .ok (.proof e))
    (holds : Goal → Prop) (kernel : ∀ goal term, k.checks goal term = true → holds goal) :
    holds g := by
  obtain ⟨_,_,_,h⟩ := (accepted ..).mp ok
  exact kernel g e h

-- spec: logic.strategy.goal
theorem sealed (n : Nat) (kind : Private) :
    admit k g (.fields (n := n) kind) = .error (.privateFields kind) := rfl

-- spec: logic.strategy.goal
theorem describes (n : Nat) (p : P) (f : Fact) :
    admit k g (.directly (n := n) (.proof p)) = .error .description ∧
    admit k g (.directly (n := n) (.fact f)) = .error .description := ⟨rfl,rfl⟩

-- spec: logic.strategy.term logic.strategy.goal
theorem symbol (n : Nat) (s : Symbol) :
    want (present ⟨.leaf (.name s),[]⟩) = .leaf (.free (.name s)) ∧
    admit k g (.openWith (n := n) (.symbol s)) = .error .expectedName := ⟨rfl,rfl⟩

-- spec: logic.strategy.term logic.strategy.goal logic.strategy.equation
theorem unchanged (r : Request n P) (name : StrategyEquation.Name n)
    (ok : admit k g r = .ok (.name name)) :
    r = .openWith (.permission name) := (accepted ..).mp ok

end Reference.Validity.StrategyAccess
