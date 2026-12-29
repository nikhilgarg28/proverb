import Reference.Validity.ArmParts

/-! One judgment per resolved arm region. Witness types, local bindings
and other types are opaque regions. Only a final part can expose a call.
The list returned for a recursive premise is the order of applications
needed to obtain a proof of the proposition again. -/
namespace Reference.Validity.PropOccurrence

-- Use Nat's direct equality proof. The alternative via ordering uses choice.
attribute [local instance high] instLawfulBEq
open ArmParts

-- spec: logic.prop.decl.recursive logic.fn.total.prop
inductive Binder where
  | value | proof
  deriving DecidableEq, Repr

-- spec: logic.prop.decl.recursive
abbrev Route := Option (List Binder)

-- spec: logic.prop.decl.recursive
def extend (b : Binder) (r : Route) := r.map (b :: ·)

-- spec: logic.prop.decl.recursive
inductive Legal (r : Nat) : Shape → Route → Prop where
  | opaque : r ∉ ids → Legal r (.atom p ids) none
  | other : r ≠ f → r ∉ args → Legal r (.call f args) none
  | root : r ∉ args → Legal r (.call r args) (some [])
  | all : r ∉ dom → Legal r body way → Legal r (.all dom body) (extend .value way)
  | arrow : r ∉ left → Legal r right way → Legal r (.arrow left right) (extend .proof way)

-- spec: logic.prop.decl.recursive
def expose (r : Nat) : Shape → Except Position Route
  | .atom p ids => if r ∈ ids then .error p else .ok none
  | .call f args =>
    if r ∈ args then .error (if r = f then .ownArgument else .argument)
    else .ok (if r = f then some [] else none)
  | .all dom body =>
    if r ∈ dom then .error .type else (expose r body).map (extend .value)
  | .arrow left right =>
    if r ∈ left then .error .premise else (expose r right).map (extend .proof)

-- spec: logic.prop.decl.recursive
theorem exposed (r : Nat) (s : Shape) (out : Route) :
    expose r s = .ok out ↔ Legal r s out := by
  constructor
  · induction s generalizing out with
    | atom p ids =>
      rw [expose]; split
      · intro h; contradiction
      · intro h; cases h; exact .opaque (by assumption)
    | call f args =>
      rw [expose]; split
      · intro h; contradiction
      · split
        · intro h; cases h; subst f; exact .root (by assumption)
        · intro h; cases h; exact .other (by assumption) (by assumption)
    | all dom body ih =>
      rw [expose]; split
      · intro h; contradiction
      · cases eq : expose r body with
        | error => intro h; contradiction
        | ok => intro h; cases h; exact .all (by assumption) (ih _ eq)
    | arrow left right ih =>
      rw [expose]; split
      · intro h; contradiction
      · cases eq : expose r right with
        | error => intro h; contradiction
        | ok => intro h; cases h; exact .arrow (by assumption) (ih _ eq)
  · intro h
    induction h <;> simp_all [expose,Except.map]

-- spec: logic.prop.decl.recursive
def forbidden (r : Nat) : Shape → List Position
  | .atom p ids => if r ∈ ids then [p] else []
  | .call f args => if r ∈ args then [if r = f then .ownArgument else .argument] else []
  | .all dom body =>
    (if r ∈ dom then [Position.type] else []) ++ forbidden r body
  | .arrow left right =>
    (if r ∈ left then [Position.premise] else []) ++ forbidden r right

-- spec: logic.prop.decl.recursive
theorem located (r : Nat) (s : Shape) (p : Position) :
    expose r s = .error p ↔ (forbidden r s).head? = some p := by
  induction s with
  | atom q ids => by_cases h : r ∈ ids <;> simp [expose,forbidden,h]
  | call f args => by_cases h : r ∈ args <;> simp [expose,forbidden,h]
  | all dom body ih =>
    by_cases h : r ∈ dom
    · simp [expose,forbidden,h]
    · rw [← show (forbidden r body).head? = (forbidden r (.all dom body)).head? by
             simp [forbidden,h],← ih]
      cases eq : expose r body <;> simp [expose,h,eq,Except.map]
  | arrow left right ih =>
    by_cases h : r ∈ left
    · simp [expose,forbidden,h]
    · rw [← show (forbidden r right).head? = (forbidden r (.arrow left right)).head? by
             simp [forbidden,h],← ih]
      cases eq : expose r right <;> simp [expose,h,eq,Except.map]

-- spec: logic.prop.decl.recursive
theorem direct (r : Nat) (s : Shape) (way : Route) (h : Legal r s way) :
    r ∈ mentions s ↔ way.isSome = true := by
  induction h <;> simp_all [mentions,extend]

-- spec: logic.prop.decl.recursive
inductive Remedy where
  | separateArm | introduceWitness | separatePart
  deriving DecidableEq, Repr

-- spec: logic.prop.decl.recursive
inductive Error where
  | P0239 (arm : Nat) (pos : Position) (help : List Remedy)
  deriving DecidableEq, Repr

-- spec: logic.prop.decl.recursive
def report (arm : Nat) (p : Position) : Error :=
  .P0239 arm p [.separateArm,.introduceWitness,.separatePart]

-- spec: logic.prop.decl.recursive
def inspect (r arm : Nat) (s : Shape) : Except Error Route :=
  (expose r s).mapError (report arm)

-- spec: logic.prop.decl.recursive
theorem inspected (r arm : Nat) (s : Shape) (out : Route) :
    inspect r arm s = .ok out ↔ Legal r s out := by
  rw [← exposed,inspect]
  cases expose r s <;> simp [Except.mapError]

-- spec: logic.prop.decl.recursive
theorem reported (r arm : Nat) (s : Shape) (e : Error) :
    inspect r arm s = .error e ↔
      ∃ p, (forbidden r s).head? = some p ∧ e = report arm p := by
  simp only [← located,inspect]
  cases expose r s <;> simp [Except.mapError,eq_comm]

-- spec: logic.prop.decl.recursive
def stage (r arm : Nat) : Stage Shape Route Error :=
  ⟨Legal r,fun s e => ∃ p, (forbidden r s).head? = some p ∧ e = report arm p,
   inspect r arm,inspected r arm,reported r arm⟩

-- spec: logic.prop.decl.parts logic.prop.decl.recursive
theorem grouped (r arm : Nat) (e : Expr) (h : r ∈ mentions e.shape) :
    ∃ p, flatten (.grouped e) = [p] ∧
      inspect r arm p.term.shape = .error (report arm .grouped) := by
  exact ⟨_,rfl,by simp [inside,inspect,expose,h,Except.mapError]⟩

end Reference.Validity.PropOccurrence
