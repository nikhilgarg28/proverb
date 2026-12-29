import Reference.Validity.ContractBody
import Reference.Validity.SignatureExamples
import Reference.Validity.OverrideCases

/-! Resolved member comparisons. Type 32 denotes u32, 1 denotes
bool and 0 denotes Nat. Projection 5 selects Store::Key, 6 selects
Factory::Out and 7 denotes the logical model of its argument. -/
namespace Reference.Validity.ContractExamples
open ContractAlign ContractSyntax ContractPair ContractCheck EquationPattern

-- spec: gen.trait.contract
def ty (i : Nat) := Term.rigid (.typeName i)

-- spec: gen.trait.contract
def app2 (i : Nat) (a b : Term) := Term.app (.app (.rigid (.name i)) a) b

-- spec: gen.trait.contract
def selectType : Nat → Expr → Option Expr
  | 5, .leaf (.typeName 32) => some (.leaf (.typeName 1))
  | 6, .app (.leaf (.typeName 8)) t => some t
  | 7, .leaf (.typeName 32) => some (.leaf (.typeName 0))
  | 7, .leaf (.typeName 1) => some (.leaf (.typeName 1))
  | _, _ => none

-- spec: gen.trait.contract gen.trait.contract.restate
def env : Environment :=
  ⟨⟨.leaf (.typeName 32),selectType⟩,⟨SignatureCases.member,[.everywhere]⟩,
    ⟨SignatureCases.member,[.everywhere]⟩,DependencyCases.owner,4,[2],fun _ => none⟩

-- spec: gen.trait.contract gen.trait.contract.restate
def basic (a b : Nat) (t : Term) (claim : Written) : Schema :=
  ⟨.runtime,[a,b],[],[],[],
    [⟨.parameter 0,.part t⟩,⟨.output 1,.part t⟩,⟨.gives,claim⟩]⟩

-- spec: gen.trait.contract gen.trait.contract.restate
def result (e : Environment) (a b : Schema) :=
  (ContractCheck.check e ⟨a,b⟩).map fun out =>
    (SignatureView.view out.pair.declared.fields,SignatureView.view out.pair.written.fields)

-- spec: gen.trait.contract gen.trait.contract.restate
def accepted (e : Environment) (a b : Schema) :=
  (ContractCheck.check e ⟨a,b⟩).toOption.isSome

-- spec: gen.trait.contract gen.trait.contract.restate
def ten (r : Nat) : Term := app2 4 (.bound r) (.rigid (.number 10))

-- spec: gen.trait.contract
theorem renamed_result :
    let d := basic 2 3 .self (.part (ten 3))
    let w := basic 6 7 (ty 32) (.part (ten 7))
    accepted env d w = true ∧
    result env d (basic 6 7 (ty 32) (.part (ten 6))) = .error .mismatch ∧
    result env d (basic 6 7 (ty 32)
      (.part (app2 1 (.bound 7) (.rigid (.number 7))))) = .error .mismatch :=
  ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.contract
theorem header :
    let t := basic 2 3 .self (.part (ten 3))
    let a := {t with modes := [ty 2],binders := [ty 4],bounds := [.projection 5 .self]}
    accepted env a {a with bounds := [ty 1]} = true ∧
    result env a {a with modes := [ty 3]} = .error .mismatch ∧
    result env a {a with binders := []} = .error .mismatch ∧
    result env a {a with bounds := [ty 0]} = .error .mismatch ∧
    result env a {a with kind := .logical} = .error .mismatch ∧
    result env a {a with names := [3,3]} = .error (.implementation (.inl ())) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: gen.trait.contract
def parameter (t : Term) : Schema :=
  ⟨.logical,[9],[],[],[],[⟨.parameter 0,.part t⟩,⟨.logicalResult,.part (ty 3)⟩]⟩

-- spec: gen.trait.contract
theorem supertrait :
    let original := parameter (.projection 7 (.projection 5 .self))
    accepted env original (parameter (ty 1)) = true ∧
    result env original (parameter (ty 0)) = .error .mismatch ∧
    result env (parameter (.projection 5 (ty 1))) (parameter (ty 1)) =
      .error (.declaration (.inl ())) := ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.contract
theorem factory :
    let d := parameter (.projection 6 .self)
    let wrap := fun i => {env with context.selfType := .app (.leaf (.typeName 8)) (.leaf (.typeName i))}
    accepted (wrap 32) d (parameter (ty 32)) = true ∧
    accepted (wrap 1) d (parameter (ty 1)) = true ∧
    result (wrap 1) d (parameter (ty 32)) = .error .mismatch :=
  ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.contract
theorem models :
    let pair := fun a b => app2 5 (.projection 7 a) (.projection 7 b)
    accepted env (parameter (pair (ty 1) .self)) (parameter (app2 5 (ty 1) (ty 0))) = true ∧
    result env (parameter (pair (ty 1) .self)) (parameter (app2 5 (ty 0) (ty 1))) =
      .error .mismatch := ⟨rfl,rfl⟩

-- spec: gen.trait.contract
theorem predicate :
    let same := fun t i j => Term.app (app2 11 t (.bound i)) (.bound j)
    let d := basic 7 8 .self (.part (same (.projection 7 .self) 7 8))
    let w := basic 0 1 (ty 32) (.part (same (ty 0) 0 1))
    accepted env d w = true ∧
    accepted env {d with modes := [ty 2]} {w with modes := [ty 2]} = true ∧
    accepted env {d with modes := [ty 3]} {w with modes := [ty 3]} = true ∧
    result env d (basic 0 1 (ty 32) (.part (same (ty 0) 1 0))) = .error .mismatch :=
  ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.ContractExamples
