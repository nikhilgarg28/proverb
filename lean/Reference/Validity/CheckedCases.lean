import Reference.Validity.CheckedUse
import Reference.Validity.DependencyCases
import Reference.Validity.ScopeSearch

/-! Resolved opening judgments for the checked-definition packages
and computation variants. The predicates here supply the independent
outcomes of the earlier stages. Arithmetic is interpreted in Nat. -/
namespace Reference.Validity.CheckedCases
open CheckedBody CheckedUse CheckedReplay EquationPattern
open DependencyCases (property callerAt owner before)
open NameCases (root)
open EquationCases (goal x)

-- spec: logic.unfold.checked
def gate {A : Type} (test : A → Bool) : Stage A Unit Unit :=
  Stage.ofDecision (fun a => if test a then .ok () else .error ())
    (fun a _ => test a = true) (by intro a u; cases u; cases test a <;> simp)

-- spec: logic.unfold.checked
def rules : Rules :=
  ⟨gate fun _ => true,gate fun _ => true,gate fun _ => true,[]⟩

-- spec: logic.unfold.checked
def query (b : NameGrant.Body) : Input :=
  ⟨⟨3,.logical b⟩,⟨root,.member owner⟩,fun _ _ => x,goal⟩

-- spec: logic.unfold.checked
theorem checked :
    openAt rules (callerAt root) (query (property false)) = .ok before ∧
    replay rules (query (property false)).declaration before = true ∧
    before.equation.right = EquationCases.call 1 x x := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.checked
theorem changed :
    let d := (query (property true)).declaration
    replay rules d before = false ∧
    replay rules d {before with version := 6} = false ∧
    replay rules d {before with version := 6, equation :=
      ⟨before.equation.left,EquationCases.call 1 x (EquationCases.call 2 x (.leaf (.number 1)))⟩} =
      true := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.checked
theorem missing :
    let q := query (property false)
    let denied := gate (A := Declaration) fun _ => false
    let run := fun form => openAt rules (callerAt root) {q with declaration := ⟨3,form⟩}
    run .runtime = .error () ∧ run .permission = .error () ∧
    run .trustedSignature = .error () ∧ run .incomplete = .error () ∧
    openAt {rules with typing := denied} (callerAt root) q = .error () ∧
    openAt {rules with totality := denied} (callerAt root) q = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.checked
theorem obligation :
    let zero := Expr.leaf (.number 0)
    let one := Expr.leaf (.number 1)
    let q := query ⟨5,2,.direct,EquationCases.binary 1 (.leaf (.number 0)) (.leaf (.number 0))⟩
    let site := {q with
      args := fun _ i => if i.val = 0 then one else x
      context := fun n => {goal n with
        application := fun a => if h : 0 < n then decide (a ⟨0,h⟩ = zero) else false}}
    openAt rules (callerAt root) site = .error () := rfl

-- spec: logic.unfold.checked
theorem computation (n : Nat) :
    openAt rules (callerAt root) (query ⟨5,1,.direct,.slot 0⟩) =
      .ok ⟨3,5,⟨.app (.leaf (.name 3)) x,x⟩⟩ ∧
    (n = n ∧ (1 = 2 ∨ 2 ≤ 3)) ∧ 2 + 5 = 7 :=
  ⟨rfl,⟨rfl,.inr (by decide)⟩,rfl⟩

-- spec: logic.unfold.checked
theorem supplied :
    ScopeSearch.visible .compute [x] = [] ∧ ¬ ∀ v : Expr → Bool, v x = true :=
  ⟨rfl,fun all => Bool.noConfusion (all fun _ => false)⟩

-- spec: logic.unfold.checked
theorem unopened :
    ScopeReduction.reduce (.call (.leaf (.name 3)) x) = none ∧
    Expr.app (.leaf (.name 3)) x ≠ x := ⟨rfl,by decide⟩

-- spec: logic.unfold.checked
theorem wrong_sum :
    openAt rules (callerAt root) (query ⟨5,1,.direct,.slot 0⟩) =
      .ok ⟨3,5,⟨.app (.leaf (.name 3)) x,x⟩⟩ ∧ 2 + 5 ≠ 8 :=
  ⟨rfl,by decide⟩

end Reference.Validity.CheckedCases
