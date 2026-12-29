import Reference.Validity.ScopeCases
import Reference.Validity.WrittenExamples

/-! Directional access and lexical lifetime examples after resolution
of the original path, including aliases. The proof of the original
goal may be returned. A nested grant has no representation in its type. -/
namespace Reference.Validity.ScopeNames
open NameCases (caller root child request)
open DependencyCases (callerAt owner)
open StrategyEncoding (presentation encode)
open NameExamples (env)
open StrategyCases (x y)
open WrittenExamples (one first same wantEq)
open WrittenStrategy (run)
open ScopeCases (initial p boundary)

-- spec: logic.unfold.scope logic.unfold.privacy
def localPath : NameGrant.Path :=
  ⟨7,1,true,.definition ⟨root,.member owner⟩ (some ⟨5,1,.direct,.slot 0⟩)⟩

-- spec: logic.unfold.scope logic.unfold.privacy
theorem receiver :
    run (callerAt root) presentation env (wantEq 1 x) (request [localPath]) = .ok (same x) ∧
    run caller presentation env (wantEq 1 x) (request [localPath]) =
      .error (.unavailable 7) := ⟨rfl,rfl⟩

-- spec: logic.unfold.scope logic.unfold.privacy
theorem paths :
    let down := NameGrant.Path.mk 1 1 true
      (.definition ⟨child,.free⟩ (some ⟨1,1,.direct,.slot 0⟩))
    run caller presentation env (wantEq 1 x) (request [first]) = .ok (same x) ∧
    run ⟨child,none⟩ presentation env (wantEq 1 x) (request [first]) = .ok (same x) ∧
    run caller presentation env (wantEq 1 x) (request [down]) = .error (.unavailable 1) ∧
    run ⟨⟨0,[2]⟩,none⟩ presentation env (wantEq 1 x) (request [down]) = .error (.unavailable 1) ∧
    run ⟨⟨1,[]⟩,none⟩ presentation env (wantEq 1 x) (request [first]) =
      .error (.unavailable 1) := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.scope
def propPath : NameGrant.Path :=
  ⟨5,8,true,.definition ⟨root,.member owner⟩
    (some ⟨1,1,.direct,.app (.app (.leaf (.form 2)) (.slot 0)) (.slot 0)⟩)⟩

-- spec: logic.unfold.scope
theorem passed :
    run (callerAt root) presentation env ⟨one 8 x,[]⟩ (request [propPath]) = .ok (same x) ∧
    ProofBlock.run initial.frame .transparent [encode (one 8 x)] (.exit (boundary p) (.take 0)) =
      .ok p ∧
    ProofBlock.run initial.frame .transparent [] (.take 0) = .error () ∧
    run (callerAt root) presentation env ⟨one 8 x,[]⟩ (request []) = .ok ⟨one 8 x,[]⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.scope
theorem changed :
    let live := {boundary (encode (one 8 y)) with live := fun _ => true}
    ProofBlock.run initial.frame .transparent [encode (one 8 x)] (.exit live (.take 0)) =
      .error () ∧
    ProofBlock.run initial.frame .transparent [encode (one 8 y)] (.exit live (.take 0)) =
      .ok (encode (one 8 y)) := ⟨rfl,rfl⟩

-- spec: logic.unfold.scope logic.decide.known
theorem exceptions :
    let d := ScopeReduction.decideValue
    d (.equality (.constructor .derived 2 1 1 (.number 3 3))) = some true ∧
    d (.equality (.constructor .library 2 0 1 (.unknown 7))) = some false ∧
    d (.equality (.constructor .written 2 0 1 (.number 3 4))) = none ∧
    d (.equality (.constructor .derived 2 1 1 (.unknown 7))) = none := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.scope
theorem nested :
    let inner := EquationCases.x
    let body : EquationPattern.Pattern 1 := .app (.leaf (.name 8)) (.slot 0)
    let red := ScopeReduction.reduce
    red (.beta body inner) = some p ∧ red (.letIn inner body) = some p ∧
    red (.arm (fun tag => if tag = 5 then body else .slot 0) 5 (fun _ => inner)) = some p ∧
    red (.unknownMatch p) = none ∧ red (.call (.leaf (.name 8)) inner) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.ScopeNames
