import Reference.Validity.ByDispatch
import Reference.Validity.DueCases

/-! Resolved choices from the RFC 0101 and 0144 programs. Here arithmetic
and the ordinary checker return the description checked by StoreCases.
Search and compute fail in this library. Search examples with different
answer functions are in BySearch. -/
namespace Reference.Validity.ByCases
open ByArgument ByLookup DueUse StrategyEvent StrategyGoal StrategyStore
open RunCases (due)
open DueCases (context operation increment)
open StoreCases (proof)
open StrategyCases (x)
open SimplifyCases (ltThree)

-- spec: logic.prove.strategy
def lib : Library Nat Nat :=
  ⟨fun _ => (⟨2,1⟩,some 8),fun _ => (⟨0,0⟩,none),
    fun _ => (⟨2,1⟩,some 8),fun _ _ => (⟨0,0⟩,none)⟩

-- spec: logic.prove.strategy
def visible (k : Finisher) (src : Origin) (v : Typed Nat Nat) : Scope Nat Nat :=
  fun name => if same k name then some (src,v) else none
where
  same : Finisher → Finisher → Bool
    | .check,.check | .compute,.compute | .linear,.linear | .search,.search => true
    | _,_ => false

-- spec: logic.prove.strategy
def run (scope : Scope Nat Nat) :=
  (ByDispatch.stage lib scope (context .body) due).check

-- spec: logic.prove.strategy
def arithmetic : Typed Nat Nat := .logical [.goal] .optionProof (standard lib .linear)

-- spec: logic.prove.strategy
theorem named :
    run (fun _ => none) (.expression ⟨.prove,.postfix,arithmetic⟩) =
      .ok ⟨.body,proof 8⟩ := rfl

-- spec: logic.prove.strategy
theorem proof_closure (f : Proof) :
    choose (N := Nat) (P := Nat) ⟨.prove,.closure true false,.proof f⟩ = .ok (.proof f) ∧
    choose (N := Nat) (P := Nat) ⟨.prove,.closure true false,.contextual f⟩ = .ok (.proof f) := ⟨rfl,rfl⟩

-- spec: logic.prove.strategy
theorem invalid :
    run (fun _ => none) (.expression ⟨.prove,.closure true false,
      .logical [.goal] .goal (standard lib .linear)⟩) = .error (.inl ()) ∧
    run (fun _ => none) (.expression ⟨.prove,.closure false true,arithmetic⟩) =
      .error (.inl ()) := ⟨rfl,rfl⟩

-- spec: logic.prove.strategy
theorem shadow_wrong :
    run (visible .compute .moduleDecl (.logical [.other] .other (standard lib .linear)))
      (.name .prove .compute) = .error (.inl ()) := rfl

-- spec: logic.prove.strategy
theorem supplied :
    let g : Goal := ⟨ltThree x,due.facts⟩
    let param := visible .compute .parameter (.proof (fun _ => some (.ordinary 1)))
    (ByDispatch.stage lib param DueCases.fact g).check (.name .prove .compute) =
      .ok ⟨.body,.ordinary 1⟩ := rfl

-- spec: logic.prove.strategy logic.strategy.run
theorem hole (kind : Omission) :
    let other := visible .check .moduleDecl .other
    run other (.implicitCheck kind) = .ok ⟨.body,proof 8⟩ ∧
    run other (.name .prove .check) = .error (.inl ()) ∧
    run (fun _ => none) (.name .prove .check) = .ok ⟨.body,proof 8⟩ ∧
    run (fun _ => none) (.expression ⟨.prove,.closure true false,
      .logical [.goal] .optionProof (standard lib .check)⟩) = .ok ⟨.body,proof 8⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.prove.strategy logic.strategy.run
theorem no_budget :
    let c := {context .body with compiler := RunCases.compiler 0}
    let decideSlot := (ByDispatch.stage lib (fun _ => none) c due).check
    decideSlot (.implicitCheck .hole) = .ok ⟨.body,proof 8⟩ ∧
    decideSlot (.name .prove .check) =
      .error (.inr (.interrupted (.atStrategy 7 (.interrupted (.limit 0))))) := ⟨rfl,rfl⟩

-- spec: logic.prove.strategy logic.strategy.steps
theorem own_compute :
    let custom : Typed Nat Nat := .logical [.goal] .optionProof (fun g names =>
      StrategyDemand.orElse (standard lib .compute g names) (fun _ => standard lib .linear g names))
    let c := {context .body with compiler := RunCases.compiler 6}
    let localScope := visible .compute .moduleDecl custom
    (ByDispatch.stage lib localScope c due).check (.name .prove .compute) = .ok ⟨.body,proof 8⟩ ∧
    run (fun _ => none) (.name .prove .compute) =
      .error (.inr (.interrupted (.atStrategy 7 (.noProof due)))) := ⟨rfl,rfl⟩

-- spec: logic.prove.strategy
theorem own_search (src : Origin) :
    run (visible .search src arithmetic) (.name .prove .search) = .ok ⟨.body,proof 8⟩ ∧
    run (fun _ => none) (.name .prove .search) =
      .error (.inr (.interrupted (.atStrategy 7 (.noProof due)))) := ⟨rfl,rfl⟩

-- spec: logic.prove.strategy
theorem operation_forms :
    let steps := {lib with linear := fun _ => (⟨2,1⟩,some 10)}
    let fnValue := Typed.logical [.goal] .optionProof (standard steps .linear)
    let offer := (ByDispatch.stage steps (fun _ => none) operation increment).check
    let result := Except.ok (ε := Sum Unit DueUse.Error) (Entry.mk .body (proof 10))
    offer (.name .operation .linear) = result ∧
    offer (.expression ⟨.operation,.postfix,fnValue⟩) = result ∧
    offer (.expression ⟨.operation,.closure true true,fnValue⟩) = result ∧
    offer (.expression ⟨.operation,.closure true false,fnValue⟩) = .error (.inl ()) :=
  ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.ByCases
