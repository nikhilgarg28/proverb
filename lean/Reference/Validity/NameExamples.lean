import Reference.Validity.NameCases
import Reference.Validity.EquationPremise
import Reference.Validity.RunAttempts

/-! Follow the resolved path into the existing equation matcher and
the open-and-split strategy. A definition contributes a body version
even before any particular instance is used. -/
namespace Reference.Validity.NameExamples
open NameCases NameGrant NameEffect NameList
open EquationCases EquationPattern
open RunCases (perms compiler)

-- spec: logic.strategy.names logic.strategy.equation
def env : Environment := fun u => goal (arity u)

-- spec: logic.strategy.names logic.strategy.equation
def appendBody : Body := ⟨4,2,.structural 0,casesOnList 7⟩

-- spec: logic.strategy.names logic.strategy.equation
def appendPath : Path := ⟨3,7,true,.definition ⟨root,.free⟩ (some appendBody)⟩

-- spec: logic.strategy.names logic.strategy.equation logic.unfold.dependencies
theorem generic :
    let u := Grant.definition 7 appendBody
    let t := call 7 nil x
    select caller (request [appendPath]) = .ok [u] ∧
    use env u t = some ⟨7,some (7,4),⟨t,EquationCases.opened 7 nil x⟩⟩ ∧
    use env u (call 7 x nil) = none ∧ bodies [u] = [(7,4)] := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.strategy.names logic.strategy.equation
def appendNilLaw : Statement :=
  ⟨1,.same (binary 7 (.slot 0) (.leaf (.ctor 0))) (.slot 0),[]⟩

-- spec: logic.strategy.names logic.strategy.equation logic.unfold.dependencies
theorem lemma :
    let u := Grant.lemma 9 appendNilLaw
    let t := call 7 (call 7 x nil) nil
    select caller (request [⟨4,9,true,.lemma false appendNilLaw⟩]) = .ok [u] ∧
    use env u t = some ⟨9,none,⟨t,call 7 x nil⟩⟩ ∧
    use env u (call 7 x nil) = some ⟨9,none,⟨call 7 x nil,x⟩⟩ ∧ bodies [u] = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.strategy.names logic.strategy.equation
def conditionalLaw : Statement :=
  ⟨2,.same (binary 3 (.slot 0) (.slot 1)) (.slot 0),[binary 4 (.slot 0) (.slot 1)]⟩

-- spec: logic.strategy.names logic.strategy.equation
def bounded : Environment := fun u =>
  {env u with check := EquationPremise.bounded.check}

-- spec: logic.strategy.names logic.strategy.equation
theorem premise (a : Nat) (fact : a < 5) (f : Nat → Nat) :
    let u := Grant.lemma 12 conditionalLaw
    let t := call 3 x EquationPremise.nine
    select caller (request [⟨2,12,true,.lemma false conditionalLaw⟩]) = .ok [u] ∧
    use env u t = none ∧ use bounded u t = some ⟨12,none,⟨t,x⟩⟩ ∧ f (min a 9) = f a :=
  ⟨rfl,rfl,rfl,EquationPremise.of_both f a fact⟩

-- spec: logic.strategy.names logic.strategy.run
def site : NameSite.Context := ⟨caller,14,.run 15,[],8,RunAttempts.want,perms⟩

-- spec: logic.strategy.names logic.strategy.run logic.strategy.equation
theorem forwarded :
    let helper := fun (names : List Grant) (t : Expr) =>
      names.filterMap (fun u => use env u t)
    let code := fun (_ : StrategyGoal.Goal) (ns : List Grant) =>
      StrategyDemand.Program.more (.call ⟨.here,15⟩) fun _ =>
        .more (.builtin ⟨ns.length * 5,0⟩ none) fun _ =>
          .done (some (helper ns (call 7 nil nil)))
    (NameSite.pipeline site (compiler 7) code).check (request [appendPath]) =
      .ok ⟨[⟨7,some (7,4),⟨call 7 nil nil,EquationCases.opened 7 nil nil⟩⟩],⟨perms,[(⟨.here,15⟩,3)]⟩⟩ ∧
    (NameSite.pipeline site (compiler 7) code).check (request []) =
      .ok ⟨[],⟨perms,[(⟨.here,15⟩,3)]⟩⟩ := ⟨rfl,rfl⟩

-- spec: logic.strategy.names logic.strategy.steps logic.strategy.run
def attempt : StrategyRun.Code Grant RunAttempts.Leaves := fun g ns =>
  .more (.builtin ⟨1,0⟩ none) (fun _ =>
    RunAttempts.split (StrategyOpen.openNames (ns.map (step StrategyEncoding.presentation env)) g))

-- spec: logic.strategy.names logic.strategy.steps logic.strategy.run logic.unfold.dependencies
theorem supplied :
    (NameSite.pipeline site (compiler 11) attempt).check (request [path root]) =
      .ok ⟨(RunAttempts.side true,RunAttempts.side false),⟨perms,[(⟨.std,2⟩,3)]⟩⟩ ∧
    bodies [.definition 8 NameCases.maximum] = [(8,3)] := ⟨rfl,rfl⟩

-- spec: logic.strategy.names logic.strategy.steps logic.strategy.run
theorem absent :
    StrategyOpen.openNames [] RunAttempts.want = RunAttempts.want ∧
    (NameSite.pipeline site (compiler 11) attempt).check (request []) =
      .error (.inr (.atStrategy 8 (.noProof RunAttempts.want))) := ⟨rfl,rfl⟩

-- spec: logic.strategy.names logic.strategy.steps
theorem passes :
    let list := [Grant.lemma 9 statement,.definition 8 NameCases.maximum]
    StrategyOpen.openNames (list.map (step StrategyEncoding.presentation env)) RunAttempts.want =
      StrategyOpen.openNames [StrategyCases.maximum] RunAttempts.want := rfl

end Reference.Validity.NameExamples
