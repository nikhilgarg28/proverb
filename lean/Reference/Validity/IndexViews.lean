import Reference.Validity.IndexCases
import Reference.Validity.ContractRequirements

/-! Several older fixtures attributed to gen.trait.logical use logical
members of a trait with zero indices. Exercise that boundary separately.
A dictionary ID includes its receiver and type arguments. Even two
receivers modeled by Nat have distinct generic member applications. -/
namespace Reference.Validity.IndexViews
open IndexCases WitnessRoute IndexRoute ContractExamples

-- spec: gen.trait.logical
def empty (env : List Nat) :=
  useStage direct env (fun _ => []) (IndexNormal.stage (id : Nat → Nat)) []

-- spec: gen.trait.logical
def atSlot (env : List Nat) (i : Nat) :=
  ((empty env).check ⟨.argument i,[]⟩).toOption.map fun u => u.source.witness

-- spec: gen.trait.logical core.check.evidence
theorem preserves (env : List Nat) (i : Nat) : atSlot env i = env[i]? := by
  simp only [atSlot,empty,useStage,IndexUse.stage,Stage.thenDo,IndexRoute.stage,
    Stage.ofDecision,IndexRoute.read,resolve,start,follow]
  cases env[i]? <;> rfl

-- spec: gen.trait.logical
theorem waiting :
    atSlot [] 0 = none ∧ atSlot [32] 0 = some 32 ∧
    (empty [32]).check first = .ok ⟨⟨32,[]⟩,[]⟩ ∧
    (empty [32]).check ⟨.supplied 32,[]⟩ = .ok ⟨⟨32,[]⟩,[]⟩ ∧
    (∀ x : Nat, (id x) = x) := ⟨rfl,rfl,rfl,rfl,fun _ => rfl⟩

-- spec: gen.trait.logical
theorem mixed :
    atSlot [10,32] 1 = some 32 ∧ atSlot [10,32] 0 = some 10 ∧
    atSlot [32,1] 1 = some 1 ∧ atSlot [32,1] 0 = some 32 ∧
    atSlot [11,12] 1 = some 12 ∧ atSlot [11,12] 0 = some 11 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- spec: gen.trait.logical
def receiverFact (env : List Nat) (slot arg : Nat) :=
  (atSlot env slot).map fun k => (k,arg,arg)

-- spec: gen.trait.logical
theorem interleaved (x y : Nat) :
    receiverFact [32,64] 1 y = some (64,y,y) ∧
    receiverFact [32,64] 0 x = some (32,x,x) ∧
    receiverFact [32,64] 0 x ≠ receiverFact [32,64] 1 y ∧
    [receiverFact [32,64] 1 y,receiverFact [32,64] 0 x] ≠
      [receiverFact [32,64] 0 x,receiverFact [32,64] 1 y] := by
  have ne : some (32,x,x) ≠ some (64,y,y) :=
    fun h => (by decide : (32 : Nat) ≠ 64) (congrArg Prod.fst (Option.some.inj h))
  exact ⟨rfl,rfl,ne,fun eq => ne (List.cons.inj eq).1.symm⟩

-- spec: gen.trait.logical
theorem own (x : Nat) :
    receiverFact [32] 0 x = some (32,x,x) ∧
    receiverFact [32] 0 x = receiverFact [9,32] 1 x ∧
    accepted env (basic 0 1 .self (.part (app2 11 (.bound 0) (.bound 1))))
      (basic 7 8 (ty 32) (.part (app2 11 (.bound 7) (.bound 8)))) = true ∧
    (∀ (P : Nat → Nat → Prop), P x x → P x x) :=
  ⟨rfl,rfl,rfl,fun _ h => h⟩

-- spec: gen.trait.logical
theorem concrete :
    let d := parameter (.projection 7 (ty 32))
    let unknown := {env with context.selfType := .leaf (.typeName 81)}
    accepted unknown d (parameter (ty 0)) = true ∧
    accepted unknown (parameter (.projection 7 .self)) (parameter (ty 0)) = false :=
  ⟨rfl,rfl⟩

-- spec: gen.trait.logical
def output (ks : List Nat) (slot : Nat) :=
  (atSlot ks slot).bind fun k =>
    if k = 32 then some 1 else if k = 64 then some 0 else none

-- spec: gen.trait.logical
theorem family :
    output [32,64] 0 = some 1 ∧ output [32,64] 1 = some 0 ∧
    output [32,64] 0 ≠ output [32,64] 1 ∧
    output [32] 0 ≠ some 0 ∧ output [64] 0 ≠ some 1 ∧
    (WitnessBinding.instantiate direct [32,64] [first]).bind (fun ks => output ks 0) =
      output [32,64] 0 := ⟨rfl,rfl,by decide,by decide,by decide,rfl⟩

-- spec: gen.trait.logical
theorem arity :
    EquationPattern.solve (EquationPattern.head 0 5)
      (.app (.leaf (.name 5)) (.leaf (.number 7))) = none ∧
    (EquationPattern.solve (EquationPattern.head 0 5) (.leaf (.name 5))).isSome = true :=
  ⟨rfl,rfl⟩

-- spec: gen.trait.logical
theorem observers :
    let test := IndexNormal.check (id : Nat × Nat → Nat × Nat)
    test ((1,0),(2,0)) = .error () ∧ test ((1,0),(1,1)) = .error () ∧
    test ((1,0),(1,0)) = .ok () ∧
    ¬ (∀ p : Nat × Nat, p.1 = p.2) :=
  ⟨rfl,rfl,rfl,fun h => Nat.noConfusion (h (0,1))⟩

end Reference.Validity.IndexViews
