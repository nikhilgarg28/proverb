import Reference.Validity.ContractPair

/-! A signature mismatch is separated from malformed or inaccessible
input. Only an aligned, legally restated pair can yield a body job.
Success retains the original, the published implementation signature
and the goal, so subsequent stages can use the appropriate view. -/
namespace Reference.Validity.ContractCheck
open ContractSyntax ContractPair OverrideContract

-- spec: gen.trait.contract gen.trait.contract.restate
structure Input where
  declared : Schema
  written : Schema

-- spec: gen.trait.contract gen.trait.contract.restate
structure Output where
  pair : Pair
  goal : Contract

-- spec: gen.trait.contract gen.trait.contract.restate
inductive Fault where
  | declaration (e : Sum Unit SignatureEntry.Fault)
  | implementation (e : Sum Unit SignatureEntry.Fault)
  | mismatch

-- spec: gen.trait.contract gen.trait.contract.restate
def check (e : Environment) (q : Input) : Except Fault Output :=
  ((ContractPublish.stage e.context (original e)).check q.declared).mapError Fault.declaration >>=
    fun d =>
  ((ContractPublish.stage e.context (localScope e)).check q.written).mapError Fault.implementation >>=
    fun w =>
  Output.mk ⟨d,w⟩ <$> (ContractPair.check e ⟨d,w⟩).mapError (fun _ => .mismatch)

-- spec: gen.trait.contract gen.trait.contract.restate
def Valid (e : Environment) (q : Input) (y : Output) :=
  (ContractPublish.stage e.context (original e)).valid q.declared y.pair.declared ∧
  (ContractPublish.stage e.context (localScope e)).valid q.written y.pair.written ∧
  Corresponds e y.pair ∧ y.goal = ⟨y.pair.declared.header,strip (SignatureView.view y.pair.written.fields)⟩

-- spec: gen.trait.contract gen.trait.contract.restate
def Rejects (e : Environment) (q : Input) : Fault → Prop
  | .declaration a => (ContractPublish.stage e.context (original e)).rejects q.declared a
  | .implementation a =>
    (∃ d, (ContractPublish.stage e.context (original e)).valid q.declared d) ∧
    (ContractPublish.stage e.context (localScope e)).rejects q.written a
  | .mismatch =>
    ∃ d w, (ContractPublish.stage e.context (original e)).valid q.declared d ∧
      (ContractPublish.stage e.context (localScope e)).valid q.written w ∧
      ¬ Corresponds e ⟨d,w⟩

-- spec: gen.trait.contract gen.trait.contract.restate
theorem accepted (e : Environment) (q : Input) (y : Output) :
    check e q = .ok y ↔ Valid e q y := by
  rcases y with ⟨⟨d,w⟩,g⟩
  simp only [check,bind_ok,map_ok,observed_ok,Stage.accepts,Valid,ContractPair.matched,
    Output.mk.injEq,Pair.mk.injEq]
  constructor
  · rintro ⟨_,a,_,b,_,h,⟨rfl,rfl⟩,rfl⟩; exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩; exact ⟨_,a,_,b,_,h,⟨rfl,rfl⟩,rfl⟩

-- spec: gen.trait.contract gen.trait.contract.restate
theorem rejected (e : Environment) (q : Input) (fault : Fault) :
    check e q = .error fault ↔ Rejects e q fault := by
  simp only [check,Rejects,← Stage.accepts,← Stage.errors,← ContractPair.denied _ _ ()]
  cases fault <;>
    cases (ContractPublish.stage e.context (original e)).check q.declared <;>
    simp [Except.mapError,Except.bind,Bind.bind] <;>
    cases (ContractPublish.stage e.context (localScope e)).check q.written <;>
    simp <;>
    rename_i d w <;> cases ContractPair.check e ⟨d,w⟩ <;>
    simp [Except.map,Functor.map]

-- spec: gen.trait.contract gen.trait.contract.restate
def stage (e : Environment) : Stage Input Output Fault :=
  ⟨Valid e,Rejects e,check e,accepted e,rejected e⟩

-- spec: gen.trait.contract
theorem renamed (e : Environment) (q : Input) (f g : Nat → Nat)
    (hf : ContractNames.Faithful f) (hg : ContractNames.Faithful g) :
    check e ⟨ContractRename.change f q.declared,ContractRename.change g q.written⟩ =
      check e q := by
  simp only [check,ContractPublish.consistent _ _ _ f hf,ContractPublish.consistent _ _ _ g hg]

end Reference.Validity.ContractCheck
