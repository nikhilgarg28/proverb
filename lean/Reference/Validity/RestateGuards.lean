import Reference.Validity.RestateLaws

namespace Reference.Validity.RestateGuards
open ContractAlign ContractSyntax ContractExamples ContractPair
open RestateExamples (source)
open SignatureExamples (atMember)
open EquationPattern

-- spec: gen.trait.contract.restate logic.unfold.privacy
theorem hidden :
    let site := atMember 12 ⟨0,1,.direct,.app (.leaf (.name 6)) (.slot 0)⟩
    let e := {source 4 site with implementation.frame.policy := PrivacyCases.hide NameCases.root}
    let call := Term.app (.rigid (.name 12)) (.bound 0)
    let d := basic 0 1 .self (.part call)
    let w := basic 0 1 .self (.opening site (.part call))
    accepted (source 4 site) d w = true ∧
    result e d w = .error (.implementation (.inr (.exposure .gives))) ∧
    result e w w = .error (.declaration (.inr (.opening 22))) :=
  ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.contract.restate logic.unfold.signature
theorem measured :
    let site := atMember 10 ⟨0,1,.direct,
      .app (.app (.app (.leaf (.form 0)) (.slot 0)) (.leaf (.number 0))) (.leaf (.localId 5))⟩
    let call := Written.part (.app (.rigid (.name 10)) (.bound 0))
    let args := fun t => Schema.mk .runtime [0,1] [] [] []
      [⟨.parameter 0,.part .self⟩,
       ⟨.need 0,.app (.app (.part (.rigid (.name 4))) t) (.part (.rigid (.number 9)))⟩,
       ⟨.output 1,.part (ty 32)⟩,⟨.gives,.app (.part (.app (.rigid (.name 1)) (.bound 1))) t⟩]
    let impl := args (.opening site call)
    accepted (source 4 site) (args call) impl = true ∧
    result env (args call) impl = .error .mismatch :=
  ⟨rfl,rfl⟩

-- spec: gen.trait.contract.restate
def stepSite := atMember 11 ⟨1,3,.direct,SignatureExamples.step⟩

-- spec: gen.trait.contract.restate
def next (last : Term) : Term := .app (app2 11 (.bound 0) (.bound 1)) last

-- spec: gen.trait.contract.restate
def finalSelf : Term := .app (.rigid (.form 3)) (.bound 0)

-- spec: gen.trait.contract.restate
def iterator (f : Written) := basic 0 1 .self f

-- spec: gen.trait.contract.restate
theorem step :
    let e := source 4 stepSite
    let d := iterator (.part (next finalSelf))
    let w := fun t => iterator (.opening stepSite (.part (next t)))
    accepted e d (w finalSelf) = true ∧
    result e d (w (.bound 0)) = .error .mismatch ∧
    result e d (iterator (.part (.app (.rigid (.name 19)) (.bound 1)))) = .error .mismatch :=
  ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.contract.restate
def views (e : Environment) (d w : Schema) :=
  (result e d w).toOption.map fun (a,b) => decide (a = b)

-- spec: gen.trait.contract.restate
theorem clients :
    let e := source 4 stepSite
    let d := iterator (.part (next finalSelf))
    let w := iterator (.opening stepSite (.part (next finalSelf)))
    views e d w = some false ∧ views e d d = some true ∧
    SignatureView.select [⟨⟨.gives,SignatureExamples.invoke SignatureExamples.after⟩,[]⟩]
      (SignatureExamples.instanceAt SignatureExamples.after) .throughBound =
      [⟨.gives,SignatureExamples.invoke SignatureExamples.after⟩] :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.RestateGuards
