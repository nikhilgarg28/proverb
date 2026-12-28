import Reference.Validity.DefaultSchedule
import Reference.Validity.GenericAccess
import Reference.Validity.BodyCases

namespace Reference.Validity.DefaultCases
open GenericAccess GenericBody EquationPattern
open NameCases (root child)
open BodyCases (decl)
open DependencyCases (before property owner)
open EquationCases (x goal)
open DefaultBody (prepare)

-- spec: logic.unfold.defaults
def definition : DefaultBody.Declaration :=
  ⟨root,42,[.slot 0],[⟨⟨3,[.slot 0],[.app (.leaf (.name 5)) (.slot 0)]⟩,
    some (.leaf (.number 8))⟩],.app (.leaf (.name 3)) (.slot 0)⟩

-- spec: logic.unfold.defaults
theorem contract :
    let self := Expr.leaf (.localId 42)
    prepare definition = ⟨⟨root,none⟩,self,[self],[⟨3,[self],[.app (.leaf (.name 5)) self]⟩],
      .app (.leaf (.name 3)) self⟩ := rfl

-- spec: logic.unfold.defaults
theorem repeated :
    let run := fun i => Except.ok (ε := Unit) (DefaultSchedule.job (fun _ => definition) i)
    let init := DefaultSchedule.start (A := DefaultBody.Job) [3,3,3]
    let after := SignatureSchedule.save init (.logical 3) (prepare definition)
    SignatureSchedule.fire [] run (.logical 3) init = .advance after ∧
    after.todo = [] ∧ SignatureSchedule.fire [] run (.logical 3) after = .blocked :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.defaults
def logicFn (rhs : Pattern 1) : Instance :=
  ⟨⟨5,1,.direct,rhs⟩,.leaf (.typeName 2),[],fun _ => x,goal 1⟩

-- spec: logic.unfold.defaults
def surface (s : DefaultAccess.Source) : Call :=
  ⟨⟨.leaf (.typeName 2),[]⟩,true,true,[⟨3,s,some (logicFn (EquationCases.binary 1 (.slot 0) (.slot 0)))⟩]⟩

-- spec: logic.unfold.defaults
def member := BodySite.Place.member (decl root 1 none)

-- spec: logic.unfold.defaults
def supplied := DefaultAccess.Source.supplied (decl root 2 (some 55))

-- spec: logic.unfold.defaults
theorem abstract_default :
    check (.traitDefault root) .development (surface .evidence) = .error () ∧
    check (.traitDefault root) .development (surface supplied) = .error () ∧
    check (.traitDefault root) (.release owner) (surface (.inherited 3)) = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.defaults
theorem inheritance :
    check member .development (surface (.inherited 3)) = .error () ∧
    check member .development (surface supplied) = .ok before ∧
    check member .development (surface (.supplied (decl child 2 (some 55)))) = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.defaults
theorem wrapper :
    let call := Expr.app (.leaf (.name 3)) x
    let wrap := Call.mk ⟨.leaf (.typeName 2),[]⟩ true true
      [⟨4,supplied,some (logicFn (.app (.leaf (.name 3)) (.slot 0)))⟩]
    check member .development wrap = .ok ⟨4,5,⟨.app (.leaf (.name 4)) x,call⟩⟩ ∧
    ScopeReduction.reduce (.call (.leaf (.name 3)) x) = none ∧
    check member .development (surface (.inherited 3)) = .error () := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.defaults
theorem proof_body :
    let value := logicFn (.leaf (.form 88))
    let q := fun src => Call.mk ⟨.leaf (.typeName 2),[]⟩ true true [⟨3,src,some value⟩]
    let r := OpeningRecord.Receipt.mk 3 5 ⟨.app (.leaf (.name 3)) x,.leaf (.form 88)⟩
    BodySite.atPath (.free root) ⟨.alias 21 .original,input (q (.free root))⟩ = .ok r ∧
    check member .development (q supplied) = .ok r := ⟨rfl,rfl⟩

-- spec: logic.unfold.defaults logic.unfold.signature
theorem trait_signature :
    let frame := {SignatureCases.member with owner := .traitMember}
    SignatureCall.openAt frame SignatureCases.site DependencyCases.ordering.equation.left = none ∧
    SignatureCall.openAt frame {SignatureCases.site with supply := none}
      DependencyCases.ordering.equation.left = none := ⟨rfl,rfl⟩

end Reference.Validity.DefaultCases
