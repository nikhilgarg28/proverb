import Reference.Validity.OpeningScope
import Reference.Validity.DependencyCases

/-! A public Pair with one possibly hidden field. The comparison
uses names 5 and 6 for the fields. An exported equation mentions both,
even though its outer statement names only the comparison. -/
namespace Reference.Validity.PrivacyCases
open OpeningAccess OpeningAudience OpeningScope VisibleOpening EquationPattern
open DependencyCases (ordered comparison ordering)
open NameCases (root child)

-- spec: logic.unfold.privacy mod.vis.fields
def publicGate : Gate := ⟨.everywhere,.everywhere⟩

-- spec: logic.unfold.privacy mod.vis.signature mod.vis.fields
def hide (h : Home) : Policy
  | .name 6 => ⟨.everywhere,.within h⟩
  | _ => publicGate

-- spec: logic.unfold.privacy mod.vis.fields
def contextAt (site owner : Home) : Scope := ⟨⟨site,none⟩,hide owner,[]⟩

-- spec: logic.unfold.privacy mod.vis.fields
theorem local_field (p : Position) :
    canWrite (contextAt root root) ⟨p,6,true⟩ = true ∧
    canWrite (contextAt child root) ⟨p,6,true⟩ = true := ⟨rfl,rfl⟩

-- spec: logic.unfold.privacy mod.vis.fields
theorem outside (p : Position) :
    canWrite (contextAt root child) ⟨p,6,true⟩ = false ∧
    canWrite (contextAt ⟨0,[2]⟩ child) ⟨p,6,true⟩ = false ∧
    canWrite (contextAt root child) ⟨p,5,false⟩ = false := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.privacy mod.vis.fields mod.vis.signature
theorem container :
    let g := Gate.mk (.within root) .everywhere
    access g ⟨1,[]⟩ = false ∧ access g child = true ∧
    exposes (effective g) ⟨.everywhere,.within root⟩ = true ∧
    exposes (effective g) ⟨.everywhere,.within child⟩ = false := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.unfold.privacy mod.vis.signature logic.unfold.signature
theorem private_field :
    inspect (hide root) [.everywhere] DependencyCases.exported = .error () ∧
    inspect (hide root) [.within child,.everywhere] DependencyCases.exported = .error () ∧
    inspect (hide root) [.within root] DependencyCases.exported =
      .ok (PublishedOpening.publish DependencyCases.exported).1 := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.privacy logic.unfold.signature
theorem other_crate :
    let env := fun _ : Atom => publicGate
    let c : Scope := ⟨⟨⟨1,[]⟩,none⟩,env,[]⟩
    let e := EquationCases.call 1 ordering.equation.left comparison
    let law := PublishedOpening.Interface.mk e e
    inspect env [.everywhere] DependencyCases.exported = .ok law ∧
    acquire c (.lemma true 8 law) = .ok (extend c (.lemma 8 law)) ∧
    obtainFact (extend c (.lemma 8 law)) (.definition true ordered) = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.privacy
theorem statement :
    let c := contextAt ⟨1,[]⟩ root
    let e := EquationCases.call 1 EquationCases.x EquationCases.x
    let law := PublishedOpening.Interface.mk e e
    inspect (hide root) [.everywhere] (.plain e) = .ok law ∧
    obtainFact c (.lemma true 8 law) = .ok (.lemma 8 law) ∧
    canWrite (extend c (.lemma 8 law)) ⟨.helper,6,true⟩ = false :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.privacy
def identityCall (home : Home) : OpeningRecord.Request :=
  ⟨3,⟨home,.free⟩,⟨1,1,.direct,.slot 0⟩,EquationCases.goal 1,fun _ => EquationCases.x⟩

-- spec: logic.unfold.privacy
theorem client :
    let c := contextAt ⟨1,[]⟩ root
    let e := EquationCases.call 1 (.app (.leaf (.name 3)) EquationCases.x) EquationCases.x
    let law := PublishedOpening.Interface.mk e e
    obtainFact c (.lemma true 4 law) = .ok (.lemma 4 law) ∧
    canWrite (extend c (.lemma 4 law)) ⟨.method,3,true⟩ = true ∧
    obtainFact (extend c (.lemma 4 law)) (.definition true (identityCall root)) =
      .error () := ⟨rfl,rfl,rfl⟩

end Reference.Validity.PrivacyCases
