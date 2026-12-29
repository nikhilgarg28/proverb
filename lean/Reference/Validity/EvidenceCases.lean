import Reference.Validity.CheckedCases

/-! Dependency fragments of the package examples. A proof or body
needed as evidence is a strict edge. In particular, even a smaller
argument cannot authorize opening the definition being checked. -/
namespace Reference.Validity.EvidenceCases
open CheckedBody CheckedCases EvidenceOrder
open DependencyCases (property)
open SignatureOrder (Link project)
open StrategyCycle (Edge)

-- spec: logic.unfold.checked
def source : Declaration := (query (property false)).declaration

-- spec: logic.unfold.checked
def supply (edges : List Edge) :=
  release {rules with edges := edges} source

-- spec: logic.unfold.checked
theorem self :
    supply [⟨3,3,.opening⟩] = .error () ∧
    supply [⟨3,3,.call⟩] = .ok (property false) := ⟨rfl,rfl⟩

-- spec: logic.unfold.checked
theorem evidence :
    supply [⟨4,3,.opening⟩,⟨3,4,.opening⟩] = .error () ∧
    supply [⟨4,3,.opening⟩,⟨3,4,.call⟩] = .error () ∧
    supply [⟨4,3,.opening⟩,⟨3,2,.call⟩,⟨2,4,.opening⟩] = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.checked
theorem signature :
    let openLaw := Link.opens (.signature 4) 15 3
    let ds := [openLaw,.read true 3 4]
    SignatureCycles.inspect ds = .error openLaw ∧
    circular (ds.map project) = true := ⟨rfl,rfl⟩

-- spec: logic.unfold.checked
theorem strategy :
    supply [⟨3,2,.name⟩,⟨2,1,.call⟩,⟨1,3,.run⟩] = .error () ∧
    supply [⟨3,1,.run⟩,⟨1,3,.call⟩] = .error () ∧
    supply [⟨3,1,.name⟩,⟨1,3,.call⟩] = .error () := ⟨rfl,rfl,rfl⟩

-- spec: logic.unfold.checked
theorem pending :
    let edges : List Edge := [⟨3,2,.call⟩,⟨2,1,.opening⟩,⟨1,0,.opening⟩]
    let attempt := fun k =>
      release {rules with edges := edges, prior := gate fun i => decide (i ≠ k)} source
    circular edges = false ∧ attempt 1 = .error () ∧ attempt 0 = .error () ∧
    attempt 2 = .ok (property false) ∧ attempt 8 = .ok (property false) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Reference.Validity.EvidenceCases
