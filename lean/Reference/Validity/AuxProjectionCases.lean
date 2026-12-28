import Reference.Validity.AuxAbstract
import Reference.Validity.AuxMixed

/-! The four RFC 0183 cases use the exact types of the two declared requirements. The last case ranges over all choices of the second component's mutable demand, with explicit witnesses for a change in the first projection. -/
namespace Reference.Validity.AuxProjectionCases
open AuxLookup AuxTuple AuxCases AuxMixed AuxAbstract AuxRender
open PermissionType

-- spec: ops.using.needs
def pair := mix AuxCases.read group

-- spec: ops.using.needs
theorem known_types :
    known.check pair = .ok (unit,journal) ∧
    AuxTuple.held pair = .tuple [unit,unit] := by
  simp only [known,project,AuxNormalize.normalize,AuxSides.gather,components,pair,mix,demand,
    AuxCases.read,group,env,ty,List.flatMap_cons,List.flatMap_nil,AuxSides.sides,
    PermissionParts.parts,List.map_nil]
  exact ⟨rfl,rfl⟩

-- spec: ops.using.needs
theorem one_mutable : (supply pair).check AuxCases.supplied = .ok write.loans := by
  have h : project pair = (unit,journal) := Except.ok.inj known_types.1
  rw [supply,h]
  exact AuxMixed.mixed.2

-- spec: ops.using.needs
def shared : MergedSide.Frame :=
  ⟨⟨[⟨7,true,ty 1⟩],fun k _ => decide (k = .shared)⟩,[]⟩

-- spec: ops.using.needs
theorem shared_only : (supply pair).check shared = .error () := by
  have h : project pair = (unit,journal) := Except.ok.inj known_types.1
  rw [supply,h]
  simp only [AuxTuple.stage,Stage.ofDecision,AuxTuple.resolve,positions,combined,
    AuxTuple.held,components,pair,mix,demand,env,group,AuxCases.read,ty,unit,journal,
    BorrowParts.requests,BorrowParts.expand,List.map_nil,List.map_cons]
  rfl

-- spec: ops.using.needs
def vary (u : Ty) : Tuple :=
  ⟨⟨journal,unit,unit⟩,⟨unit,u,unit⟩,[]⟩

-- spec: ops.using.needs
def query (f : Nat → Ty) : Query := ⟨19,.shared,fun n => vary (f n)⟩

-- spec: ops.using.needs
theorem distinct {f : Nat → Ty} (first : f i = journal) (second : f j = unit) :
    atCase (query f) i ≠ atCase (query f) j := by
  simp only [atCase,query,value,vary,AuxNormalize.normalize,AuxSides.gather,components,
    List.flatMap_cons,List.flatMap_nil,first,second,journal,unit,AuxSides.sides,
    PermissionParts.parts,List.map_nil]
  intro bad; cases bad

-- spec: ops.using.needs
theorem still_abstract {f : Nat → Ty} (first : f i = journal) (second : f j = unit)
    (e : Evidence (query f)) :
    AuxAbstract.stage.check ⟨query f,e⟩ = .ok (.projection 19 .shared) ∧
    (constraint ⟨query f,e⟩).check [[1]] = .error () :=
  cannot_guess (x := ⟨query f,e⟩) (distinct first second) _

-- spec: ops.using.needs
def sample (i : Nat) := if i = 0 then journal else unit

-- spec: ops.using.needs
def unresolved : AuxAbstract.Input := ⟨query sample,.different 0 1
  (distinct (f := sample) (i := 0) (j := 1) rfl rfl)⟩

-- spec: ops.using.needs
theorem delayed :
    AuxAbstract.stage.check unresolved = .ok (.projection 19 .shared) ∧
    (constraint unresolved).check [[1]] = .error () ∧
    (constraint unresolved).check [[]] = .error () :=
  ⟨rfl,rfl,rfl⟩

-- spec: ops.using.needs
theorem duplicate_sides :
    AuxNormalize.stage.check ⟨[3,2,3,4,1],[[],[1,1],[2],[1,1]]⟩ =
      .ok ⟨[3,4],[[1,1],[2]]⟩ := rfl

-- spec: ops.using.needs
theorem nesting :
    AuxRender.stage.check ⟨[2,3],[[1,1],[4],[5]]⟩ =
      .ok (.tuple [atom 2,atom 3],.merged (.tuple [atom 1,atom 1]) (.merged (atom 4) (atom 5))) :=
    rfl

end Reference.Validity.AuxProjectionCases
