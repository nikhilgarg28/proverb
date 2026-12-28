import Reference.Validity.BorrowCases
import Reference.Validity.BorrowBlock

namespace Reference.Validity.BorrowExamples
open BorrowCases BorrowPaths BorrowWritten BorrowParts BorrowFields BorrowBlock PermissionType

-- spec: perm.tuple.parts
def pair : Header := (.exclusive,.tuple [journal,cache])

-- spec: perm.tuple.parts
def atPlace (p : Nat) : MergedPlace.Path := [.slot p]

-- spec: perm.tuple.parts
def actual (t : Ty) (p : Nat) : Operand := ⟨(.exclusive,t),[atPlace p]⟩

-- spec: perm.tuple.parts
theorem whole :
    lend pair (.whole pair (atPlace 3)) = .ok [⟨pair,[atPlace 3]⟩] :=
  (lent ..).mpr .whole

-- spec: perm.tuple.parts
theorem group :
    let xs := [actual journal 1,actual cache 2]
    lend pair (.group xs) = .ok xs := by
  apply (lent ..).mpr
  apply Lends.group
  simp [expected,components,pair,journal,cache,actual]

-- spec: perm.tuple.parts
theorem reordered :
    lend pair (.group [actual cache 2,actual journal 1]) = .error () := by
  simp [lend,exact_signature,expected,components,pair,journal,cache,actual]

-- spec: perm.tuple.parts
theorem separate (p q : Nat) :
    BorrowReserve.check [actual journal p,actual journal q] = true ↔ p ≠ q := by
  simp [BorrowReserve.check,BorrowReserve.free,actual,atPlace,MergedPlace.separate,MergedPlace.slots]

-- spec: perm.tuple.parts
theorem reserved :
    let h : Header := (.exclusive,journal)
    BorrowBlock.run atPlace (direct [(2,journal),(1,journal)])
      [(h,none),(h,some (.whole h (atPlace 2)))] =
      .ok ⟨[none,some [actual journal 2]],[(⟨0,.exclusive,[],1⟩,.ordinary 1)]⟩ := by
  simp only [BorrowBlock.run,List.mapM_cons,prepare,lend,↓reduceIte,
    omitted,List.map_cons,List.map_nil,remaining,block,requests,journal,expand]
  rfl

-- spec: perm.tuple.parts perm.merged
theorem held_side :
    let h : Header := (.exclusive,journal)
    BorrowBlock.run atPlace (owner [] [[(2,journal)],[(1,journal)]])
      [(h,none),(h,some (.whole h (atPlace 2)))] =
      .ok ⟨[none,some [actual journal 2]],[(⟨0,.exclusive,[],1⟩,.projection 9 1 1)]⟩ := by
  simp only [BorrowBlock.run,List.mapM_cons,prepare,lend,↓reduceIte,
    omitted,List.map_cons,List.map_nil,remaining,block,requests,journal,expand]
  rfl

-- spec: perm.tuple.parts
theorem parts_in_body (d : Definitions) (j : Nat)
    (eq : d j = .tuple [.tuple [journal,.tuple []],cache,journal]) :
    (body d).check (.atom (.associated j)) = .ok [journal,cache,journal] := by
  rw [body,searched]
  refine ⟨_,.member,?_⟩
  apply (exposed ..).mp
  simp [eq,components,journal,cache]

-- spec: perm.tuple.parts
theorem abstract_part (k : Nat) :
    BorrowCases.run (direct [(5,.atom (.permission k))])
      [(.exclusive,.tuple [.atom (.permission k)])] = .ok [.ordinary 5] := by
  simp only [BorrowCases.run,block,requests,expand,List.map_cons,List.map_nil]
  simp only [BorrowCall.call,Stage.thenDo,BorrowSource.pipeline,BorrowSequence.stage,
    Stage.ofDecision,BorrowSequence.scan,BorrowSearch.pick,BorrowSearch.scope,direct,shelf,
    List.map_cons,List.map_nil,List.find?_cons,BorrowSearch.atKey,fields,under,List.append_nil,decide_true]
  rfl

-- spec: perm.tuple.parts
theorem unmarked (n : Nat) :
    BorrowCases.run (direct []) [(.exclusive,.tuple [PermissionParts.need false n,journal])] =
      .error (.inl (.inr ())) ∧
    BorrowCases.run (direct [(5,journal)])
      [(.exclusive,.tuple [PermissionParts.need false n,journal])] = .ok [.ordinary 5] := by
  simp only [BorrowCases.run,block,requests,PermissionParts.need,journal,expand,List.map_cons,
    List.map_nil,Bool.false_eq_true,↓reduceIte]
  exact ⟨rfl,rfl⟩

-- spec: perm.tuple.parts
theorem nested_type :
    ¬ ∃ t, PermissionNotation.compare (.tuple []) (.tuple [.tuple [],.tuple []]) = .ok t := by
  simp only [PermissionNotation.compared]
  rintro ⟨_,bad,_⟩; cases bad

-- spec: perm.tuple.parts
theorem other_type :
    ¬ ∃ t, PermissionNotation.compare (.tuple []) (.tuple [.tuple [],journal]) = .ok t := by
  simp only [PermissionNotation.compared]
  rintro ⟨_,bad,_⟩; cases bad

-- spec: perm.tuple.parts perm.lookup.normalize perm.merged
theorem agreement (d : Definitions) (q : Request) (k : UnitOperand.Borrow)
    (xs : List Part) (ys : List Ty)
    (atCall : (BorrowParts.pipeline d k).check q = .ok xs)
    (inBody : (body d).check q = .ok ys) :
    xs.map Prod.snd = ys.flatMap PermissionParts.parts := by
  rw [BorrowParts.pipeline,searched] at atCall
  rw [body,searched] at inBody
  obtain ⟨t,ht,hx⟩ := atCall
  obtain ⟨u,hu,hy⟩ := inBody
  have e := ((resolved ..).mpr ht).symm.trans ((resolved ..).mpr hu)
  subst u
  rw [← (exposed ..).mpr hy,same_parts]
  exact keys hx

end Reference.Validity.BorrowExamples
