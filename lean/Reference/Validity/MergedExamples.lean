import Reference.Validity.MergedPassing
import Reference.Validity.BorrowCases

/-! Witnesses after normalization. Journal, cache and arena stand for
distinct normalized types. The nested examples start at declarations,
so the tests construct the scopes and perform the actual lookup. -/
namespace Reference.Validity.MergedExamples
open BorrowCases (journal cache direct)
open PermissionType BorrowParts MergedFrame MergedUse
open MergedPlace (Path)
open UnitOperand (Borrow)

-- spec: perm.merged
def facts : MergedKind.Facts := ⟨fun _ => true,fun _ => false⟩

-- spec: perm.merged
theorem generic :
    check facts (.generic .written) (.merged journal journal) = .error .unsized := by
  apply p0263 (.merged (.leaf rfl) (.leaf rfl)); intro h; cases h

-- spec: perm.merged
theorem by_value :
    check facts (.storage (.value .entry)) (.merged journal cache) = .error .unsized := by
  apply no_value (.merged (.leaf rfl) (.leaf rfl)); intro h; cases h

-- spec: perm.merged
theorem field :
    check facts (.storage .field) (.merged journal cache) = .error .unsized := by
  apply no_value (.merged (.leaf rfl) (.leaf rfl)); intro h; cases h

-- spec: perm.merged
theorem deep_tuple (f : MergedKind.Facts) :
    ¬ MergedKind.Sized f (.tuple [journal,.tuple [.merged cache journal]]) := by
  apply MergedKind.component (List.mem_cons_of_mem _ List.mem_cons_self)
  apply MergedKind.component List.mem_cons_self
  intro h; cases h

-- spec: perm.merged gen.trait.perm.modes
theorem inferred :
    check facts (.generic .inferred) (.atom (.permission 31)) = .error .unsized := by
  apply p0263 (.leaf rfl); intro h; cases h; contradiction

-- spec: perm.merged gen.trait.perm.modes
theorem abstract_value :
    check facts (.storage (.value .parameter)) (.atom (.permission 31)) = .error .unsized := by
  apply no_value (.leaf rfl); intro h; cases h; contradiction

-- spec: perm.merged
def arena : Ty := .atom (.permission 3)

-- spec: perm.merged
def small : Ty := .atom (.permission 4)

local macro "locate" : tactic =>
  `(tactic| (simp only [BorrowCases.run,BorrowPaths.block,BorrowParts.requests,
    journal,cache,arena,small,expand,List.map_cons,List.map_nil] <;> rfl))

-- spec: perm.merged
theorem allocator :
    BorrowCases.run (direct [(4,small),(3,arena)])
      [(.exclusive,.merged (.tuple [arena,.tuple []]) (.tuple [small,arena]))] =
      .ok [.ordinary 3,.ordinary 4,.ordinary 3] := by locate

-- spec: perm.merged
theorem vectors :
    BorrowCases.run (direct [(3,arena)])
      [(.exclusive,.merged (.tuple [arena,.tuple []]) (.tuple [arena,.tuple []]))] =
      .ok [.ordinary 3,.ordinary 3] := by locate

-- spec: perm.merged
theorem derived :
    BorrowCases.run (direct [(1,journal)]) [(.exclusive,.merged journal journal)] =
      .ok [.ordinary 1,.ordinary 1] := by locate

-- spec: perm.merged
theorem partial_overlap :
    BorrowCases.run (direct [(1,journal),(2,cache)])
      [(.exclusive,.merged journal (.tuple [journal,cache]))] =
      .ok [.ordinary 1,.ordinary 1,.ordinary 2] := by locate

-- spec: perm.merged
theorem recursive :
    BorrowCases.run (direct [(3,arena)]) [(.exclusive,.merged (.tuple [arena,.tuple []]) arena)] =
      .ok [.ordinary 3,.ordinary 3] := by locate

-- spec: perm.merged
theorem closure :
    BorrowCases.run (direct [(1,journal)])
      [(.shared,.tuple []),(.shared,.tuple []),(.exclusive,.merged journal journal)] =
      .ok [.ordinary 1,.ordinary 1] := by locate

-- spec: perm.merged
theorem competing :
    BorrowCases.run (direct [(1,journal)])
      [(.shared,.tuple []),(.shared,journal),(.exclusive,.merged journal (.tuple []))] =
      .error (.inl (.inr ())) := by locate

-- spec: perm.merged
def number : Path → Nat
  | [.side .left,.slot 0,.side .left] => 1
  | [.side .left,.slot 0,.side .right] => 2
  | [.side .left,.slot 1] => 3
  | [.side .right,.slot 0] => 4
  | [.side .right,.slot 1] => 5
  | [.side .left] => 6
  | [.side .right] => 7
  | [.slot i] => i + 10
  | _ => 0

-- spec: perm.merged
def env : MergedScope.Env := ⟨number,fun _ => true,fun _ _ => true,[]⟩

-- spec: perm.merged
def trial (k : Borrow) (t : Ty) (xs : List Entry) :=
  (run env [((k,t),[])] xs).map (fun out => out.found.map BorrowSearch.Binding.place)

-- spec: perm.merged
def inner : Ty := .tuple [.merged journal cache,arena]

-- spec: perm.merged
def both : List Entry := [((.exclusive,journal),none),((.exclusive,cache),none)]

local macro "projected" : tactic =>
  `(tactic| (simp only [trial,run,both,inner,context,install,MergedScope.project,
    MergedFrame.requests,BorrowPaths.block,BorrowParts.requests,journal,cache,arena,small,
    Option.isSome,Bool.false_eq_true,↓reduceIte,expand,List.map_cons,List.map_nil,
    List.mapM_cons,List.mapM_nil,prepare,MergedOperand.reduce,eq_self] <;> rfl))

-- spec: perm.merged
theorem nested_conflict :
    trial .exclusive (.merged inner small) both = .error () := by projected

-- spec: perm.merged
theorem nested_relend :
    trial .exclusive (.merged inner small)
      [((.exclusive,.merged journal cache),none),((.exclusive,arena),none)] =
      .ok [1,2,3] := by projected

-- spec: perm.merged
theorem nested_fallback :
    trial .exclusive (.merged inner (.tuple [journal,cache])) both = .ok [4,5] := by projected

-- spec: perm.merged
theorem read_together :
    trial .shared (.merged journal cache)
      [((.shared,journal),none),((.shared,cache),none)] = .ok [6,7] := by projected

-- spec: perm.merged
theorem shared_blocked :
    trial .shared (.merged journal cache) [((.exclusive,journal),none)] = .error () := by projected

-- spec: perm.merged
theorem reserved :
    trial .exclusive (.merged inner small)
      [((.exclusive,journal),none),
       ((.exclusive,cache),some (.place (.exclusive,cache) [.side .left,.slot 0,.side .right]))] =
      .error () := by projected

-- spec: perm.merged
theorem written :
    let x := MergedOperand.whole journal [.slot 8]
    let y := MergedOperand.whole cache [.slot 7]
    MergedOperand.reduce (.exclusive,.merged journal cache)
      (.pair ((.exclusive,journal),x) ((.exclusive,cache),y)) = .ok (MergedOperand.join x y) :=
  (MergedOperand.reduced ..).mpr .pair

-- spec: perm.merged
theorem parameter :
    let x := MergedOperand.whole journal [.slot 8]
    (MergedOperand.stage .parameter (.exclusive,.merged journal journal)).check
      (.pair ((.exclusive,journal),x) ((.exclusive,journal),x)) = .ok (MergedOperand.join x x) :=
  (Stage.accepts ..).mpr MergedOperand.Forms.pair

-- spec: perm.merged erase.phantom
theorem phantom :
    let x := MergedOperand.whole journal [.slot 8]
    let y := MergedOperand.whole cache [.slot 7]
    MergedRuntime.lower (fun k => decide (k = 2)) (MergedRuntime.written number
      (MergedOperand.join x (MergedOperand.join y x))) = [.mayAlias 18,.mayAlias 18] := by
  simp only [MergedOperand.whole,journal,cache,expand]; rfl

-- spec: perm.merged erase.phantom
theorem mixed_frame :
    (MergedPassing.pipeline env
      [((.exclusive,journal),[.slot 0]),((.exclusive,small),[.slot 1])]
      id (fun k => decide (k = 2))).check
      [((.exclusive,journal),some (.place (.exclusive,journal) [.slot 9])),
       ((.exclusive,.merged journal journal),none),
       ((.exclusive,cache),some (.place (.exclusive,cache) [.slot 8])),
       ((.exclusive,small),none)] =
      .ok [.mayAlias 19,.mayAlias 10,.mayAlias 10,.mayAlias 11] := by
  let first : MergedOperand.Item :=
    ((.exclusive,journal),MergedOperand.whole journal [.slot 9])
  let second : MergedOperand.Item :=
    ((.exclusive,cache),MergedOperand.whole cache [.slot 8])
  let ys : List BorrowSearch.Binding :=
    [⟨⟨1,.exclusive,[.side .left],1⟩,10⟩,⟨⟨1,.exclusive,[.side .right],1⟩,10⟩]
  let zs : List BorrowSearch.Binding := [⟨⟨3,.exclusive,[],4⟩,11⟩]
  rw [MergedPassing.lowered]
  refine ⟨[(19,1),(10,1),(10,1),(18,2),(11,4)],
    ⟨[some first,none,some second,none],ys ++ (zs ++ [])⟩,
    (MergedFrame.valid ..).mp ?_,?_,?_⟩
  · simp only [first,second,run,context,install,MergedScope.project,MergedFrame.requests,
      BorrowPaths.block,BorrowParts.requests,journal,cache,small,Option.isSome,Bool.false_eq_true,
      ↓reduceIte,expand,List.map_cons,List.map_nil,List.mapM_cons,List.mapM_nil,prepare,
      MergedOperand.reduce,eq_self,MergedOperand.whole]
    rfl
  · have one : MergedOperand.Forms (.exclusive,journal)
        (.place (.exclusive,journal) [.slot 9]) first.2 := .place
    have two : MergedOperand.Forms (.exclusive,cache)
        (.place (.exclusive,cache) [.slot 8]) second.2 := .place
    simp only [first,second,journal,cache,MergedOperand.whole,expand] at one two ⊢
    refine .givenArg one (ps := [(10,1),(10,1),(18,2),(11,4)]) ?_
    refine .found (ys := ys) (ps := [(18,2),(11,4)]) ?_ ?_
    · simp only [BorrowParts.requests,expand]; rfl
    refine .givenArg two (ps := [(11,4)]) ?_
    refine .found (ys := zs) (ps := []) ?_ .nil
    simp only [BorrowParts.requests,small,expand]; rfl
  · exact (MergedRuntime.lowered ..).mp rfl

-- spec: perm.merged perm.tuple.parts
theorem two_journals :
    let scope := direct [(5,journal)]
    BorrowCases.run scope [(.exclusive,.tuple [journal,journal])] = .error (.inl (.inr ())) ∧
    BorrowCases.run scope [(.exclusive,.merged journal journal)] = .ok [.ordinary 5,.ordinary 5] :=
  ⟨BorrowCases.one_for_two,BorrowCases.repeated⟩

end Reference.Validity.MergedExamples
