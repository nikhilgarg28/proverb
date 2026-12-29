import Reference.Validity.BorrowSafety

/-! Specializations of the permission-modes examples after ordinary
type reduction and place eligibility. Slot numbers name different
resolved permissions, including repeated occurrences of one type. -/
namespace Reference.Validity.BorrowCases
open BorrowParts BorrowSearch BorrowSource BorrowPaths BorrowCall PermissionType

-- spec: perm.merged perm.tuple.parts
def journal : Ty := .atom (.permission 1)

-- spec: perm.merged perm.tuple.parts
def cache : Ty := .atom (.permission 2)

-- spec: perm.merged perm.tuple.parts
def shelf (xs : List (Nat × Ty)) : Shelf :=
  ⟨xs.map (fun p => ⟨p.1,true,p.2⟩),fun _ _ => true⟩

-- spec: perm.merged perm.tuple.parts
def direct (xs : List (Nat × Ty)) : Context := ⟨shelf xs,[],fun _ => []⟩

-- spec: perm.merged
def owner (xs : List (Nat × Ty)) (sides : List (List (Nat × Ty))) : Context :=
  ⟨shelf xs,[9],fun _ => sides.map shelf⟩

-- spec: perm.merged perm.tuple.parts
def run (c : Context) (hs : List Header) :=
  ((call c).check (block 0 hs)).map (List.map Prod.snd)

-- spec: perm.merged perm.tuple.parts
theorem complete (c : Context) (hs : List Header) (ps : List Site) :
    run c hs = .ok ps ↔ ∃ xs, (call c).valid (block 0 hs) xs ∧ xs.map Prod.snd = ps := by
  simp only [run,← Stage.accepts]
  cases (call c).check (block 0 hs) <;> simp [Except.map]

-- spec: perm.merged perm.tuple.parts
def both : List Header := [(.exclusive,journal),(.exclusive,cache)]

-- spec: perm.merged perm.tuple.parts
def either : List Header := [(.exclusive,.merged journal journal)]

local macro "locate" : tactic =>
  `(tactic| (simp only [run,both,either,block,requests,journal,cache,expand,List.map_cons,List.map_nil] <;> rfl))

-- spec: perm.merged
theorem later_side :
    run (owner [] [[(1,journal)],[(2,journal),(3,cache)]]) both =
      .ok [.projection 9 1 2,.projection 9 1 3] := by locate

-- spec: perm.merged
theorem first_side :
    run (owner [] [[(1,journal),(2,cache)],[(3,journal),(4,cache)]]) both =
      .ok [.projection 9 0 1,.projection 9 0 2] := by locate

-- spec: perm.merged
theorem outside_first :
    run (owner [(8,journal)] [[(1,journal)],[(2,cache)]]) both =
      .ok [.ordinary 8,.projection 9 1 2] := by locate

-- spec: perm.merged
theorem no_common_side :
    run (owner [] [[(1,journal)],[(2,cache)]]) both = .error (.inr ()) := by locate

-- spec: perm.merged
theorem relend :
    run (owner [] [[(1,journal)],[(2,cache)]])
      [(.exclusive,.merged cache (.merged journal cache))] =
      .ok [.projection 9 1 2,.projection 9 0 1,.projection 9 1 2] := by locate

-- spec: perm.merged
theorem mixed :
    run (owner [] [[(1,journal)],[(2,cache), (3,.atom (.permission 3))]])
      [(.exclusive,.merged journal cache),(.exclusive,.atom (.permission 3))] =
      .error (.inr ()) := by locate

-- spec: perm.merged
theorem outside_does_not_mix :
    run (owner [(8,.atom (.permission 3))] [[(1,journal)],[(2,cache)]])
      [(.exclusive,.merged journal cache),(.exclusive,.atom (.permission 3))] =
      .ok [.projection 9 0 1,.projection 9 1 2,.ordinary 8] := by locate

-- spec: perm.merged
theorem newest_owner :
    run ⟨shelf [],[4,3],fun m => [shelf [(m,journal)]]⟩
      [(.exclusive,journal)] = .ok [.projection 4 0 4] := by locate

-- spec: perm.merged
theorem committed :
    run ⟨shelf [],[4,3],fun m => if m = 4 then [shelf [(1,journal)],shelf [(2,cache)]]
        else [shelf [(3,journal),(4,cache)]]⟩ both = .error (.inr ()) := by locate

-- spec: perm.merged perm.tuple.parts
theorem repeated :
    run (direct [(5,journal)]) either = .ok [.ordinary 5,.ordinary 5] := by locate

-- spec: perm.merged perm.tuple.parts
theorem unavailable_elsewhere :
    run (direct [(5,journal)]) (either ++ [(.exclusive,journal)]) =
      .error (.inl (.inr ())) := by simp only [either,List.cons_append,List.nil_append]; locate

-- spec: perm.merged perm.tuple.parts
theorem same_side :
    run (direct [(5,journal)]) [(.exclusive,.merged (.tuple [journal,journal]) journal)] =
      .error (.inl (.inr ())) := by locate

-- spec: perm.merged
theorem absent :
    run (direct [(5,journal)]) [(.exclusive,.merged journal cache)] =
      .error (.inl (.inr ())) := by locate

-- spec: perm.merged perm.tuple.parts
theorem empty_side :
    run (direct [(5,journal)]) [(.exclusive,.merged (.tuple []) journal)] =
      .ok [.ordinary 5] := by locate

-- spec: perm.merged perm.tuple
theorem read_both :
    run (direct [(5,journal),(6,cache)]) [(.shared,.merged journal cache)] =
      .ok [.ordinary 5,.ordinary 6] := by locate

-- spec: perm.tuple.parts perm.tuple
theorem readers :
    run (direct [(5,journal)]) [(.shared,.tuple [journal,journal])] =
      .ok [.ordinary 5,.ordinary 5] := by locate

-- spec: perm.tuple.parts
theorem distinct :
    run (direct [(5,journal),(6,cache)]) [(.exclusive,.tuple [journal,cache])] =
      .ok [.ordinary 5,.ordinary 6] := by locate

-- spec: perm.tuple.parts
theorem one_for_two :
    run (direct [(5,journal)]) [(.exclusive,.tuple [journal,journal])] =
      .error (.inl (.inr ())) := by locate

-- spec: perm.tuple.parts
theorem mixed_modes :
    run (direct [(5,journal),(6,cache)]) [(.shared,journal),(.exclusive,.tuple [journal,cache])] =
      .error (.inl (.inr ())) := by locate

-- spec: perm.tuple.parts
theorem empty :
    run (direct []) [(.shared,.tuple [.tuple [],.tuple []]),(.exclusive,.tuple [])] =
      .ok [] := by locate

-- spec: perm.tuple.parts
theorem whole_implicit :
    run (direct [(5,.tuple [journal,cache])]) [(.exclusive,.tuple [journal,cache])] =
      .error (.inl (.inr ())) := by locate

end Reference.Validity.BorrowCases
