import Reference.Validity.ScopeTupleOwned
import Reference.Validity.BorrowCases

/-! Shared tuple rules use the ordinary parts search after type normalization. A unit argument leaves no lookup obligation and is still materialized as a checked argument. A proposition elsewhere in needs is independent of the empty part list. -/
namespace Reference.Validity.ScopeTupleShared
open PermissionType BorrowCall BorrowParts BorrowPaths BorrowCases

-- spec: perm.tuple
theorem components (ts : List Ty)
    (h : (call c).check (requests i .shared (.tuple ts)) = .ok xs) :
    xs.map (fun x => x.1.key) = ts.flatMap PermissionParts.parts ∧
      ∀ x ∈ xs, x.1.entry = i ∧ x.1.kind = .shared := by
  constructor
  · rw [entry_keys h,PermissionParts.parts,List.flatMap_def]
  · intro x m
    exact (one_entry i .shared (.tuple ts)).2 x.1 (by rw [← in_order h]; exact List.mem_map_of_mem m)

-- spec: perm.tuple
theorem unit (i : Nat) (mode : UnitOperand.Borrow) :
    requests i mode (.tuple []) = [] ∧
    UnitOperand.check i ⟨.tuple [],UnitOperand.mode mode⟩ none =
      .ok (.borrow (.tuple []) mode (.localSlot i ())) := by
  refine ⟨?_,UnitOperand.automatic (.tuple (fun _ m => by cases m)) i mode⟩
  simp [requests,expand,fields]

-- spec: perm.tuple
def nested (a b : Ty) : Ty := .tuple [a,.tuple [b,.tuple []]]

-- spec: perm.tuple
theorem split (i : Nat) (a b : Ty) :
    (requests i .shared (nested a b)).map Need.key =
      PermissionParts.parts a ++ PermissionParts.parts b := by
  rw [(one_entry ..).1]
  simp [nested,PermissionParts.parts]

-- spec: perm.tuple
theorem twice :
    run (direct [(1,journal)]) [(.shared,nested journal journal)] =
      .ok [.ordinary 1,.ordinary 1] := by
  simp only [run,nested,block,requests,expand,journal,List.map_cons,List.map_nil]; rfl

-- spec: perm.tuple
theorem missing :
    run (direct [(1,journal)]) [(.shared,nested journal cache)] = .error (.inl (.inr ())) ∧
    run (direct []) [(.shared,nested journal journal)] = .error (.inl (.inr ())) := by
  simp only [run,nested,block,requests,expand,journal,cache,List.map_cons,List.map_nil]
  exact ⟨rfl,rfl⟩

-- spec: perm.tuple
theorem invalid_field (facts : MergedKind.Facts) (unlawful : facts.fungible key = false) :
    ¬ MergedKind.Permitted facts (.tuple [journal,.tuple [journal,.atom key]]) := by
  intro ok
  have yes := (MergedKind.eligible_iff ..).mpr ok
  simp [MergedKind.eligible,unlawful] at yes

-- spec: perm.tuple
theorem more :
    run (direct [(1,journal)]) [(.shared,.tuple [journal,.tuple [journal,cache]])] =
      .error (.inl (.inr ())) := by
  simp only [run,block,requests,expand,journal,cache,List.map_cons,List.map_nil]; rfl

-- spec: perm.tuple
theorem independent (p : Prop) :
    (requests 0 .shared (.tuple []) = [] ∧ p) ↔ p := and_iff_right (unit 0 .shared).1

-- spec: perm.tuple
theorem proof_due :
    ¬ (requests 0 .shared (.tuple []) = [] ∧ (41 : Nat) = 42) :=
  fun h => (by decide : (41 : Nat) ≠ 42) ((independent _).mp h)

end Reference.Validity.ScopeTupleShared
