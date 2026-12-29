import Reference.Validity.AuxNormalize

/-! Separate only consecutive Merged edges. Use the ordinary ordered parts judgment within a side. In the fully resolved domain a leaf identity names a normalized permission part. No permission is ever manufactured for a type without parts. -/
namespace Reference.Validity.AuxSides
open PermissionType AuxLookup AuxTuple AuxNormalize

-- spec: ops.using.needs
def sides : Ty → List (List Nat)
  | .merged a b => sides a ++ sides b
  | .atom x => [PermissionParts.parts (.atom x)]
  | .tuple xs => [PermissionParts.parts (.tuple xs)]

-- spec: ops.using.needs
inductive Sides : Ty → List (List Nat) → Prop where
  | merge : Sides a xs → Sides b ys → Sides (.merged a b) (xs ++ ys)
  | atom : PermissionParts.Parts (.atom x) ps → Sides (.atom x) [ps]
  | tuple : PermissionParts.Parts (.tuple ts) ps → Sides (.tuple ts) [ps]

-- spec: ops.using.needs
theorem split (t : Ty) (ss : List (List Nat)) : sides t = ss ↔ Sides t ss := by
  constructor
  · rintro rfl
    induction t using Shape.rec (motive_2 := fun _ => True) with
    | merged a b l r => rw [sides]; exact .merge l r
    | atom x => rw [sides]; exact .atom (PermissionParts.visits _)
    | tuple xs => rw [sides]; exact .tuple (PermissionParts.visits _)
    | nil | cons => trivial
  · intro h
    induction h with
    | merge _ _ a b => rw [sides,a,b]
    | tuple p | atom p => rw [sides,(PermissionParts.projected ..).mpr p]

-- spec: ops.using.needs
theorem complete (h : Sides t ss) : ss.flatten = PermissionParts.parts t := by
  induction h with
  | merge _ _ a b => rw [List.flatten_append,a,b,PermissionParts.parts]
  | atom p | tuple p => simp [(PermissionParts.projected ..).mpr p]

-- spec: ops.using.needs
def gather (ds : List Demand) : Parts :=
  ⟨ds.flatMap (fun d => PermissionParts.parts d.shared),ds.flatMap (fun d => sides d.write)⟩

-- spec: ops.using.needs
inductive Collect : List Demand → Parts → Prop where
  | empty : Collect [] ⟨[],[]⟩
  | component {d : Demand} {tail : Parts} : PermissionParts.Parts d.shared xs → Sides d.write ss →
    Collect ds tail → Collect (d :: ds) ⟨xs ++ tail.shared,ss ++ tail.sides⟩

-- spec: ops.using.needs
theorem collected (ds : List Demand) (o : Parts) : gather ds = o ↔ Collect ds o := by
  constructor
  · rintro rfl
    induction ds with
    | nil => exact .empty
    | cons d ds ih => exact .component (PermissionParts.visits d.shared) ((split ..).mp rfl) ih
  · intro h
    induction h with
    | empty => rfl
    | component x s _ ih =>
      rw [← ih,← (PermissionParts.projected ..).mpr x,← (split ..).mpr s]
      rfl

-- spec: ops.using.needs
def stage : Stage (List Demand) Parts Unit where
  check ds := .ok (gather ds)
  valid := Collect
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,collected]
  errors _ _ := by simp

-- spec: ops.using.needs
def pipeline := stage.thenDo AuxNormalize.stage

-- spec: ops.using.needs
theorem covered (ds : List Demand) :
    (gather ds).sides.flatten = ds.flatMap (fun d => PermissionParts.parts d.write) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change (sides d.write ++ (gather ds).sides).flatten = _
    rw [List.flatten_append,complete ((split ..).mp rfl),ih,List.flatMap_cons]

-- spec: ops.using.needs
theorem verdict (ds : List Demand) (p : Parts) :
    pipeline.check ds = .ok p ↔ AuxNormalize.Valid (gather ds) p := by
  rw [Stage.accepts]
  change (∃ a, Collect ds a ∧ AuxNormalize.Valid a p) ↔ _
  simp [← collected]

-- spec: ops.using.needs
theorem law (h : pipeline.check ds = .ok p) (k : Nat) :
    (k ∈ p.shared ↔ (∃ d ∈ ds, k ∈ PermissionParts.parts d.shared) ∧
      ¬ ∃ d ∈ ds, k ∈ PermissionParts.parts d.write) ∧
    (k ∈ p.sides.flatten ↔ ∃ d ∈ ds, k ∈ PermissionParts.parts d.write) := by
  have v := (verdict ..).mp h
  rw [AuxNormalize.shared v,AuxNormalize.mutable v,covered]
  simp [gather,List.mem_flatMap]

end Reference.Validity.AuxSides
