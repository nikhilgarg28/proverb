import Reference.Validity.AuxLookup

/-! The tuple implementation has one call frame. Its Holds entry preserves the component boundaries. For Needs and NeedsMut this judgment takes the resolved pair of associated types. AuxRender constructs this pair and AuxAbstract checks when a caller can determine each projection. -/
namespace Reference.Validity.AuxTuple
open AuxLookup PermissionType BorrowParts BorrowSearch PermissionParts

-- spec: ops.using.needs
structure Tuple where
  first : Demand
  second : Demand
  rest : List Demand

-- spec: ops.using.needs
def components (t : Tuple) := t.first :: t.second :: t.rest

-- spec: ops.using.needs
def held (t : Tuple) : Ty := .tuple ((components t).map Demand.held)

-- spec: ops.using.needs
theorem holds_parts (t : Tuple) :
    parts (held t) = (components t).flatMap (parts ∘ Demand.held) := by
  rw [held,parts,List.map_map,List.flatMap_def]

-- spec: ops.using.needs
def combined (t : Tuple) (types : Ty × Ty) : Demand := ⟨types.1,types.2,held t⟩

-- spec: ops.using.needs
def Valid (t : Tuple) (types : Ty × Ty) (ctx : MergedSide.Frame) (bs : List Binding) :=
  ∃ hs, Parts (held t) hs ∧ hs = (components t).flatMap (parts ∘ Demand.held) ∧
    MergedLookup.Valid ctx (arguments (combined t types)) bs

-- spec: ops.using.needs
def resolve (t : Tuple) (types : Ty × Ty) (ctx : MergedSide.Frame) :=
  MergedLookup.solve ctx (arguments (combined t types))

-- spec: ops.using.needs
theorem resolved (t : Tuple) (types : Ty × Ty) (ctx : MergedSide.Frame) (bs : List Binding) :
    resolve t types ctx = .ok bs ↔ Valid t types ctx bs := by
  rw [resolve,MergedLookup.solved]
  exact ⟨fun ok => ⟨_,PermissionParts.visits _,holds_parts _,ok⟩,by rintro ⟨_,_,_,ok⟩; exact ok⟩

-- spec: ops.using.needs
def stage (t : Tuple) (types : Ty × Ty) :=
  Stage.ofDecision (resolve t types) (Valid t types) (resolved t types)

-- spec: ops.using.needs
theorem ordered (h : Valid t types ctx bs) :
    (bs.map Binding.need).map Need.key = parts types.1 ++ parts types.2 ++
      (components t).flatMap (parts ∘ Demand.held) := by
  obtain ⟨_,_,_,ok⟩ := h
  rw [MergedLookup.in_order ok,positions,List.map_append,List.map_append,
    (one_entry ..).1,(one_entry ..).1,(one_entry ..).1,← holds_parts]
  rfl

-- spec: ops.using.needs
theorem compare (ok : List.Pairwise (fun x y => Compatible y x) bs)
    (m : x ∈ bs) (n : y ∈ bs) (ne : x ≠ y) : Compatible y x ∨ Compatible x y := by
  induction ok with
  | nil => cases m
  | cons first _ ih =>
    rcases List.mem_cons.mp m with rfl | tail <;> rcases List.mem_cons.mp n with rfl | rest
    · exact (ne rfl).elim
    · exact .inl (first _ rest)
    · exact .inr (first _ tail)
    · exact ih tail rest

-- spec: ops.using.needs
theorem distinct_places (h : Valid t types ctx bs) (m : x ∈ bs) (n : y ∈ bs)
    (a : x.need.path = .slot i :: p) (b : y.need.path = .slot j :: q)
    (k : x.need.kind = .exclusive) (different : i ≠ j) : x.place ≠ y.place := by
  obtain ⟨_,_,_,ok⟩ := h
  have pr := MergedLookup.safe ok
  intro same
  have bad : x ≠ y := by
    rintro rfl
    rw [a] at b
    cases b
    exact different rfl
  rcases compare pr m n bad with lr|rl
  · have op := (BorrowSearch.exclusive lr same.symm (.inr k)).2
    rw [a,b] at op
    cases op
    exact different rfl
  · have op := (BorrowSearch.exclusive rl same (.inl k)).2
    rw [a,b] at op
    cases op
    exact different rfl

-- spec: ops.using.needs
theorem shared (t : Tuple) (a b w : Ty) :
    arguments (combined t (.merged a b,w)) = arguments (combined t (.tuple [a,b],w)) := by
  simp only [positions,combined,requests,shared_pair]

end Reference.Validity.AuxTuple
