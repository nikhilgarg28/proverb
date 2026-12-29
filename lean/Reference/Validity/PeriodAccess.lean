import Reference.Validity.PeriodLaws

/-! Check both the body and the generated runtime calls. The inventory of inserted calls comes from the elaborated plan, so source code cannot acquire permission to call a reserved function by appearing inside a block. -/
namespace Reference.Validity.PeriodAccess
open PeriodSchedule AliasKeys PeriodOnly

-- spec: ops.using.only ops.using.period.only
def member : Event → Option Member
  | .start k => some (.start k)
  | .stop k => some (.stop k)
  | .enter s _ => some (.enter s.kind)
  | .leave s _ => some (.leave s.kind)
  | _ => none

-- spec: ops.using.only ops.using.period.only
abbrev Source := Use × Target

-- spec: ops.using.only ops.using.period.only
def written (s : Source) := Reference.written s.1 s.2

-- spec: ops.using.only ops.using.period.only
def program (p : Plan) (xs : List Source) :=
  (p.before.filterMap member).map .inserted ++ xs.map written ++
    (p.after.filterMap member).map .inserted

-- spec: ops.using.only ops.using.period.only
def clean (xs : List Source) := ∀ u t, (u,t) ∈ xs → ∃ i, t = Target.other i

-- spec: ops.using.only ops.using.period.only
theorem body (p : Plan) (xs : List Source) :
    PeriodOnly.stage.check (program p xs) = .ok (program p xs) ↔ clean xs := by
  rw [Stage.accepts]
  change Safe (program p xs) ∧ _ ↔ _
  rw [and_iff_left rfl,program,surrounding]
  constructor
  · intro h u t mem
    have a := h _ (List.mem_map_of_mem (f := written) mem)
    cases t with
    | other i => exact ⟨i,rfl⟩
    | _ => cases a
  · intro h r m
    obtain ⟨⟨u,t⟩,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,rfl⟩ := h u t mem
    exact .ordinary

-- spec: ops.using.only ops.using.period.only
theorem anywhere (p : Plan) (xs : List Source) (u : Use) (m : Member)
    (bad : (u, Target.protocol m) ∈ xs) :
    PeriodOnly.stage.check (program p xs) = .error () := by
  rw [Stage.errors]
  rintro ⟨_,safe,eq⟩
  obtain ⟨_,e⟩ := (body p xs).mp ((Stage.accepts ..).mpr ⟨safe,rfl⟩) _ _ bad
  cases e

-- spec: ops.using.period.only ops.using.period.one
theorem custom :
    let s := plan ⟨forward,forward⟩ [.during 7,.during 7]
    program s [(.method,.other 12)] =
      [.inserted (.start 7),.inserted (.enter (.during 7)),.inserted (.enter (.during 7)),
       .written .method (.other 12),.inserted (.stop 7),
       .inserted (.leave (.during 7)),.inserted (.leave (.during 7))] ∧
    PeriodOnly.stage.check (program s [(.method,.other 12)]) =
      .ok (program s [(.method,.other 12)]) := ⟨rfl,rfl⟩

-- spec: ops.using.only ops.using.period.only
theorem indirect (u : Use) :
    let s := plan ⟨forward,forward⟩ [.scopeMut,.during 7]
    PeriodOnly.stage.check (program s [(u,.protocol (.leave .scopeMut))]) = .error () ∧
    PeriodOnly.stage.check (program s [(u,.protocol (.enter (.during 7)))]) = .error () :=
  ⟨rfl,rfl⟩

end Reference.Validity.PeriodAccess
