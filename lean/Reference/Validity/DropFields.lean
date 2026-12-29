import Reference.Validity.CleanupEnd

/-! End of a written destructor body, before its gives are completed.
For a whole enum the field list is that of the active variant. A static
check must handle each possible list. A by-value match in the destructor
has already transferred the payload. Only the receiver loses its outer
call. Its descendants keep all the normal checks. -/
namespace Reference.Validity.DropFields
open ScopeEnd FieldCleanup CleanupRun CleanupEnd

variable {V S : Type}

-- spec: values.drop.fields-out values.drop.fields core.check.drop-def
inductive Receiver (V : Type) where
  | intact (v : V) (fields : List (Duty × V))
  | opened (build : List V → V) (fields : List (Tree V))
  | matched

-- spec: values.drop.fields-out values.drop.fields core.check.drop-def
def fields : Receiver V → List (Tree V)
  | .intact _ fs => fs.map (fun x => .whole x.1 x.2)
  | .opened _ fs => fs
  | .matched => []

-- spec: values.drop.fields-out values.drop.fields core.check.drop-def
def body : Receiver V → Tree V
  | .matched => .moved
  | .intact v fs => .opened .supplied none (fun _ => v) (fields (.intact v fs))
  | .opened b fs => .opened .supplied none b fs

-- spec: values.drop.fields-out values.drop.fields
def Ordered (r : Receiver V) (xs : List (Site V)) :=
  ∃ ps : List (Tree V × List (Site V)), ps.map Prod.fst = fields r ∧
    ps.flatMap Prod.snd = xs ∧ ∀ p ∈ ps, Plan p.1 p.2

-- spec: values.drop.fields-out values.drop.fields
theorem ordered (r : Receiver V) (xs : List (Site V)) :
    Plan (body r) xs ↔ Ordered r xs := by
  cases r with
  | matched =>
    constructor
    · intro h
      cases h
      exact ⟨[],rfl,rfl,fun _ h => by cases h⟩
    · rintro ⟨(_|⟨p,ps⟩),h,rfl,_⟩
      · exact .moved
      · cases h
  | intact v fs | opened v fs =>
    rw [← planned,body,plan,ite_eq_left (by rfl),ite_eq_right (by decide),
      Option.map_eq_some_iff]
    constructor
    · rintro ⟨ys,h,rfl⟩
      obtain ⟨ps,eq,rfl,hp⟩ :=
        (FieldVisits.mapped plan _ Plan (fun _ _ => planned _) _).mp h
      exact ⟨ps,eq,List.flatMap_def,hp⟩
    · rintro ⟨ps,h,rfl,hp⟩
      exact ⟨_,(FieldVisits.mapped plan _ Plan (fun _ _ => planned _) _).mpr
        ⟨ps,h,rfl,hp⟩,List.flatMap_def.symm⟩

variable (c : Calls V S) (s : S)

-- spec: values.drop.fields-out values.drop.fields core.check.drop-def
def finish (r : Receiver V) := (pipeline c s).check (body r)

-- spec: values.drop.fields-out values.drop.fields core.check.drop-def
theorem finished (r : Receiver V) (out : List (Site V) × S) :
    finish c s r = .ok out ↔ Ordered r out.1 ∧ Run c out.1 s out.2 := by
  rw [finish,elaborated,ordered]

-- spec: values.drop.fields-out values.drop.fields core.check.drop-def
def stage : Stage (Receiver V) (List (Site V) × S) Unit :=
  Stage.ofDecision (finish c s) (fun r o => Ordered r o.1 ∧ Run c o.1 s o.2) (finished c s)

-- spec: values.drop.fields-out values.drop.fields core.check.drop-def
theorem residual (r : Receiver V) (ok : finish c s r = .ok out) :
    ∀ t ∈ fields r, Clean (residue t) := by
  obtain ⟨⟨ps,he,_,all⟩,_⟩ := (finished ..).mp ok
  rw [← he]
  intro t mem
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp mem
  exact cleared (all p m)

-- spec: values.drop.fields-out values.drop.fields core.check.drop-def
theorem live_linear (r : Receiver V) (mem : Tree.whole .linear v ∈ fields r) :
    ¬ ∃ out, finish c s r = .ok out := by
  rintro ⟨out,ok⟩
  obtain ⟨⟨ps,he,_,all⟩,_⟩ := (finished ..).mp ok
  rw [← he] at mem
  obtain ⟨p,m,h⟩ := List.mem_map.mp mem
  have impossible := all p m
  rw [h] at impossible
  cases impossible

-- spec: values.drop.fields-out values.drop.fields
theorem matched : finish c s .matched = .ok ([],s) :=
  (finished ..).mpr ⟨⟨[],rfl,rfl,fun _ m => by cases m⟩,.nil⟩

-- spec: values.drop.fields-out values.open.owned core.check.drop-def
theorem overwrite (b : List V → V) (v : V) :
    let fs := [Tree.moved,Tree.whole .plain v]
    finish c s (.opened b fs) = .ok ([.plain v],s) ∧
    ¬ (∃ xs, Plan (.opened .own none b fs) xs) ∧ ¬ Clean (.opened .own none b fs) := by
  refine ⟨(finished ..).mpr ⟨⟨[(.moved,[]),(.whole .plain v,[.plain v])],rfl,rfl,?_⟩,
    .plain .nil⟩,?_,nested_drop .here⟩
  · intro p m
    rcases List.mem_cons.mp m with rfl | m
    · exact .moved
    · rw [List.mem_singleton.mp m]; exact .trivial
  · intro ok
    exact (restored_drop (fun _ h => by cases h)).mp ok (.child (List.mem_cons_self ..) .here)

end Reference.Validity.DropFields
