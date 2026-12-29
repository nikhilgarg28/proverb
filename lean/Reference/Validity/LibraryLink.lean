import Reference.Validity.LibraryCode

/-! After selection, only runtime methods get code. Compilation reads
the checked catalog and returns it unchanged alongside the selected
declaration and its optional runtime function. -/
namespace Reference.Validity.LibraryLink
open LibraryUse LibraryBuild LibraryCode

variable {I X Y R B E : Type}

-- spec: gen.std.tuple-impl gen.compile
structure Output (I X Y R : Type) where
  library : Library (Template I X Y R)
  selected : Instance (Template I X Y R)
  function : Option (Function I X Y R)

-- spec: gen.std.tuple-impl gen.compile
def Code (mode : Mode) (inst : Instance (Template I X Y R))
    (fn : Option (Function I X Y R)) : Prop :=
  ∃ t, Dictionary inst.request t ∧
    let code := inst.entry.2.code inst.request.key.components
    match bound inst.request.key with
    | .inr _ => fn = none
    | .inl _ =>
      let impl := match mode with
        | .dictionary => Implementation.shared t code
        | .specialized => Implementation.specialized (fun i => specialize t (code i))
      fn = some ⟨inst.entry.1,inst.request,inst.entry.2.interface,impl⟩

-- spec: gen.std.tuple-impl gen.compile
def emit (mode : Mode) (inst : Instance (Template I X Y R)) (h : Meets inst.request) :=
  match bound inst.request.key with
  | .inr _ => none
  | .inl _ => some (lower inst h mode)

-- spec: gen.std.tuple-impl gen.compile
theorem emitted (mode : Mode) (inst : Instance (Template I X Y R)) (h : Meets inst.request)
    (f : Option (Function I X Y R)) : emit mode inst h = f ↔ Code mode inst f := by
  constructor
  · rintro rfl
    refine ⟨_,(exact_table _ h _).mp rfl,?_⟩
    unfold emit
    cases bound inst.request.key <;> rfl
  · rintro ⟨t,dict,eq⟩
    cases (exact_table _ h _).mpr dict
    unfold emit
    cases ev : bound inst.request.key <;> simp only [ev] at eq <;> exact eq.symm

variable (mode : Mode) (q : Query) (lib : Library (Template I X Y R))

-- spec: gen.std.tuple-impl gen.compile
def link : Except Unit (Output I X Y R) :=
  match ok : select lib q with
  | .error _ => .error ()
  | .ok inst =>
    have ready : Meets inst.request := by
      obtain ⟨met,key,_⟩ := (LibraryUse.selected ..).mp ok
      exact key.symm ▸ met
    .ok ⟨lib,inst,emit mode inst ready⟩

-- spec: gen.std.tuple-impl gen.compile
def Valid (out : Output I X Y R) :=
  out.library = lib ∧ LibraryUse.Valid lib q out.selected ∧ Code mode out.selected out.function

-- spec: gen.std.tuple-impl gen.compile
theorem linked (out : Output I X Y R) : link mode q lib = .ok out ↔ Valid mode q lib out := by
  cases out with | mk ls inst f =>
    unfold link Valid
    simp only [← LibraryUse.selected]
    split
    · rename_i h; simp [h]
    · rename_i got h
      simp only [h,Except.ok.injEq,Output.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl,rfl⟩
        exact ⟨rfl,rfl,(emitted ..).mp rfl⟩
      · rintro ⟨rfl,rfl,yes⟩
        exact ⟨rfl,rfl,(emitted ..).mpr yes⟩

-- spec: gen.std.tuple-impl gen.compile
def stage : Stage (Library (Template I X Y R)) (Output I X Y R) Unit :=
  Stage.ofDecision (link mode q) (Valid mode q) (linked mode q)

-- spec: gen.std.tuple-impl gen.compile
theorem available : (∃ out, link mode q lib = .ok out) ↔ ∃ inst, select lib q = .ok inst := by
  unfold link
  split <;> rename_i h <;> simp [h]

variable (ordinary : Stage (TupleCatalog.Key × B) (Template I X Y R) E) (src : Source B)
    (built : (LibraryBuild.stage ordinary).check src = .ok lib)

include built

-- spec: gen.std.tuple-impl gen.compile
theorem conditional :
    (∃ out, link mode q lib = .ok out) ↔ TupleCatalog.Listed q.key ∧ Meets q :=
  (available ..).trans (admissible ordinary src lib built q)

-- spec: gen.std.tuple-impl gen.compile
theorem origin (out : Output I X Y R) (ok : link mode q lib = .ok out) :
    out.library = lib ∧ out.selected.request = q ∧ out.selected.entry.1 = q.key ∧
      Meets q ∧ ∃ b, src q.key = some b ∧ ordinary.valid (q.key,b) out.selected.entry.2 := by
  obtain ⟨unchanged,found,_⟩ := (linked ..).mp ok
  exact ⟨unchanged,ordinary_origin ordinary src lib built q _ ((LibraryUse.selected ..).mpr found)⟩

end Reference.Validity.LibraryLink
