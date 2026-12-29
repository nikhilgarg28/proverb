import Reference.Validity.FieldOpening

/-! On opening a whole place each current field gets the type
specialized at this instant. Replacing an entry changes neither
the other entries nor their recorded types. The usual assignment
and borrow rules supply the new, typed value. -/
namespace Reference.Validity.FieldFreeze
open TupleReads TupleValues FieldOpening

-- spec: values.open.dependent types.tuple.dependent
abbrev Whole := List (Field × Value)

-- spec: values.open.dependent types.tuple.dependent
structure Cell where
  field : Field
  term : Value
  held : Expected

-- spec: values.open.dependent types.tuple.dependent
def erase (c : Cell) := (c.field,c.term)

-- spec: values.open.dependent types.tuple.dependent
def current (xs : List Cell) := xs.map Cell.term

variable (w : World)

-- spec: values.open.dependent types.tuple.dependent
def freeze (xs : Whole) := xs.map fun p =>
  Cell.mk p.1 p.2 (expected w (xs.map Prod.snd) p.1)

-- spec: values.open.dependent types.tuple.dependent
def Frozen (xs : Whole) (ys : List Cell) :=
  ys.map erase = xs ∧ ∀ y ∈ ys, y.held = expected w (xs.map Prod.snd) y.field

-- spec: values.open.dependent types.tuple.dependent
theorem frozen (xs : Whole) (ys : List Cell) : freeze w xs = ys ↔ Frozen w xs ys := by
  constructor
  · rintro rfl
    constructor
    · simp [freeze,List.map_map,Function.comp_def,erase]
    · intro y m
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      rfl
  · rintro ⟨rfl,all⟩
    rw [freeze,List.map_map]
    refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id ..)
    intro c m
    change Cell.mk c.field c.term (expected w ((ys.map erase).map Prod.snd) c.field) = c
    rw [← all c m]

-- spec: values.open.dependent types.tuple.dependent
theorem instant (xs : Whole) : current (freeze w xs) = xs.map Prod.snd := by
  simp [current,freeze,List.map_map,Function.comp_def]

-- spec: values.open.dependent types.tuple.dependent
def level (xs : Whole) (i : Nat) : Level := ⟨xs.map Prod.fst,i⟩

-- spec: values.open.dependent types.tuple.dependent
inductive Result where
  | intact (xs : Whole)
  | opened (xs : List Cell)

-- spec: values.open.dependent types.tuple.dependent
inductive Valid (a : Action) (i : Nat) (xs : Whole) : Result → Prop where
  | intact : ¬ Opens a (level xs i) → Valid a i xs (.intact xs)
  | opened : Opens a (level xs i) → Frozen w xs ys → Valid a i xs (.opened ys)

-- spec: values.open.dependent types.tuple.dependent
def enter (a : Action) (i : Nat) (xs : Whole) :=
  if required a (level xs i) then Result.opened (freeze w xs) else .intact xs

-- spec: values.open.dependent types.tuple.dependent
theorem entered (a : Action) (i : Nat) (xs : Whole) (r : Result) :
    enter w a i xs = r ↔ Valid w a i xs r := by
  constructor
  · rintro rfl
    unfold enter; split
    · exact .opened ((opens ..).mp (by assumption)) ((frozen ..).mp rfl)
    · exact .intact (fun h => by have := (opens ..).mpr h; contradiction)
  · intro h
    cases h with
    | intact h => rw [enter,ite_eq_right (fun g => h ((opens ..).mp g))]
    | opened h g => rw [enter,ite_eq_left ((opens ..).mpr h),(frozen ..).mpr g]

-- spec: values.open.dependent types.tuple.dependent
def stage (a : Action) (i : Nat) : Stage Whole Result Unit where
  valid := Valid w a i
  rejects _ _ := False
  check xs := .ok (enter w a i xs)
  accepts xs r := by rw [Except.ok.injEq,entered]
  errors _ _ := by simp

-- spec: values.open.dependent types.tuple.dependent
theorem fixed {i j : Nat} (ok : Frozen w xs ys) (pos : ys[j]? = some y)
    (diff : i ≠ j) (new : Cell) :
    (ys.set i new)[j]? = some y ∧ y.held = expected w (xs.map Prod.snd) y.field := by
  rw [List.getElem?_set_ne diff]
  exact ⟨pos,ok.2 y (List.mem_of_getElem? pos)⟩

-- spec: values.open.dependent types.tuple.dependent types.struct.dependent
theorem constructed (h : TupleBuild.Builds p w id [] xs args vs) :
    (level (xs.zip vs) i).fields = xs ∧ current (freeze w (xs.zip vs)) = vs := by
  have size := (TupleBuild.sizes p w h).2.1
  rw [instant]; exact ⟨List.map_fst_zip (Nat.le_of_eq size.symm),List.map_snd_zip (Nat.le_of_eq size)⟩

end Reference.Validity.FieldFreeze
