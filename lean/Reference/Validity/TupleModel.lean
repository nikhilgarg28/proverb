import Reference.Validity.TupleBuild

/-! The tuple snapshot and structural model are different products.
The projection of a field to its model is supplied with that field.
Ordinary model tags may coincide. No injectivity is required. -/
namespace Reference.Validity.TupleModel
open TupleValues TupleFields

-- spec: types.tuple.dependent types.logical.snapshot
def snapshot : Value → Nat
  | .runtime s _ | .permission s _ | .logical s | .proof s => s

-- spec: types.tuple.dependent types.logical.model.structural
def model : Value → Option Nat
  | .runtime _ m | .permission _ m | .logical m => some m
  | .proof _ => none

-- spec: types.tuple.dependent types.logical.model.structural
theorem omitted (v : Value) : model v = none ↔ kind v = .proof := by
  cases v <;> simp [model,kind]

-- spec: types.tuple.dependent types.logical.model.structural types.logical.snapshot
structure View where
  frozen : Record Nat
  structural : Record Nat

-- spec: types.tuple.dependent types.logical.model.structural types.logical.snapshot
def project (vs : List Value) : View :=
  ⟨pack (vs.map snapshot),pack (vs.filterMap model)⟩

-- spec: types.tuple.dependent types.logical.model.structural types.logical.snapshot
inductive Projects : List Value → List Nat → List Nat → Prop where
  | empty : Projects [] [] []
  | data : Projects vs ss ms → Projects (.runtime s m :: vs) (s :: ss) (m :: ms)
  | permission : Projects vs ss ms → Projects (.permission s m :: vs) (s :: ss) (m :: ms)
  | logical : Projects vs ss ms → Projects (.logical t :: vs) (t :: ss) (t :: ms)
  | proof : Projects vs ss ms → Projects (.proof t :: vs) (t :: ss) ms

-- spec: types.tuple.dependent types.logical.model.structural types.logical.snapshot
theorem image (vs : List Value) (ss ms : List Nat) :
    Projects vs ss ms ↔ ss = vs.map snapshot ∧ ms = vs.filterMap model := by
  constructor
  · intro h; induction h <;> simp_all [snapshot,List.filterMap_cons,model]
  · rintro ⟨rfl,rfl⟩
    induction vs with
    | nil => exact .empty
    | cons x vs ih =>
      cases x with
      | runtime => exact .data ih
      | permission => exact .permission ih
      | logical => exact .logical ih
      | proof => exact .proof ih

-- spec: types.tuple.dependent types.tuple types.logical.model.structural types.logical.snapshot
def Valid (vs : List Value) (v : View) :=
  ∃ ss ms, Projects vs ss ms ∧ TupleFields.Valid ss v.frozen ∧ TupleFields.Valid ms v.structural

-- spec: types.tuple.dependent types.tuple types.logical.model.structural types.logical.snapshot
theorem projected (vs : List Value) (v : View) : project vs = v ↔ Valid vs v := by
  constructor
  · rintro rfl
    exact ⟨_,_,(image ..).mpr ⟨rfl,rfl⟩,(packed ..).mp rfl,(packed ..).mp rfl⟩
  · rcases v with ⟨s,m⟩
    rintro ⟨_,_,h,a,b⟩
    obtain ⟨rfl,rfl⟩ := (image ..).mp h
    rw [project,View.mk.injEq]
    exact ⟨(packed ..).mpr a,(packed ..).mpr b⟩

-- spec: types.tuple.dependent types.logical.model.structural types.logical.snapshot
def stage : Stage (List Value) View Unit where
  valid := Valid
  rejects _ _ := False
  check vs := .ok (project vs)
  accepts vs v := by rw [Except.ok.injEq,projected]
  errors _ _ := by simp

-- spec: types.tuple.dependent types.logical.model.structural types.logical.snapshot
theorem proof (pre post : List Value) (t : Nat) :
    (project (pre ++ .proof t :: post)).structural = (project (pre ++ post)).structural ∧
    get (.position pre.length) (project (pre ++ .proof t :: post)).frozen.fields = some t := by
  constructor
  · simp [project,List.filterMap_append,List.filterMap_cons,model]
  · have h := (positional ((packed ((pre ++ .proof t :: post).map snapshot) _).mp rfl)
      pre.length).1
    rw [List.map_append,List.getElem?_append_right (by simp)] at h
    simpa [project,snapshot] using h

-- spec: types.tuple.dependent types.logical.model.structural
theorem equality (a b : List Value) :
    (project a).structural = (project b).structural ↔
      a.filterMap model = b.filterMap model := lossless ..

-- spec: types.tuple.dependent types.logical.model.structural
theorem ordered (pre post : List Value) (h : model x = some m) :
    get (.position (pre.filterMap model).length) (project (pre ++ x :: post)).structural.fields =
      some m := by
  have eq := (positional ((packed ((pre ++ x :: post).filterMap model) _).mp rfl)
    (pre.filterMap model).length).1
  rw [List.filterMap_append,List.getElem?_append_right (by omega)] at eq
  simpa [project,h] using eq

end Reference.Validity.TupleModel
