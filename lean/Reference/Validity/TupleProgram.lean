import Reference.Validity.TupleModel

/-! Parse one expected type, check all branch expressions at that
type and expose both the terms and the structural projections. The
ordinary context of each arm supplies its own premises. -/
namespace Reference.Validity.TupleProgram
open TupleReads TupleValues TupleOperand TupleBuild

-- spec: types.tuple.dependent
structure Context where
  classes : Nat → Source
  marks : TupleDeclaration.Marks
  outer : Nat → Option Nat
  site : TupleBoundary.Site

-- spec: types.tuple.dependent fn.contract.final
def declare (c : Context) := TupleDeclaration.pipeline c.classes c.marks c.outer c.site

-- spec: types.tuple.dependent
structure Arm where
  rules : Rules
  world : World
  args : List Input

-- spec: types.tuple.dependent
def construct (a : Arm) (xs : List Field) := run a.rules a.world [] xs a.args

-- spec: types.tuple.dependent
def Built (a : Arm) (xs : List Field) (vs : List Value) :=
  Builds a.rules a.world id [] xs a.args vs

-- spec: types.tuple.dependent
theorem constructed (a : Arm) (xs : List Field) (vs : List Value) :
    construct a xs = .ok vs ↔ Built a xs vs := executed ..

-- spec: types.tuple.dependent
def stage (a : Arm) := Stage.ofDecision (construct a) (Built a) (constructed a)

-- spec: types.tuple.dependent fn.contract.final
def pipeline (c : Context) (a : Arm) := (declare c).thenDo (stage a)

-- spec: types.tuple.dependent fn.contract.final
theorem source (c : Context) (a : Arm) (g : TupleSyntax.Group) (vs : List Value) :
    (pipeline c a).check g = .ok vs ↔
      ∃ xs, (declare c).valid g xs ∧ Together a.rules a.world [] xs a.args vs := by
  rw [Stage.accepts]
  have agree (xs) (h : (declare c).valid g xs) :
      (stage a).valid xs vs ↔ Together a.rules a.world [] xs a.args vs := by
    have scope := ((TupleDeclaration.source ..).mp ((Stage.accepts ..).mpr h)).2
    exact simultaneous a.rules a.world scope (pre := []) rfl _ _
  constructor
  · rintro ⟨_,h,u⟩; exact ⟨_,h,(agree _ h).mp u⟩
  · rintro ⟨_,h,u⟩; exact ⟨_,h,(agree _ h).mpr u⟩

-- spec: types.tuple.dependent types.logical.model.structural types.logical.snapshot
def view (c : Context) (a : Arm) := (pipeline c a).thenDo TupleModel.stage

-- spec: types.tuple.dependent types.logical.model.structural types.logical.snapshot
theorem projected (c : Context) (a : Arm) (g : TupleSyntax.Group) (v : TupleModel.View) :
    (view c a).check g = .ok v ↔ ∃ vs, (∃ xs, (declare c).valid g xs ∧ Built a xs vs) ∧
      TupleModel.Valid vs v := Stage.accepts ..

-- spec: types.tuple.dependent
def all (arms : List Arm) (xs : List Field) :=
  arms.mapM (fun a => construct a xs)

-- spec: types.tuple.dependent
theorem every (arms : List Arm) (xs : List Field) (out : List (List Value)) :
    all arms xs = .ok out ↔ Each (fun a => Built a xs) arms out :=
  traverse _ _ arms (fun a _ => constructed a xs) out

-- spec: types.tuple.dependent
def branches (arms : List Arm) := Stage.ofDecision (all arms)
  (fun xs => Each (fun a => Built a xs) arms) (every arms)

-- spec: types.tuple.dependent
def join (c : Context) (arms : List Arm) := (declare c).thenDo (branches arms)

-- spec: types.tuple.dependent
theorem joined (c : Context) (arms : List Arm) (g : TupleSyntax.Group) (out : List (List Value)) :
    (join c arms).check g = .ok out ↔
      ∃ xs, (declare c).valid g xs ∧ Each (fun a => Built a xs) arms out := Stage.accepts ..

-- spec: types.tuple.dependent
theorem one_bad (failed : construct a xs = .error ()) (member : a ∈ arms) :
    (branches arms).check xs = .error () := by
  rw [Stage.errors]
  rintro ⟨_,h⟩
  change Each (fun q => Built q xs) arms _ at h
  induction h with
  | nil => cases member
  | cons ok _ ih =>
    rcases List.mem_cons.mp member with rfl|m
    · cases failed.symm.trans ((constructed ..).mpr ok)
    · exact ih m

-- spec: types.tuple.dependent
theorem including (h : (pipeline c a).check g = .error code) (member : a ∈ arms) :
    (join c arms).check g = .error code := by
  rw [Stage.errors] at h ⊢
  cases code with
  | inl => exact h
  | inr u =>
    obtain ⟨xs,valid,bad⟩ := h
    have failed : construct a xs = .error () := by
      cases eq : construct a xs with
      | error => rfl
      | ok vs => exact (bad ⟨vs,(constructed ..).mp eq⟩).elim
    exact ⟨xs,valid,(Stage.errors ..).mp (one_bad failed member)⟩

end Reference.Validity.TupleProgram
