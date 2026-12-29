import Reference.Validity.TupleModel
import Reference.Validity.ScopeEnd

/-! Copy at a tuple boundary. The ordinary classifier decides the
runtime data fields at their actual types. A permission is a runtime
value even when it is erased. Proof fields impose no further
conditions on copying. -/
namespace Reference.Validity.TupleClass
open TupleReads SignatureRows

variable (runtimeCopy : Field → Bool)

-- spec: types.tuple.dependent types.class.copy.param
def canCopy (x : Field) : Bool :=
  match x.kind with
  | .proof | .logical => true
  | .permission => false
  | .runtime => runtimeCopy x

-- spec: types.tuple.dependent types.class.copy.param
def Copyable (xs : List Field) :=
  (∀ x ∈ xs, x.kind ≠ .permission) ∧
  (∀ x ∈ xs, x.kind = .runtime → runtimeCopy x = true)

-- spec: types.tuple.dependent types.class.copy.param
theorem copy (xs : List Field) :
    xs.all (canCopy runtimeCopy) = true ↔ Copyable runtimeCopy xs := by
  rw [List.all_eq_true]
  constructor
  · intro h
    constructor
    · intro x m bad; have ok := h x m; simp [canCopy,bad] at ok
    · intro x m r; simpa [canCopy,r] using h x m
  · rintro ⟨no,ok⟩ x m
    cases k : x.kind with
    | permission => exact (no x m k).elim
    | runtime => simp [canCopy,k,ok x m k]
    | proof | logical => simp [canCopy,k]

-- spec: types.tuple.dependent types.class.copy.param
def stage : Stage (List Field) (List Field) Unit := Stage.ofDecision
  (fun xs => if xs.all (canCopy runtimeCopy) then .ok xs else .error ())
  (fun xs ys => Copyable runtimeCopy xs ∧ xs = ys)
  (by intro xs ys; rw [guard_success,copy,Except.ok.injEq])

-- spec: types.tuple.dependent types.class.copy.param
theorem proof (pre post : List Field) {x : Field} (p : x.kind = .proof) :
    canCopy runtimeCopy x = true ∧
    (Copyable runtimeCopy (pre ++ x :: post) ↔ Copyable runtimeCopy (pre ++ post)) := by
  have h : canCopy runtimeCopy x = true := by simp [canCopy,p]
  exact ⟨h,by simp [← copy,List.all_append,h]⟩

-- spec: types.tuple.dependent types.class.copy.param
theorem permission (xs : List Field) (m : x ∈ xs) (p : x.kind = .permission) :
    (stage runtimeCopy).check xs = .error () := by
  rw [Stage.errors]; rintro ⟨_,⟨f,_⟩,_⟩; exact f x m p

-- spec: types.tuple.dependent
def duty (other : Field → ScopeEnd.Duty) (x : Field) :=
  match x.kind with
  | .logical | .proof => ScopeEnd.Duty.plain
  | _ => other x

-- spec: types.tuple.dependent
theorem discard (other : Field → ScopeEnd.Duty) {x : Field} (p : x.kind = .proof) (t : Nat) :
    ScopeEnd.Clean (.whole (duty other x) (TupleValues.Value.proof t)) := by
  rw [duty,p]
  exact .plain

end Reference.Validity.TupleClass
