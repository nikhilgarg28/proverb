import Reference.Validity.LoopExitLocals
import Reference.Validity.Traversal

/-! The expected type is evaluated at the assignment. Checking a named
proof never falls back to search. Ordinary formation and hole search are
separate judgments, each applied to that very statement. -/
namespace Reference.Validity.KeptProofSupply
open VersionRead VersionPath JoinFactFresh

-- spec: logic.kept
abbrev Judge := Stage Statement Unit Unit

-- spec: logic.kept
inductive Source where
  | term (proves : Statement)
  | hole (search : Judge)

-- spec: logic.kept
inductive Error where
  | typeMismatch
  | unproved

-- spec: logic.kept
def Provides (g : Statement) : Source → Prop
  | .term q => q = g
  | .hole j => j.valid g ()

-- spec: logic.kept
def discharge (g : Statement) : Source → Except Error Unit
  | .term q => if q = g then .ok () else .error .typeMismatch
  | .hole j => (j.check g).mapError (fun _ => .unproved)

-- spec: logic.kept
theorem discharged (g : Statement) (s : Source) :
    discharge g s = .ok () ↔ Provides g s := by
  cases s with
  | term => simp [discharge,Provides]
  | hole j =>
    rw [discharge,Provides,← j.accepts]
    cases j.check g <;> simp [Except.mapError]

-- spec: logic.kept
structure Evidence where
  formation : Judge
  source : Source

variable (p : Fact) (v : Versions)

-- spec: logic.kept
def Valid (e : Evidence) (out : Statement) :=
  e.formation.valid out () ∧ Provides out e.source ∧ out = read v p

-- spec: logic.kept
def assign (e : Evidence) : Except Error Statement := do
  let g := read v p
  let _ ← discharge g (.hole e.formation)
  let _ ← discharge g e.source
  return g

-- spec: logic.kept
theorem assigned (e : Evidence) (out : Statement) :
    assign p v e = .ok out ↔ Valid p v e out := by
  simp only [assign,bind_ok,Valid,
    pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨⟨⟩,a,⟨⟩,b,rfl⟩
    exact ⟨(discharged ..).mp a,(discharged ..).mp b,rfl⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨(),(discharged ..).mpr a,(),(discharged ..).mpr b,rfl⟩

-- spec: logic.kept
def stage := Stage.ofDecision (assign p v) (Valid p v) (assigned p v)

-- spec: logic.kept
theorem stale (j : Judge) (q : Statement) (old : q ≠ read v p)
    (ok : j.valid (read v p) ()) :
    assign p v ⟨j,.term q⟩ = .error .typeMismatch := by
  simp [assign,discharge,(j.accepts ..).mpr ok,old,Except.mapError,
    Bind.bind,Except.bind]

-- spec: logic.kept
theorem no_search (g : Statement) (q : Statement) (j : Judge)
    (h : j.valid g ()) (neq : q ≠ g) :
    discharge g (.term q) = .error .typeMismatch ∧ discharge g (.hole j) = .ok () :=
  ⟨by simp [discharge,neq],(discharged ..).mpr h⟩

end Reference.Validity.KeptProofSupply
