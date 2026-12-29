import Reference.Validity.KeptDeedIndex
import Reference.Validity.JoinFactFresh

/-! The caller supplies the resolved type head and index expressions,
a table of interned term identities at captured versions, and the local
equality proof stage. The operand is a single ownership slot left by
ordinary expression checking. Missing syntax and an empty slot differ.
The result moves the very same identity into the declared type. -/
namespace Reference.Validity.KeptDeedBind
open FieldIndices KeptDeedIndex VersionRead VersionPath JoinFactFresh

-- spec: logic.kept.deed
structure Template where
  head : Nat
  indices : List Fact

-- spec: logic.kept.deed
structure Site where
  now : Versions
  intern : Statement → Nat
  solver : Solver

-- spec: logic.kept.deed perm.index-eq logic.kept logic.version
def expected (s : Site) (t : Template) : Shape :=
  ⟨t.head,t.indices.map fun i => s.intern (read s.now i)⟩

-- spec: logic.kept.deed logic.kept logic.version
theorem observed (s : Site) (t : Template) (n : Nat) (h : t.indices[n]? = some p) :
    (expected s t).indices[n]? = some (s.intern (read s.now p)) := by
  simp [expected,h]

-- spec: logic.kept.deed
structure Owned where
  id : Nat
  shape : Shape

-- spec: logic.kept.deed
inductive Source where
  | hole
  | explicit (slot : Option Owned)

-- spec: logic.kept.deed
structure Result where
  source : Option Owned
  held : Owned

-- spec: logic.kept.deed
inductive Failure where
  | missing | unavailable | incompatible

variable (s : Site) (t : Template)

-- spec: logic.kept.deed perm.index-eq perm.value
inductive Valid : Source → Result → Prop where
  | move : Proved s.solver a.shape (expected s t) →
      Valid (.explicit (some a)) ⟨none,⟨a.id,expected s t⟩⟩

-- spec: logic.kept.deed
def assign : Source → Except Failure Result
  | .hole => .error .missing
  | .explicit none => .error .unavailable
  | .explicit (some a) =>
    if accept s.solver a.shape (expected s t) then .ok ⟨none,⟨a.id,expected s t⟩⟩
    else .error .incompatible

-- spec: logic.kept.deed perm.index-eq perm.value
theorem assigned (src : Source) (out : Result) :
    assign s t src = .ok out ↔ Valid s t src out := by
  constructor
  · cases src with
    | hole => intro h; cases h
    | explicit slot =>
      cases slot with
      | none => intro h; cases h
      | some a =>
        rw [assign,guard_success,accepted,Except.ok.injEq]
        rintro ⟨h,rfl⟩
        exact .move h
  · intro h
    cases h with
    | move h => rw [assign,ite_eq_left ((accepted ..).mpr h)]

-- spec: logic.kept.deed
def stage := Stage.ofDecision (assign s t) (Valid s t) (assigned s t)

-- spec: logic.kept.deed
theorem no_hole : assign s t .hole = .error .missing := rfl

-- spec: logic.kept.deed perm.value
theorem spent (h : assign s t src = .ok out) :
    src = .explicit (some a) → out.held.id = a.id ∧ out.source = none ∧
      assign s t (.explicit out.source) = .error .unavailable := by
  cases (assigned ..).mp h
  intro eq; cases eq; exact ⟨rfl,rfl,rfl⟩

-- spec: logic.kept.deed perm.index-eq
theorem indices (a : Owned) (h : assign s t (.explicit (some a)) = .ok out) :
    out.held.shape = expected s t ∧ a.shape.head = t.head ∧
    a.shape.indices.length = t.indices.length ∧
    ∀ x y, (x,y) ∈ a.shape.indices.zip (expected s t).indices →
      x ≠ y → s.solver.valid (x,y) () := by
  cases (assigned ..).mp h with
  | move ok =>
    obtain ⟨head,len,holes⟩ := precise _ _ _ ((accepted ..).mpr ok)
    exact ⟨rfl,head,by simpa [expected] using len,holes⟩

end Reference.Validity.KeptDeedBind
