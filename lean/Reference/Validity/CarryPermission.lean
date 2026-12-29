import Reference.Validity.CarryHistory
import Reference.Validity.KeptDeedTransport

/-! An argument carrying a permission retains the original identity
and the entire logical argument vector. Nesting the vector on the right
leaves its terminator distinct from every nonempty application. -/
namespace Reference.Validity.CarryPermission
open VersionRead VersionPath JoinFactFresh CarryParameter CarryGate
open KeptDeedBind (Template)
open KeptDeedCheck (Output)

-- spec: elab.kept logic.kept.deed
def shape {A : Type} (head : Nat) : List (Tree A) → Tree A
  | [] => .rigid head
  | x :: xs => .app x (shape head xs)

-- spec: elab.kept logic.kept.deed
theorem faithful {A : Type} (i j : Nat) (xs ys : List (Tree A)) :
    shape i xs = shape j ys ↔ i = j ∧ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [shape]
  | cons x xs ih =>
    cases ys <;> simp [shape,ih,and_left_comm]

-- spec: elab.kept logic.kept.deed
theorem captured (v : Versions) (n : Nat) (xs : List Fact) :
    read v (shape n xs) = shape n (xs.map (read v)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Tree.app (read v x) (read v (shape n xs)) =
      Tree.app (read v x) (shape n (xs.map (read v)))
    rw [ih]

-- spec: elab.kept logic.kept.deed
def template (t : Template) (_ : Unit) := shape t.head t.indices

-- spec: elab.kept logic.kept.deed
def slot (v : Versions) (a : KeptDeedTerms.Value) : Site Unit Nat :=
  ⟨v,fun _ => ⟨a.id,shape a.head a.indices⟩⟩

-- spec: elab.kept logic.kept.deed
theorem fits (t : Template) (v : Versions) (a : KeptDeedTerms.Value) :
    Fits (template t) () (slot v a) ↔ a.head = t.head ∧ a.indices = t.indices.map (read v) := by
  change shape a.head a.indices = read v (shape t.head t.indices) ↔ _
  rw [captured,faithful]

-- spec: elab.kept logic.kept.deed
theorem transfer {A : Type} (val : Statement → A) (t : Template) (v : Versions)
    (qs : List (TransportStep.Request val)) (a : KeptDeedTerms.Value) (o : Output)
    (ok : KeptDeedTransport.transfer val t v qs (.present a) = .ok o) :
    Fits (template t) () (slot v o.held) ∧
    ((slot v o.held).locals ()).term = a.id ∧ o.source = none := by
  cases (KeptDeedTransport.transferred ..).mp ok
  exact ⟨(fits ..).mpr ⟨rfl,rfl⟩,rfl,rfl⟩

end Reference.Validity.CarryPermission
