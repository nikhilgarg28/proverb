import Reference.Validity.Traversal
import Reference.Validity.PermissionPlan

/-! Local capture grammar after delimiters and type subtrees have been
identified. A bare identifier admits both readings until name resolution.
A compound type includes a path, an application or a proposition. An
unrecognized operand or invalid sequence of modifiers has no production. -/
namespace Reference.Validity.CaptureSyntax
open PermissionPlan (Mode)

-- spec: syntax.capture.entry
inductive Term where
  | receiver
  | name (n : Nat)
  | compound (ty : Nat)

-- spec: syntax.capture.entry
inductive Marker where
  | plain | shared | exclusive | mutable

-- spec: syntax.capture.entry
structure Raw where
  marker : Option Marker
  term : Option Term

-- spec: syntax.capture.entry
inductive Entry where
  | use (mode : Mode) (term : Term)
  | mutable (term : Term)

-- spec: syntax.capture.entry
inductive Parses : Raw → Entry → Prop where
  | take : Parses ⟨some .plain,some t⟩ (.use .take t)
  | read : Parses ⟨some .shared,some t⟩ (.use .read t)
  | write : Parses ⟨some .exclusive,some t⟩ (.use .write t)
  | receiver : Parses ⟨some .mutable,some .receiver⟩ (.mutable .receiver)
  | name : Parses ⟨some .mutable,some (.name n)⟩ (.mutable (.name n))

-- spec: syntax.capture.entry
def parse : Raw → Except Unit Entry
  | ⟨some .plain,some t⟩ => .ok (.use .take t)
  | ⟨some .shared,some t⟩ => .ok (.use .read t)
  | ⟨some .exclusive,some t⟩ => .ok (.use .write t)
  | ⟨some .mutable,some .receiver⟩ => .ok (.mutable .receiver)
  | ⟨some .mutable,some (.name n)⟩ => .ok (.mutable (.name n))
  | _ => .error ()

-- spec: syntax.capture.entry
theorem parsed (x : Raw) (y : Entry) : parse x = .ok y ↔ Parses x y := by
  constructor
  · rcases x with ⟨_|(_|_|_|_),_|(_|_|_)⟩ <;> intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: syntax.capture.entry
def entries (xs : List Raw) := xs.mapM parse

-- spec: syntax.capture.entry
theorem all_entries (xs : List Raw) (ys : List Entry) :
    entries xs = .ok ys ↔ Each Parses xs ys :=
  traverse parse Parses xs (fun x _ => parsed x) ys

-- spec: syntax.capture.entry
def stage := Stage.ofDecision entries (Each Parses) all_entries

-- spec: syntax.capture.entry
theorem no_rest (xs : List Raw) :
    entries (⟨some .shared,none⟩ :: xs) = .error () := by
  rw [entries,List.mapM_cons]; rfl

-- spec: syntax.capture.entry
theorem mutable_path (ty : Nat) :
    parse ⟨some .mutable,some (.compound ty)⟩ = .error () := rfl

end Reference.Validity.CaptureSyntax
