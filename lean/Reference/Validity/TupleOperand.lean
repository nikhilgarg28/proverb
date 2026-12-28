import Reference.Validity.TupleValues

/-! The usual typed operand and proof judgments see the checked
prefix and the substituted expected type. The provider for a hole
returns the identity of its evidence. An omitted field has no
operand and is rejected by the arity judgment. -/
namespace Reference.Validity.TupleOperand
open SignatureRows TupleValues

-- spec: types.tuple.dependent types.struct.literal
inductive Input where
  | term (v : Value)
  | hole

-- spec: types.tuple.dependent types.struct.literal
structure Goal where
  prior : List Value
  type : Expected

-- spec: types.tuple.dependent types.struct.literal
structure Rules where
  term : Stage (Goal × Value) Unit Unit
  prove : Stage Goal Nat Unit

-- spec: types.tuple.dependent types.struct.literal
def agrees : Kind → Kind → Bool
  | .proof,.proof | .permission,.permission | .logical,.logical | .runtime,.runtime => true
  | _,_ => false

-- spec: types.tuple.dependent types.struct.literal
theorem same (a b : Kind) : agrees a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [agrees]

variable (p : Rules) (g : Goal)

-- spec: types.tuple.dependent types.struct.literal
inductive Accepts : Input → Value → Prop where
  | term : g.type.kind = kind v → p.term.valid (g,v) () → Accepts (.term v) v
  | hole : g.type.kind = .proof → p.prove.valid g t → Accepts .hole (.proof t)

-- spec: types.tuple.dependent types.struct.literal
def check : Input → Except Unit Value
  | .term v => if agrees g.type.kind (kind v) then
      (p.term.check (g,v)).map (fun _ => v)
    else .error ()
  | .hole => if agrees g.type.kind .proof then (p.prove.check g).map Value.proof else .error ()

-- spec: types.tuple.dependent types.struct.literal
theorem checked (x : Input) (v : Value) :
    check p g x = .ok v ↔ Accepts p g x v := by
  constructor
  · cases x with
    | term a =>
      rw [check,guard_success,same]
      rintro ⟨k,h⟩
      cases r : p.term.check (g,a) with
      | error => rw [r] at h; cases h
      | ok u =>
        rw [r] at h; cases h
        exact .term k ((p.term.accepts ..).mp r)
    | hole =>
      rw [check,guard_success,same]
      rintro ⟨k,h⟩
      cases r : p.prove.check g with
      | error => rw [r] at h; cases h
      | ok t =>
        rw [r] at h; cases h
        exact .hole k ((p.prove.accepts ..).mp r)
  · intro h
    cases h with
    | term k a => rw [check,ite_eq_left ((same ..).mpr k),(p.term.accepts ..).mpr a]; rfl
    | hole k a => rw [check,ite_eq_left ((same ..).mpr k),(p.prove.accepts ..).mpr a]; rfl

-- spec: types.tuple.dependent types.struct.literal
def stage := Stage.ofDecision (check p g) (Accepts p g) (checked p g)

-- spec: types.tuple.dependent types.struct.literal
theorem obligation (v : Value) : Accepts p g .hole v ↔
    g.type.kind = .proof ∧ ∃ t, p.prove.valid g t ∧ v = .proof t := by
  constructor
  · intro h; cases h with | hole a b => exact ⟨a,_,b,rfl⟩
  · rintro ⟨a,_,b,rfl⟩; exact .hole a b

-- spec: types.tuple.dependent types.struct.literal
theorem unsolved (no : ¬∃ t, p.prove.valid g t) : (stage p g).check .hole = .error () := by
  rw [Stage.errors]
  rintro ⟨v,h⟩
  obtain ⟨_,t,a,_⟩ := (obligation ..).mp h
  exact no ⟨t,a⟩

-- spec: types.tuple.dependent types.struct.literal
theorem classified (ok : Accepts p g x v) : kind v = g.type.kind := by
  cases ok with
  | term h _ | hole h _ => exact h.symm

end Reference.Validity.TupleOperand
