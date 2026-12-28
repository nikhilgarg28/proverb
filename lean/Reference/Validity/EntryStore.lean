import Reference.Validity.EntryClose

/-! Projection of ordinary ownership onto one linear permission. A stack of field addresses records where it is packed. A checked helper can borrow a direct value, replace it with its own result of the same type, or take the whole containing value away. Moves change the enclosing location without pinning a token identity to a scope. -/
namespace Reference.Validity.EntryStore
open EntryValue

-- spec: core.check.enter.key core.check.enter.pinned
abbrev Cell := Option (List Nat × Token)

-- spec: core.check.enter.key core.check.enter.pinned
inductive Op where
  | pack (slot : Nat)
  | unpack (slot : Nat)
  | borrow
  | relay (returned : Token)
  | give
  deriving DecidableEq

-- spec: core.check.enter.key core.check.enter.pinned
inductive Moves : Cell → Op → Cell → Prop where
  | pack : Moves (some (xs,t)) (.pack n) (some (n :: xs,t))
  | unpack : Moves (some (n :: xs,t)) (.unpack n) (some (xs,t))
  | borrow : Moves (some ([],t)) .borrow (some ([],t))
  | relay : t.type = y.type → Moves (some ([],t)) (.relay y) (some ([],y))
  | give : Moves (some (xs,t)) .give none

-- spec: core.check.enter.key core.check.enter.pinned
def applyOp : Cell → Op → Except Unit Cell
  | some (xs,t),.pack n => .ok (some (n :: xs,t))
  | some (m :: xs,t),.unpack n => if m = n then .ok (some (xs,t)) else .error ()
  | some ([],t),.borrow => .ok (some ([],t))
  | some ([],t),.relay y => if t.type = y.type then .ok (some ([],y)) else .error ()
  | some _,.give => .ok none
  | _,_ => .error ()

-- spec: core.check.enter.key core.check.enter.pinned
theorem moved (s : Cell) (op : Op) (out : Cell) :
    applyOp s op = .ok out ↔ Moves s op out := by
  constructor
  · rcases s with _|⟨_|⟨m,xs⟩,t⟩ <;> cases op <;> simp only [applyOp,guard_success]
    all_goals try solve | intro h; cases h
    all_goals try solve | intro h; cases h; constructor
    · rintro ⟨h,eq⟩; cases eq; exact .relay h
    · rintro ⟨rfl,eq⟩; cases eq; exact .unpack
  · intro h; cases h <;> simp [applyOp, *]

-- spec: core.check.enter.key core.check.enter.pinned
def stage (s : Cell) := Stage.ofDecision (applyOp s) (Moves s) (moved s)

-- spec: core.check.enter.key core.check.enter.pinned
inductive Travel : Cell → List Op → Cell → Prop where
  | nil : Travel s [] s
  | cons : Moves s a u → Travel u xs t → Travel s (a :: xs) t

-- spec: core.check.enter.key core.check.enter.pinned
def run (s : Cell) : List Op → Except Unit Cell
  | [] => .ok s
  | op :: ops => do run (← applyOp s op) ops

-- spec: core.check.enter.key core.check.enter.pinned
theorem traveled (s : Cell) (xs : List Op) (t : Cell) :
    run s xs = .ok t ↔ Travel s xs t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons x xs ih =>
    rw [run,bind_ok]
    constructor
    · rintro ⟨_,h,g⟩; exact .cons ((moved ..).mp h) ((ih _).mp g)
    · intro h; cases h with
      | cons a b => exact ⟨_,(moved ..).mpr a,(ih _).mpr b⟩

-- spec: core.check.enter.key core.check.enter.pinned
def path (s : Cell) := Stage.ofDecision (run s) (Travel s) (traveled s)

-- spec: core.check.enter.key core.check.enter.pinned
def direct : Cell → Operand
  | some ([],t) => ⟨some t,.move⟩
  | _ => ⟨none,.move⟩

-- spec: core.check.enter.key core.check.enter.pinned
theorem available (s : Cell) (ty : Nat) :
    (EntryValue.stage ty false).check (direct s) = .ok none ↔
    ∃ nonce, s = some ([],⟨ty,nonce⟩) := by
  rw [Stage.accepts]
  change Pass ty false (direct s) none ↔ _
  rw [← taken]
  rcases s with _|⟨_|⟨m,xs⟩,⟨n,v⟩⟩ <;> simp [direct,take]

-- spec: core.check.enter.key core.check.enter.pinned
def shape (s : Cell) := s.map fun x => (x.1,x.2.type)

-- spec: core.check.enter.key core.check.enter.pinned
def Join (left right : Cell) (out : Option (List Nat × Nat)) :=
  shape left = shape right ∧ out = shape left

-- spec: core.check.enter.key core.check.enter.pinned
def merge (left right : Cell) : Except Unit (Option (List Nat × Nat)) :=
  if shape left = shape right then .ok (shape left) else .error ()

-- spec: core.check.enter.key core.check.enter.pinned
theorem merged (left right : Cell) (out : Option (List Nat × Nat)) :
    merge left right = .ok out ↔ Join left right out := by
  simp only [merge,guard_success,Except.ok.injEq,Join,eq_comm (a := out)]

-- spec: core.check.enter.key core.check.enter.pinned
def joinAt (left : Cell) := Stage.ofDecision (merge left) (Join left) (merged left)

-- spec: core.check.enter.key core.check.enter.pinned
theorem unrelated (xs : List Nat) (ty a b : Nat) :
    (joinAt (some (xs,⟨ty,a⟩))).check (some (xs,⟨ty,b⟩)) = .ok (some (xs,ty)) := by
  rw [Stage.accepts]; exact ⟨rfl,rfl⟩

end Reference.Validity.EntryStore
