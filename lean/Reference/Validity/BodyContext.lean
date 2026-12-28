import Reference.Validity.OpeningRecord

/-! Ordinary impl placement and alias resolution precede context
formation. An alias here contains its instantiated target. A module
is identified by its compilation tree and resolved path. The rest
of the source information cannot authorize an opening. -/
namespace Reference.Validity.BodyContext
open OpeningAccess
open EquationPattern (Expr)

-- spec: logic.unfold.context
inductive TypeHead where
  | named (unitId id : Nat) (args : List Expr)
  | primitive (id : Nat)
  | tuple (fields : List Expr)
  | builtin (id : Nat) (args : List Expr)
  | alias (id : Nat) (target : TypeHead)

-- spec: logic.unfold.context
def outer : TypeHead → Receiver
  | .named u id _ => .declared u id
  | .primitive id => .primitive id
  | .tuple fs => .tuple fs.length
  | .builtin id _ => .builtin id
  | .alias _ t => outer t

-- spec: logic.unfold.context
inductive Head : TypeHead → Receiver → Prop where
  | named : Head (.named u i args) (.declared u i)
  | primitive : Head (.primitive i) (.primitive i)
  | tuple : Head (.tuple fs) (.tuple fs.length)
  | builtin : Head (.builtin i args) (.builtin i)
  | alias : Head t r → Head (.alias i t) r

-- spec: logic.unfold.context
theorem canonical (t : TypeHead) (r : Receiver) : outer t = r ↔ Head t r := by
  constructor
  · rintro rfl
    induction t with
    | alias _ _ ih => exact .alias ih
    | _ => constructor
  · intro h
    induction h with
    | alias _ ih => exact ih
    | _ => rfl

-- spec: logic.unfold.context
structure Location where
  home : Home
  packageId : Nat
  fileId : Nat
  spelling : List Nat

-- spec: logic.unfold.context
structure Member where
  location : Location
  block : Nat
  traitId : Option Nat
  receiver : TypeHead
  placed : Bool

-- spec: logic.unfold.context logic.unfold.lookup
def caller (m : Member) : Caller := ⟨m.location.home,some (outer m.receiver)⟩

-- spec: logic.unfold.context
def form (m : Member) : Except Unit Caller :=
  if m.placed then .ok (caller m) else .error ()

-- spec: logic.unfold.context
def Forms (m : Member) (c : Caller) :=
  m.placed = true ∧ ∃ r, Head m.receiver r ∧ c = ⟨m.location.home,some r⟩

-- spec: logic.unfold.context
theorem formed (m : Member) (c : Caller) : form m = .ok c ↔ Forms m c := by
  simp only [form,Forms,← canonical]
  cases m.placed <;> simp [caller,eq_comm]

-- spec: logic.unfold.context
theorem placement (m : Member) (u : Unit) : form m = .error u ↔ m.placed = false := by
  cases u
  rw [form]
  cases m.placed <;> simp

-- spec: logic.unfold.context
def stage : Stage Member Caller Unit :=
  ⟨Forms,fun m _ => m.placed = false,form,formed,placement⟩

-- spec: logic.unfold.context logic.unfold.lookup
theorem same (m n : Member) :
    caller m = caller n ↔ m.location.home = n.location.home ∧
      outer m.receiver = outer n.receiver := by simp [caller]

-- spec: logic.unfold.context
theorem shared (m n : Member) :
    (∃ c, Forms m c ∧ Forms n c) ↔ m.placed = true ∧ n.placed = true ∧
      m.location.home = n.location.home ∧ outer m.receiver = outer n.receiver := by
  simp only [← formed,← same,form]
  cases m.placed <;> cases n.placed <;> simp [eq_comm]

-- spec: logic.unfold.context logic.unfold.lookup
theorem alias (m : Member) (id : Nat) :
    form {m with receiver := .alias id m.receiver} = form m := rfl

-- spec: logic.unfold.context
theorem distinct (u i j : Nat) (args more : List Expr) :
    (outer (.named u i args) = outer (.named u j more) ↔ i = j) ∧
    outer (.named u i args) ≠ outer (.primitive i) ∧
    outer (.primitive i) ≠ outer (.builtin i args) ∧
    outer (.builtin i args) ≠ outer (.tuple more) ∧
    (outer (.tuple args) = outer (.tuple more) ↔ args.length = more.length) := by
  simp [outer]

end Reference.Validity.BodyContext
