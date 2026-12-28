import Reference.Validity.EntryStore

/-! Track an incoming share or a record containing it on paths to
a later use. The type identity includes the charter and both indices.
The use demands the same place at the join. A terminal return owes
only a legal path. A back edge must restore the loop input shape. -/
namespace Reference.Validity.CharterPaths
open EntryStore EntryValue

-- spec: perm.charter
inductive Edge where
  | later | back | terminal

-- spec: perm.charter
structure Path where
  ops : List Op
  edge : Edge

variable (s : Cell)

-- spec: perm.charter
def Valid (p : Path) (out : Cell) :=
  Travel s p.ops out ∧ (p.edge ≠ .terminal → shape out = shape s)

-- spec: perm.charter
def step (p : Path) : Except Unit Cell := do
  let out ← run s p.ops
  match p.edge with
  | .terminal => .ok out
  | _ => if shape out = shape s then .ok out else .error ()

-- spec: perm.charter
theorem stepped (p : Path) (out : Cell) : step s p = .ok out ↔ Valid s p out := by
  rcases p with ⟨ops,edge⟩
  cases edge <;>
    simp [step,Valid,bind_ok,guard_success,traveled]

-- spec: perm.charter
def stage := Stage.ofDecision (step s) (Valid s) (stepped s)

-- spec: perm.charter
def check (xs : List Path) := xs.mapM (step s)

-- spec: perm.charter
theorem checked (xs : List Path) (os : List Cell) :
    check s xs = .ok os ↔ Each (Valid s) xs os :=
  traverse _ _ _ (fun x _ => stepped s x) _

-- spec: perm.charter
def branches := Stage.ofDecision (check s) (Each (Valid s)) (checked s)

-- spec: perm.charter
theorem survives {i : Nat} {p : Path} (h : Each (Valid s) ps os) (path : ps[i]? = some p)
    (live : p.edge ≠ .terminal) :
    ∃ o, os[i]? = some o ∧ Travel s p.ops o ∧ shape o = shape s := by
  induction h generalizing i with
  | nil => simp at path
  | cons first _ ih =>
    cases i with
    | zero =>
      cases path
      exact ⟨_,rfl,first.1,first.2 live⟩
    | succ i => exact ih path

-- spec: perm.charter
def held : Cell := some ([],⟨5,1⟩)

-- spec: perm.charter
theorem returns :
    check held [⟨[.give],.terminal⟩,⟨[.borrow],.later⟩,⟨[.borrow],.back⟩] =
      .ok [none,held,held] := rfl

-- spec: perm.charter
theorem shared :
    check held [⟨[.borrow],.later⟩,⟨[.borrow,.borrow],.later⟩,⟨[.borrow],.back⟩] =
      .ok [held,held,held] := rfl

-- spec: perm.charter
theorem differing :
    check held [⟨[.give],.later⟩,⟨[.borrow],.later⟩] = .error () := rfl

-- spec: perm.charter
theorem loop : step held ⟨[.borrow,.give],.back⟩ = .error () := rfl

-- spec: perm.charter
theorem record :
    check (some ([3],⟨5,1⟩)) [⟨[.give],.later⟩,⟨[],.later⟩] = .error () := rfl

-- spec: perm.charter
theorem forwarded :
    run held [.borrow,.give,.borrow] = .error () ∧
    run held [.borrow,.give] = .ok none ∧ run (some ([],⟨6,2⟩)) [.borrow,.borrow] =
      .ok (some ([],⟨6,2⟩)) := ⟨rfl,rfl,rfl⟩

end Reference.Validity.CharterPaths
