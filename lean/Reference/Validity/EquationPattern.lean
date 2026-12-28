import Reference.Validity.Stage

/-! Resolved expression trees at a fixed scope. Names include type
arguments and locals include their captured version. Binders have
fresh, rigid identities. A slot stands only for a formal parameter of
the declaration. Ordinary scope and type checks on instantiations are
separate from the syntactic match. -/
namespace Reference.Validity.EquationPattern

-- spec: logic.strategy.equation
inductive Atom where
  | name (id : Nat)
  | ctor (id : Nat)
  | localId (id : Nat)
  | number (value : Int)
  | form (id : Nat)
  | typeName (id : Nat)
  | unlisted (id : Nat)
  deriving DecidableEq

-- spec: logic.strategy.equation
inductive Expr where
  | leaf (a : Atom)
  | app (f x : Expr)
  deriving DecidableEq

-- spec: logic.strategy.equation
inductive Pattern (n : Nat) where
  | slot (i : Fin n)
  | leaf (a : Atom)
  | app (f x : Pattern n)

variable {n : Nat}

-- spec: logic.strategy.equation
abbrev Args (n : Nat) := Fin n → Expr

-- spec: logic.strategy.equation
def fill (a : Args n) : Pattern n → Expr
  | .slot i => a i
  | .leaf k => .leaf k
  | .app f x => .app (fill a f) (fill a x)

-- spec: logic.strategy.equation
def occurs (i : Fin n) : Pattern n → Bool
  | .slot j => decide (i = j)
  | .leaf _ => false
  | .app f x => occurs i f || occurs i x

-- spec: logic.strategy.equation
inductive InLeft (i : Fin n) : Pattern n → Prop where
  | here : InLeft i (.slot i)
  | fn : InLeft i f → InLeft i (.app f x)
  | arg : InLeft i x → InLeft i (.app f x)

-- spec: logic.strategy.equation
theorem seen (i : Fin n) (p : Pattern n) : occurs i p = true ↔ InLeft i p := by
  induction p with
  | slot j =>
    simp only [occurs,decide_eq_true_eq]
    exact ⟨fun h => h ▸ InLeft.here,fun h => by cases h; rfl⟩
  | leaf => exact ⟨fun h => by contradiction,fun h => by contradiction⟩
  | app f x l r =>
    rw [occurs,Bool.or_eq_true,l,r]
    constructor
    · exact fun h => h.elim InLeft.fn InLeft.arg
    · intro h
      cases h with
      | fn h => exact .inl h
      | arg h => exact .inr h

-- spec: logic.strategy.equation
def Covers (p : Pattern n) := ∀ i, InLeft i p

-- spec: logic.strategy.equation
def completeLeft (p : Pattern n) := (List.finRange n).all fun i => occurs i p

-- spec: logic.strategy.equation
theorem covered (p : Pattern n) : completeLeft p = true ↔ Covers p := by
  simp [completeLeft,Covers,seen]

/-- Read the first occurrence. On a shape mismatch the returned
candidate is immaterial, since we check the entire instantiated tree. -/
-- spec: logic.strategy.equation
def readArg (i : Fin n) : Pattern n → Expr → Expr
  | .app f x,.app a b => if occurs i f then readArg i f a else readArg i x b
  | _,t => t

-- spec: logic.strategy.equation
theorem recover (i : Fin n) (p : Pattern n) (a : Args n) (h : InLeft i p) :
    readArg i p (fill a p) = a i := by
  induction p with
  | slot j => cases h; rfl
  | leaf => contradiction
  | app f x l r =>
    rw [fill,readArg]
    split
    · exact l ((seen ..).mp ‹_›)
    · rename_i no
      cases h with
      | fn h => exact False.elim (no ((seen ..).mpr h))
      | arg h => exact r h

-- spec: logic.strategy.equation
def solve (p : Pattern n) (t : Expr) : Option (Args n) :=
  let a := fun i => readArg i p t
  if completeLeft p && decide (fill a p = t) then some a else none

-- spec: logic.strategy.equation
theorem solved (p : Pattern n) (t : Expr) (a : Args n) :
    solve p t = some a ↔ Covers p ∧ fill a p = t := by
  simp only [solve]
  constructor
  · split
    · rename_i h; intro e; cases e; simpa only [Bool.and_eq_true,covered,decide_eq_true_eq] using h
    · intro e; contradiction
  · rintro ⟨all,rfl⟩
    have e : (fun i => readArg i p (fill a p)) = a := funext fun i => recover i p a (all i)
    simp [e,covered,all]

-- spec: logic.strategy.equation
theorem unique (p : Pattern n) (a b : Args n) (all : Covers p)
    (eq : fill a p = fill b p) : a = b :=
  Option.some.inj (((solved ..).mpr ⟨all,eq⟩).symm.trans ((solved ..).mpr ⟨all,rfl⟩))

-- spec: logic.strategy.equation
def spine (owner : Nat) : List (Fin n) → Pattern n
  | [] => .leaf (.name owner)
  | i :: rest => .app (spine owner rest) (.slot i)

-- spec: logic.strategy.equation
theorem in_spine (owner : Nat) (xs : List (Fin n)) (i : Fin n) (h : i ∈ xs) :
    InLeft i (spine owner xs) := by
  induction xs with
  | nil => contradiction
  | cons j rest ih =>
    rw [spine]
    rcases List.mem_cons.mp h with rfl | tail
    · exact .arg .here
    · exact .fn (ih tail)

-- spec: logic.strategy.equation
def head (n owner : Nat) : Pattern n := spine owner (List.finRange n).reverse

-- spec: logic.strategy.equation
theorem full (owner : Nat) : Covers (head n owner) :=
  fun i => in_spine owner _ i (by simp)

end Reference.Validity.EquationPattern
