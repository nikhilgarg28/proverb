import Reference.Validity.ConstApplication

/-! Identity of well-typed const arguments at one declared value type.
V is the structural value domain (bytes for text), A the domain of already
resolved type and const argument identities. The evaluation table is
defined at applications whose arguments and value are known. An open
application stays opaque. Evaluation errors are outside this judgment. -/
namespace Reference.Validity.ConstIdentity
open ConstDispatch ConstApplication

-- spec: types.arg.const.same
inductive Argument (V A : Type) where
  | closed (source : Nat) (value : V)
  | parameter (binder : Nat)
  | application (decl : Nat) (args : List A)

-- spec: types.arg.const.same
inductive Key (V A : Type) where
  | value (v : V)
  | parameter (binder : Nat)
  | opaqueApp (decl : Nat) (args : List A)
  deriving DecidableEq

variable {V A : Type} (known : Nat → List A → Option V)

-- spec: types.arg.const.same
inductive Denotes : Argument V A → Key V A → Prop where
  | closed : Denotes (.closed origin v) (.value v)
  | parameter : Denotes (.parameter d) (.parameter d)
  | evaluated : known decl args = some v → Denotes (.application decl args) (.value v)
  | pending : known decl args = none → Denotes (.application decl args) (.opaqueApp decl args)

-- spec: types.arg.const.same
def key : Argument V A → Key V A
  | .closed _ v => .value v
  | .parameter p => .parameter p
  | .application d args =>
    match known d args with
    | some v => .value v
    | none => .opaqueApp d args

-- spec: types.arg.const.same
theorem key_iff (x : Argument V A) (k : Key V A) : key known x = k ↔ Denotes known x k := by
  constructor
  · rintro rfl
    cases x with
    | closed => exact .closed
    | parameter => exact .parameter
    | application d args =>
      cases h : known d args with
      | some v => simp only [key, h]; exact .evaluated h
      | none => simp only [key, h]; exact .pending h
  · intro h
    cases h <;> simp_all [key]

-- spec: types.arg.const.same
def Same (x y : Argument V A) : Prop := ∃ k, Denotes known x k ∧ Denotes known y k

-- spec: types.arg.const.same
theorem identity (x y : Argument V A) : Same known x y ↔ key known x = key known y := by
  simp [Same, ← key_iff, eq_comm]

-- spec: types.arg.const.same
theorem closed (left right : Nat) (v w : V) :
    Same known (.closed left v) (.closed right w) ↔ v = w := by
  simp [identity, key]

-- spec: types.arg.const.same
theorem text (table : Nat → List A → Option (List UInt8)) (a b : Nat) (xs ys : List UInt8) :
    Same table (.closed a xs) (.closed b ys) ↔
      ∀ i : Nat, xs[i]? = ys[i]? := by
  rw [closed]
  exact ⟨fun h i => by rw [h], List.ext_getElem?⟩

-- spec: types.arg.const.same
theorem parameter (d : Nat) (y : Argument V A) :
    Same known (.parameter d) y ↔ y = .parameter d := by
  cases y with
  | application n args => cases h : known n args <;> simp [identity, key, h]
  | _ => simp [identity, key, eq_comm]

-- spec: types.arg.const.same
theorem opaque_application (d : Nat) (args : List A) (h : known d args = none) (y : Argument V A) :
    Same known (.application d args) y ↔ y = .application d args := by
  cases y with
  | application m ys =>
    cases other : known m ys <;> simp [identity, key, h, other] <;> grind
  | _ => simp [identity, key, h]

-- spec: types.arg.const.same
theorem evaluated (d : Nat) (args : List A) (v : V) (h : known d args = some v) (y : Argument V A) :
    Same known (.application d args) y ↔ Denotes known y (.value v) := by
  simp [identity, key, h, ← key_iff, eq_comm]

/-- Equal arguments stay equal when more applications become known. -/
-- spec: types.arg.const.same
theorem refinement (later : Nat → List A → Option V)
    (extendsValues : ∀ d xs v, known d xs = some v → later d xs = some v)
    (x y : Argument V A) (same : Same known x y) : Same later x y := by
  obtain ⟨k,hx,hy⟩ := same
  cases k with
  | value v =>
    have kept (z : Argument V A) (a : Denotes known z (.value v)) : Denotes later z (.value v) := by
      cases a with
      | closed => exact .closed
      | evaluated h => exact .evaluated (extendsValues _ _ _ h)
    exact ⟨_, kept x hx, kept y hy⟩
  | parameter => cases hx; cases hy; rw [identity]
  | opaqueApp => cases hx; cases hy; rw [identity]

variable [DecidableEq V] [DecidableEq A]

/-- A request to identify two arguments has a unique shared identity on
success. Its proof context may contain arbitrary propositional hypotheses. -/
-- spec: types.arg.const.same
def compareArgs (_facts : List Prop) (pair : Argument V A × Argument V A) : Except Unit (Key V A) :=
  let k := key known pair.1
  if k = key known pair.2 then .ok k else .error ()

-- spec: types.arg.const.same
theorem comparison (facts : List Prop) (pair : Argument V A × Argument V A) (k : Key V A) :
    compareArgs known facts pair = .ok k ↔ Denotes known pair.1 k ∧ Denotes known pair.2 k := by
  simp only [compareArgs, ← key_iff]
  split <;> simp_all <;> grind

-- spec: types.arg.const.same
def stage (facts : List Prop) : Stage (Argument V A × Argument V A) (Key V A) Unit :=
  Stage.ofDecision (compareArgs known facts) (fun pair k => Denotes known pair.1 k ∧ Denotes known pair.2 k)
    (comparison known facts)

-- spec: types.arg.const.same
theorem proof_irrelevant (left right : List Prop) (x y : Argument V A) :
    compareArgs known left (x,y) = compareArgs known right (x,y) := rfl

/-- Const application uses the same identity relation as type equality.
Ordinary parameters, closed arguments and open applications may all be
supplied as the two dimensions of the selected implementation. -/
-- spec: types.arg.const.same gen.impl.const
theorem joint (x y : Argument V A) (d : Nat) :
    let values : Values (fun _ => Key V A) [d,d] := .cons (key known x) (.cons (key known y) .nil)
    agrees (assignment values) values = true ↔ Same known x y :=
  (twice (V := fun _ => Key V A) d _ _).trans (identity known x y).symm

-- spec: types.arg.const.same
theorem literals (table : Nat → List Nat → Option Nat)
    (texts : Nat → List Nat → Option (List UInt8)) (a b : Nat) :
    Same table (.closed a (2 + 2)) (.closed b 4) ∧
    Same texts (.closed a "north".toUTF8.data.toList) (.closed b [110,111,114,116,104]) := by
  rw [closed, closed]; exact ⟨rfl,rfl⟩

-- spec: types.arg.const.same
theorem proof_cannot_fix (table : Nat → List Nat → Option Nat) (binder origin : Nat) (facts : List Prop) :
    compareArgs table facts (.parameter binder, .closed origin 4) = .error () := by
  simp [compareArgs, key]

-- spec: types.arg.const.same
theorem block (table : Nat → List Nat → Option Nat) (decl cipher aes : Nat)
    (pending : table decl [cipher] = none) (resolved : table decl [aes] = some 16) :
    Same table (.application decl [cipher]) (.application decl [cipher]) ∧
    Same table (.application decl [aes]) (.closed 0 16) ∧
    ¬ Same table (.application decl [cipher]) (.closed 0 16) := by
  simp [identity, key, pending, resolved]

/-- A concrete table realizes both premises of the associated constant
example. Argument 0 is still open and argument 1 denotes Aes. -/
-- spec: types.arg.const.same
theorem block_fixture :
    let table : Nat → List Nat → Option Nat := fun _ xs => if xs = [1] then some 16 else none
    Same table (.application 0 [0]) (.application 0 [0]) ∧
    Same table (.application 0 [1]) (.closed 0 16) ∧
    ¬ Same table (.application 0 [0]) (.closed 0 16) := by
  exact block _ 0 0 1 rfl rfl

end Reference.Validity.ConstIdentity
