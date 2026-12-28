import Reference.Validity.ConstParameter

/-! Index syntax after name resolution and individual term typing.
An index is an atom even when a separate proof relates its value to an
expression. The type checker must not evaluate expressions to admit
arguments. Binding and discharging an equation are separate judgments. -/
namespace Reference.Validity.LogicalIndex
open ConstParameter

-- spec: types.param.index types.param.logical types.param.const gen.trait.logical
inductive Domain where
  | logical (typeId : Nat) (opaqueFlag : Bool)
  | runtime (typeId : Nat)

-- spec: types.param.index types.param.logical types.param.const gen.trait.logical
def declare (_owner : Owner) : Domain → Except Unit Nat
  | .logical t _ => .ok t
  | .runtime _ => .error ()

-- spec: types.param.index types.param.logical types.param.const gen.trait.logical
theorem declaration (owner : Owner) (d : Domain) (t : Nat) :
    declare owner d = .ok t ↔ ∃ opaqueFlag, d = .logical t opaqueFlag := by
  cases d <;> simp [declare, eq_comm]

-- spec: types.param.index types.param.logical types.param.const gen.trait.logical
def declarationStage (owner : Owner) : Stage Domain Nat Unit :=
  Stage.ofDecision (declare owner) (fun d t => ∃ flag, d = .logical t flag) (declaration owner)

-- spec: types.param.const types.param.const.value gen.trait.logical
theorem within (t : Nat) (opaqueFlag : Bool) :
    declare .trait (.logical t opaqueFlag) = .ok t ∧
    admit .trait (supported (.other 3)) = .ok (.other 3) := ⟨rfl,rfl⟩

-- spec: types.param.index types.param.logical
inductive Atom (V : Type) where
  | variableRef (binder : Nat)
  | named (decl : Nat)
  | literal (value : V)

-- spec: types.param.index types.param.logical
inductive Written (V E : Type) where
  | variableRef (binder : Nat)
  | named (decl : Nat)
  | literal (value : V)
  | expression (term : E)

variable {V E : Type}

-- spec: types.param.index types.param.logical
inductive Forms : Written V E → Atom V → Prop where
  | variableRef : Forms (.variableRef b) (.variableRef b)
  | named : Forms (.named d) (.named d)
  | literal : Forms (.literal v) (.literal v)

-- spec: types.param.index types.param.logical
def check : Written V E → Except Unit (Atom V)
  | .variableRef i => .ok (.variableRef i)
  | .named d => .ok (.named d)
  | .literal v => .ok (.literal v)
  | .expression _ => .error ()

-- spec: types.param.index types.param.logical
theorem forms (term : Written V E) (a : Atom V) :
    check term = .ok a ↔ Forms term a := by
  constructor
  · cases term <;> simp [check] <;> rintro rfl <;> constructor
  · intro h; cases h <;> rfl

-- spec: types.param.index types.param.logical
def stage : Stage (Written V E) (Atom V) Unit := Stage.ofDecision check Forms forms

-- spec: types.param.index types.param.logical
theorem refused (term : Written V E) :
    check term = .error () ↔ ∃ e, term = .expression e := by
  cases term <;> simp [check]

-- spec: types.param.index types.param.logical
inductive Origin where
  | parameter | field

/-- A proof for a computed index must relate the actual resolved variable
to the expression in this environment. The binder may be a logical field. -/
-- spec: types.param.index types.param.logical
structure Binding (V E : Type) (vars : Nat → V) (eval : E → V) (i : Nat) (e : E) where
  origin : Origin
  proof : vars i = eval e

variable (vars : Nat → V) (eval : E → V)

-- spec: types.param.index types.param.logical
def useBinding {i : Nat} {e : E} (_b : Binding V E vars eval i e) : Written V E :=
  .variableRef i

-- spec: types.param.index types.param.logical
theorem bound (origin : Origin) (i : Nat) (e : E) (a : Atom V) :
    (∃ b : Binding V E vars eval i e, b.origin = origin ∧
      check (useBinding vars eval b) = .ok a) ↔ vars i = eval e ∧ a = .variableRef i := by
  constructor
  · rintro ⟨b,_,ok⟩
    exact ⟨b.proof, (Except.ok.inj ok).symm⟩
  · rintro ⟨eq,rfl⟩
    exact ⟨⟨origin,eq⟩,rfl,rfl⟩

-- spec: types.param.index
theorem key (KeyType : Type) (keyType i : Nat) :
    declare .structureType (.logical keyType true) = .ok keyType ∧
    check (V := KeyType) (E := Unit) (.variableRef i) = .ok (.variableRef i) := ⟨rfl,rfl⟩

-- spec: types.param.index
theorem pair :
    declare .structureType (.logical 0 false) = .ok 0 ∧
    check (E := Nat) (.literal 4) = .ok (.literal 4) ∧
    ∃ b : Binding Nat Nat (fun _ => 4) Nat.succ 0 3, b.origin = .field ∧
      check (useBinding (fun _ => 4) Nat.succ b) = .ok (.variableRef 0) :=
  ⟨rfl,rfl,(bound _ _ .field 0 3 _).mpr ⟨rfl,rfl⟩⟩

-- spec: types.param.index
theorem expression (m : Nat) :
    check (V := Nat) (.expression (m + 1)) = .error () := rfl

/-- Even a closed expression stays an expression. The same operation on
literals may be used directly as an array length after constant typing. -/
-- spec: types.param.index types.arg.const
theorem closed_operation :
    let product := ConstForm.Expr.compound .literal .literal
    ConstForm.check ⟨.length,true,[],.usize,product⟩ = .ok product ∧
    check (V := Nat) (.expression product) = .error () := ⟨rfl,rfl⟩

end Reference.Validity.LogicalIndex
