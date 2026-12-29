import Reference.Validity.LawProgram
import Reference.Validity.CheckedCases

/-! Proof variables already in scope carry symbolic fact types.
Equal model carriers alone never equate two receiver operations. -/
namespace Reference.Validity.LawApplications
open LawApply LawInvoke WitnessRoute

-- spec: gen.trait.laws
inductive Fact where
  | rel (receiver x y : Nat)
  | same (x y : Nat)
  deriving DecidableEq

-- spec: gen.trait.laws
inductive Arg where
  | value (n : Nat)
  | proof (fact : Fact)

-- spec: gen.trait.laws
def number : Arg → Nat
  | .value n => n
  | .proof _ => 0  -- inaccessible after a successful value check

-- spec: gen.trait.laws
def check : Stage (Arg × Option Fact) Unit Unit :=
  CheckedCases.gate fun
    | (.value _,none) => true
    | (.proof p,some q) => decide (p = q)
    | _ => false

-- spec: gen.trait.laws
def trans (d : Nat) : Telescope Arg (Option Fact) Fact :=
  .binder none fun a => .binder none fun b => .binder none fun c =>
  .binder (some (.rel d (number a) (number b))) fun _ =>
  .binder (some (.rel d (number b) (number c))) fun _ =>
  .conclusion (.rel d (number a) (number c))

-- spec: gen.trait.laws
def keep (d : Nat) : Telescope Arg (Option Fact) Fact :=
  .binder none fun a =>
  .binder (some (.rel d (number a) (number a))) fun _ =>
  .conclusion (.rel d (number a) (number a))

-- spec: gen.trait.laws
def methods : LawSurface.Members Arg (Option Fact) Fact
  | d, 0 => some ⟨.logical,.proof (trans d)⟩
  | d, 1 => some ⟨.logical,.proof (keep d)⟩
  | _, 2 => some ⟨.logical,.proposition⟩
  | d, 3 => some ⟨.runtime,.proof (keep d)⟩
  | _, _ => none

-- spec: gen.trait.laws core.check.evidence
def table : Table
  | 9, .parent 0 => some 6
  | 6, .parent 0 => some 4
  | 9, .associated 1 0 => some 4
  | 6, .requirement 0 => some 4
  | _, _ => none

-- spec: gen.trait.laws
def args : List Arg :=
  [.value 1,.value 2,.value 3,.proof (.rel 4 1 2),.proof (.rel 4 2 3)]

-- spec: gen.trait.laws core.check.evidence
theorem bound :
    (stage check 0 args table [9,4] methods).check ⟨.argument 1,[]⟩ =
      .ok ⟨4,0,args,.rel 4 1 3⟩ := rfl

-- spec: gen.trait.laws core.check.evidence
theorem indirect :
    let use := (stage check 0 args table [9,6] methods).check
    let result := Except.ok (ε := Sum Unit (LawApply.Error Unit)) (Output.mk 4 0 args (.rel 4 1 3 : Fact))
    use ⟨.argument 0,[.parent 0,.parent 0]⟩ = result ∧
    use ⟨.argument 0,[.associated 1 0]⟩ = result ∧
    use ⟨.argument 1,[.requirement 0]⟩ = result := ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.laws
theorem access :
    let use := fun i => (stage check i args table [4] methods).check
    let here : Route := ⟨.argument 0,[]⟩
    use 0 ⟨.argument 1,[]⟩ = .error (.inl ()) ∧
    use 0 ⟨.argument 0,[.parent 0]⟩ = .error (.inl ()) ∧
    use 2 here = .error (.inl ()) ∧ use 3 here = .error (.inl ()) ∧
    use 4 here = .error (.inl ()) := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: gen.trait.laws
theorem arity :
    call check (trans 4) (args.take 4) = .error .tooFew ∧
    call check (trans 4) (args ++ [.value 1]) = .error .tooMany ∧
    call check (trans 4) (args.take 4 ++ [.proof (.rel 4 1 3)]) = .error (.argument ()) :=
  ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.laws
theorem dependent (d a : Nat) :
    call check (keep d) [.value a,.proof (.rel d a a)] = .ok (.rel d a a) := by
  simp [call,check,CheckedCases.gate,Stage.ofDecision,Except.mapError,keep,number]

-- spec: gen.trait.laws
theorem separate (d a : Nat) :
    (check.check (.proof (.same a a),some (.rel d a a))) = .error () := rfl

-- spec: gen.trait.laws core.check.evidence
theorem apart (a s t : Nat) (ne : s ≠ t) :
    call check (keep t) [.value a,.proof (.rel s a a)] = .error (.argument ()) := by
  simp [call,check,CheckedCases.gate,Stage.ofDecision,Except.mapError,keep,number,ne]

end Reference.Validity.LawApplications
