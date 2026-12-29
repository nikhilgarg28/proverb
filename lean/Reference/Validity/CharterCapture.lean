import Reference.Validity.CharterResults
import Reference.Validity.StakeProof

/-! Scope exit in the client programs with one proof result or
no result. The environment is the outer scope. At this projection
local facts can supply a checked arm result, but have no outer
binding of their own. Obligations use resolved proposition identities. -/
namespace Reference.Validity.CharterCapture
open ContractOutputs CharterResults

-- spec: perm.charter
structure Arm where
  locals : List Local
  supplied : Source

variable (outer : List Local)

-- spec: perm.charter
def exports (p : Option Nat) (a : Arm) : Except Unit Unit := do
  match p with
  | none => return ()
  | some g =>
    let _ ← CharterResults.check (a.locals ++ outer) g a.supplied
    return ()

-- spec: perm.charter
def Provides (p : Option Nat) (a : Arm) :=
  ∀ g ∈ p, CharterResults.Valid (a.locals ++ outer) g a.supplied g

-- spec: perm.charter
theorem exported (p : Option Nat) (a : Arm) :
    exports outer p a = .ok () ↔ Provides outer p a := by
  cases p with
  | none => simp [exports,Provides,pure,Except.pure]
  | some n =>
    simp only [exports,bind_ok,checked,Provides,pure,Except.pure]
    cases a.supplied <;> simp [CharterResults.Valid]

-- spec: perm.charter
def after : Option Nat → List Local
  | none => outer
  | some g => (.fact g,none) :: outer

-- spec: perm.charter
def Valid (p : Option Nat) (arms : List Arm) (dst : List Local) :=
  (∀ a ∈ arms, Provides outer p a) ∧ dst = after outer p

-- spec: perm.charter
def exitScope (p : Option Nat) (arms : List Arm) : Except Unit (List Local) :=
  if arms.all (fun a => match exports outer p a with
    | .ok _ => true | .error _ => false) then .ok (after outer p) else .error ()

-- spec: perm.charter
theorem exited (p : Option Nat) (arms : List Arm) (dst : List Local) :
    exitScope outer p arms = .ok dst ↔ Valid outer p arms dst := by
  simp only [exitScope,guard_success,List.all_eq_true,Valid,← exported,Except.ok.injEq,
    eq_comm (a := dst)]
  have yes (a : Arm) :
      (match exports outer p a with | .ok _ => true | .error _ => false) = true ↔
        exports outer p a = .ok () := by cases exports outer p a <;> simp
  simp only [yes]

-- spec: perm.charter
def stage (p : Option Nat) := Stage.ofDecision (exitScope outer p) (Valid outer p) (exited outer p)

-- spec: perm.charter
theorem visible (h : Valid outer p arms dst) (g : Nat) :
    Known dst g ↔ g ∈ p ∨ Known outer g := by
  rw [h.2]
  cases p <;> simp [Known,after,exists_or,eq_comm]

-- spec: perm.charter
def localProof (p : Nat) : Arm := ⟨[(.fact p,none)],.implicitProof⟩

-- spec: perm.charter elab.join
theorem both :
    exitScope [] (some 0) [localProof 0,localProof 0] = .ok [(.fact 0,none)] ∧
    CharterResults.check [(.fact 0,none)] 0 .implicitProof = .ok 0 := ⟨rfl,rfl⟩

-- spec: perm.charter elab.join
theorem sibling :
    exports [] (some 0) (localProof 0) = .ok () ∧
    exports [] (some 0) ⟨[],.implicitProof⟩ = .error () ∧
    exitScope [] (some 0) [localProof 0,⟨[],.implicitProof⟩] = .error () := ⟨rfl,rfl,rfl⟩

-- spec: perm.charter
theorem no_export (arms : List Arm) :
    exitScope [] none arms = .ok [] ∧ CharterResults.check [] 0 .implicitProof = .error () := by
  refine ⟨(exited ..).mpr ⟨?_,rfl⟩,rfl⟩
  intro _ _ g m; cases m

-- spec: perm.charter elab.join
theorem local_only :
    CharterResults.check [(.fact 0,none)] 0 .implicitProof = .ok 0 ∧
    exitScope [] none [localProof 0] = .ok [] ∧ CharterResults.check [] 0 .implicitProof = .error () :=
  ⟨rfl,no_export _⟩

-- spec: perm.charter perm.rules elab.join
theorem frozen {old now : Nat} (changed : old ≠ now) :
    let saved := StakeProof.Claim.valid (.frozen old)
    (StakeProof.stage saved).check saved = .ok saved ∧
    (StakeProof.stage (.valid (.frozen now))).check saved = .error () :=
  StakeProof.frozen _ _ changed

-- spec: perm.charter
theorem snapshots :
    (∀ input : Nat, input = input) ∧ ¬ (∀ input : Nat, input = 42) :=
  ⟨fun _ => rfl,fun h => Nat.zero_ne_add_one _ (h 0)⟩

end Reference.Validity.CharterCapture
