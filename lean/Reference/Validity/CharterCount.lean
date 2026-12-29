import Reference.Validity.CharterExamples
import Reference.Validity.CharterReplay

/-! A shared charter step reads an exact count. Every obligation
here is an equality on closed naturals. A supplied proof must have the
requested type even where a hole could be discharged another way. -/
namespace Reference.Validity.CharterCount
open CharterRecord CharterAccess CharterExamples

-- spec: perm.charter
structure Read where
  receiver : Record
  expected : Option Nat
  returned : Nat

-- spec: perm.charter
def Valid (r : Read) (out : Nat) :=
  CharterRecord.Valid eligible r.receiver r.receiver ∧
  (∀ n ∈ r.expected, r.receiver.payload = n) ∧
  r.returned = r.receiver.payload ∧ out = r.returned

-- spec: perm.charter
def run (r : Read) : Except Unit Nat := do
  let _ ← pass eligible ⟨.erased,r.receiver.declared,.shared,.shared,r.receiver⟩
  if r.expected.getD r.receiver.payload = r.receiver.payload ∧ r.returned = r.receiver.payload
  then .ok r.returned else .error ()

-- spec: perm.charter
theorem ran (r : Read) (out : Nat) : run r = .ok out ↔ Valid r out := by
  rcases r with ⟨v,_|n,i⟩ <;>
    simp only [run,bind_ok,passed,guard_success,Except.ok.injEq] <;>
    simp [Valid,CharterAccess.Valid,eq_comm,and_assoc]

-- spec: perm.charter
def stage := Stage.ofDecision run Valid ran

-- spec: perm.charter
theorem carried (v : Record) (h : CharterRecord.Valid eligible v v) :
    run ⟨v,none,v.payload⟩ = .ok v.payload ∧
    run ⟨v,some v.payload,v.payload⟩ = .ok v.payload :=
  ⟨(ran ..).mpr ⟨h,by simp,rfl,rfl⟩,(ran ..).mpr ⟨h,by simp,rfl,rfl⟩⟩

-- spec: perm.charter
theorem field (n : Nat) :
    let v := wrap 1 3 n
    (StakeProof.stage (.numeric v.payload 42)).check (.numeric 42 42) =
      .ok (.numeric 42 42) ↔ n = 42 := by
  dsimp only
  rw [Stage.accepts]
  change _ = _ ∧ _ = _ ↔ _
  simp [wrap,eq_comm]

-- spec: perm.charter
theorem pre : run ⟨wrap 1 3 42,some 41,42⟩ = .error () := rfl

-- spec: perm.charter
theorem post (v : Record) : stage.check ⟨v,none,v.payload+1⟩ = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,_,bad,_⟩
  exact Nat.succ_ne_self _ bad

-- spec: perm.charter
theorem written :
    StakeProof.supply (.numeric 42 42) (.numeric 42 42) = .ok (.numeric 42 42) ∧
    StakeProof.supply (.numeric 41 42) (.numeric 42 42) = .error () := ⟨rfl,rfl⟩

-- spec: perm.charter
theorem required :
    CharterResults.check [(.fact 42,none)] 42 .implicitProof = .ok 42 ∧
    CharterResults.check [(.fact 42,none)] 41 .implicitProof = .error () ∧
    (41 : Nat) ≠ 42 := ⟨rfl,rfl,by decide⟩

-- spec: perm.charter
theorem impossible :
    CharterResults.check [(.fact 0,none)] 1 .implicitProof = .error () ∧
    (0 : Nat) ≠ 1 := ⟨rfl,by decide⟩

-- spec: perm.charter
inductive Condition where
  | flag (b : Bool)
  | number (n : Nat)

-- spec: perm.charter
def choose : Condition → Except Unit Bool
  | .flag b => if b then .ok true else .ok false
  | .number _ => .error ()

-- spec: perm.charter
theorem chosen (c : Condition) (out : Bool) : choose c = .ok out ↔ c = .flag out := by
  cases c with
  | flag b => cases b <;> simp [choose]
  | number => simp [choose]

-- spec: perm.charter
def branch := Stage.ofDecision choose (fun c out => c = .flag out) chosen

-- spec: perm.charter elab.join
theorem arms :
    choose (.flag true) = .ok true ∧ choose (.flag false) = .ok false ∧
    choose (.number 0) = .error () := ⟨rfl,rfl,rfl⟩

end Reference.Validity.CharterCount
