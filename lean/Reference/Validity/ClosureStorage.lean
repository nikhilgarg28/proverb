import Reference.Validity.ClosureInvocation

/-! The interface is static. At a fixed well-scoped site the dynamic
decision for an operation is the one on the capture environment. Any
output (including state changes and any drop obligations) belongs to
that operation. Crossing a key boundary is a separate type check. -/
namespace Reference.Validity.ClosureStorage
open ClosureEntries
open ClosureInvocation (call Supplies Arguments)

-- spec: fn.closure.needs
inductive Action where
  | store | copy | move | drop

-- spec: fn.closure.needs
structure Stored (A : Type) where
  contract : Interface
  fields : A

variable {A B P V : Type}

-- spec: fn.closure.needs
abbrev Operations (A B : Type) := Action → Stage A B Unit

-- spec: fn.closure.needs
def stage (ops : Operations A B) (act : Action) : Stage (Stored A) B Unit where
  check x := (ops act).check x.fields
  valid x := (ops act).valid x.fields
  rejects x := (ops act).rejects x.fields
  accepts _ := (ops act).accepts _
  errors _ := (ops act).errors _

-- spec: fn.closure.needs
theorem captures_only (ops : Operations A B) (act : Action)
    (fields : A) (y z : Interface) :
    (stage ops act).check ⟨y,fields⟩ = (stage ops act).check ⟨z,fields⟩ ∧
    (stage ops act).check ⟨y,fields⟩ = (ops act).check fields := ⟨rfl,rfl⟩

-- spec: fn.closure.needs fn.closure.needs.about
def transport (live : List Nat) (ops : Operations A B) (act : Action)
    (x : Stored A) : Except Unit B := do
  let _ ← ClosureEscape.move live x.contract.keys
  (stage ops act).check x

-- spec: fn.closure.needs fn.closure.needs.about
theorem transported (live : List Nat) (ops : Operations A B) (act : Action)
    (x : Stored A) (o : B) :
    transport live ops act x = .ok o ↔
      ClosureEscape.Fits live x.contract.keys ∧ (ops act).valid x.fields o := by
  rw [transport,bind_ok]
  simp only [ClosureEscape.moved,Stage.accepts]
  exact ⟨fun ⟨_,h,g⟩ => ⟨h.1,g⟩,fun ⟨h,g⟩ => ⟨_,⟨h,rfl⟩,g⟩⟩

-- spec: fn.closure.needs fn.closure.needs.about
def destination (live : List Nat) (ops : Operations A B) (act : Action) :=
  Stage.ofDecision (transport live ops act)
    (fun x o => ClosureEscape.Fits live x.contract.keys ∧ (ops act).valid x.fields o)
    (transported live ops act)

-- spec: fn.closure.needs
abbrev Site (P V : Type) := ContractFrame.Context P V × Arguments

-- spec: fn.closure.needs
def calls (x : Stored A) (sites : List (Site P V)) :=
  sites.mapM (fun p => call p.1 p.2 x.contract)

-- spec: fn.closure.needs fn.contract.find
theorem each_call (x : Stored A) (sites : List (Site P V)) (frames : List (ContractFrame.Frame P V)) :
    calls x sites = .ok frames ↔
      Each (fun p f => Supplies p.1 p.2 x.contract f) sites frames :=
  traverse _ _ sites (fun p _ => ClosureInvocation.supplied p.1 p.2 x.contract) frames

-- spec: fn.closure.needs fn.contract.find
def repeatCalls (x : Stored A) (P V : Type) :=
  Stage.ofDecision (calls (P := P) (V := V) x)
    (fun sites frames => Each (fun p f => Supplies p.1 p.2 x.contract f) sites frames)
    (each_call x)

-- spec: fn.closure.needs fn.contract.find
theorem later_failure (x : Stored A) (a b : Site P V)
    (first : call a.1 a.2 x.contract = .ok f) (later : call b.1 b.2 x.contract = .error err) :
    calls x [a,b] = .error err := by
  simp only [calls,List.mapM_cons,first,later,bind,Except.bind]

end Reference.Validity.ClosureStorage
