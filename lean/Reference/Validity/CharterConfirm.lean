import Reference.Validity.CharterClients

/-! Align the three inputs of confirm before checking the proof.
An argument called held designates the already checked written borrow.
The unnamed premise is the known identification of the empty stake.
Number n identifies the proposition n = 42. -/
namespace Reference.Validity.CharterConfirm
open CharterResults ContractColumns ContractList ContractOutputs

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
inductive Kind where
  | empty | evidence | held
  deriving DecidableEq

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
def declaration : Signature Kind :=
  [(.exposed none,.empty),(.exposed (some 1),.evidence),(.exposed (some 2),.held)]

variable (env : List Local) (n : Nat)

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
def Valid (args : Args Source) (out : Nat) :=
  ∃ first arg,
    Binds declaration args [(.empty,first),(.evidence,arg),(.held,some .value)] ∧
    first.getD .implicitProof = .implicitProof ∧
    CharterResults.Valid env n (arg.getD .implicitProof) out

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
def run (args : Args Source) : Except Unit Nat := do
  match ← ContractColumns.bind declaration .direct args with
  | [(.empty,first),(.evidence,arg),(.held,some .value)] =>
    match first.getD .implicitProof with
    | .implicitProof => check env n (arg.getD .implicitProof)
    | _ => .error ()
  | _ => .error ()

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem ran (args : Args Source) (out : Nat) : run env n args = .ok out ↔ Valid env n args out := by
  rw [run,bind_ok]
  constructor
  · rintro ⟨xs,align,h⟩
    split at h
    · rename_i first arg eq
      split at h
      · rename_i ok
        exact ⟨_,_,(bound ..).mp align,ok,(checked ..).mp h⟩
      · cases h
    · cases h
  · rintro ⟨first,arg,h,ok,p⟩
    refine ⟨_,(bound ..).mpr h,?_⟩
    simp only [ok,checked]; exact p

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
def stage := Stage.ofDecision (run env n) (Valid env n) (ran env n)

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem positional :
    run [] 42 (.positional [.implicitProof,.written 42,.value]) = .ok 42 := rfl

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem named :
    run [] 42 (.named [(2,.value),(1,.written 42)]) = .ok 42 := rfl

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem relayed :
    run [(.fact 42,none)] 42 (.named [(2,.value)]) = .ok 42 := rfl

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem omitted : run [] 41 (.named [(2,.value)]) = .error () := rfl

-- spec: perm.charter fn.contract.explicit fn.contract.explicit.named
theorem disagrees :
    run [] 41 (.named [(2,.value),(1,.written 42)]) = .error () := rfl

end Reference.Validity.CharterConfirm
