import Reference.Validity.LoanFacts
import Reference.Validity.LoanErase
import Reference.Validity.LoanBoundary

/-! Place 0 denotes xs and place 1 denotes i in the direct
example. The state after argument evaluation supplies the observed
identities. A binding of term 7 comes from the surrounding proof
context. The key 3 denotes the one nested tuple, when present. -/
namespace Reference.Validity.LoanCases
open LoanShape LoanRead LoanCheck LoanFacts LoanCore

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def fact (a i : Nat) : Ty := bound (A := TupleReads.Use) ⟨.slot a,false⟩ ⟨.slot i,false⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def part := Rows.place .runtime (.rigid 0)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def triple (a i : Nat) : Rows := part (part (.proof (fact a i) .nil))

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def argument (h : Option Nat) : Source :=
  .place .read 0 (.place .read 1 (.term h .nil))

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def plain (h : Nat) : Group Nat := ⟨.one 0 (.one 1 .nil),[h]⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def direct : Answer := ⟨[datum 0,datum 1,.proof 7],plain 7⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def exampleAt (a i : Nat) := context (known a i 7) 3 datum

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem proof :
    (pipeline (exampleAt 0 1) (triple 0 1)).check (argument none) = .ok direct ∧
    (pipeline (exampleAt 0 1) (triple 0 1)).check (argument (some 7)) = .ok direct ∧
    (LoanCore.stage (exampleAt 0 1) [] (triple 0 1)).check (plain 7) = .ok direct.values :=
  ⟨rfl,rfl,accepted (exampleAt 0 1) (rechecks (known 0 1 7) 3 datum)
    (s := argument none) (r := direct) rfl⟩

-- The trait solver supplies the associated type equality. The
-- generic forwarding step carries a single already checked place.
-- spec: values.place.tuple.proofs
theorem through_trait (resolved : Rows) (eq : resolved = triple 0 1)
    (ordinary : Stage (PermissionPlan.Mode × Nat) Unit Unit) (id : Nat)
    (loan : ordinary.valid (.read,id) ()) :
    (pipeline (exampleAt 0 1) resolved).check (argument none) = .ok direct ∧
    (LoanBoundary.stage ordinary .read resolved).check (.single id) = .ok (.single id) := by
  cases eq
  exact ⟨proof.1,(Stage.accepts ..).mpr (.single (by decide) loan)⟩

-- spec: values.place.tuple.proofs
theorem unproved :
    (pipeline (context ⟨fun _ => none,7⟩ 3 datum) (triple 0 1)).check
      (argument none) = .error (.inr ()) := rfl

-- spec: values.place.tuple.proofs
theorem borrowed :
    (pipeline (exampleAt 0 1) (triple 0 1)).check
      (.place .read 0 (.place .read 1 (.place .read 7 .nil))) = .error (.inl ()) := rfl

-- spec: values.place.tuple.proofs
theorem exclusive :
    (LoanSource.stage .write (triple 0 1)).check
      (.place .write 0 (.place .write 1 (.term (some 7) .nil))) = .error () := rfl

-- spec: values.place.tuple.proofs
theorem after_change :
    (LoanTime.stage (exampleAt 0 1) (triple 0 1) [(1,datum 9)]).check
      (argument (some 7)) = .error (.inr ()) ∧
    (LoanTime.stage (exampleAt 0 9) (triple 0 1) [(1,datum 9)]).check (argument (some 7)) =
      .ok ⟨[datum 0,datum 9,.proof 7],plain 7⟩ := ⟨rfl,rfl⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem other_place :
    (pipeline (exampleAt 2 1) (triple 0 1)).check (argument (some 7)) = .error (.inr ()) ∧
    (LoanCore.stage (exampleAt 2 1) [] (triple 0 1)).check (plain 7) = .error () := ⟨rfl,rfl⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def pair (inner : Rows) := part (.nested (.rigid 0) inner .nil)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def paired : Source := .place .read 2 (.nested (argument none) .nil)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def result : Answer :=
  ⟨[datum 2,datum 3],one 2 (nest (plain 7) empty)⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem in_pair :
    (pipeline (exampleAt 0 1) (pair (triple 1 2))).check paired = .ok result ∧
    (LoanCore.stage (exampleAt 0 1) [] (pair (triple 1 2))).check result.core = .ok result.values :=
  ⟨rfl,accepted (exampleAt 0 1) (rechecks (known 0 1 7) 3 datum) (s := paired) (r := result) rfl⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def cross := pair (part (.proof (fact 0 1) (part .nil)))

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def across : Source :=
  .place .read 0 (.nested (.place .read 1 (.term (some 7) (.place .read 2 .nil))) .nil)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def outerResult : Answer :=
  ⟨[datum 0,datum 3],⟨.one 0 (.node (.one 1 (.one 2 .nil)) [7] .nil),[]⟩⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem about_outer :
    (pipeline (exampleAt 0 1) cross).check across = .ok outerResult ∧
    (LoanCore.stage (exampleAt 0 1) [] cross).check outerResult.core = .ok outerResult.values ∧
    (LoanCore.stage (exampleAt 2 1) [] cross).check outerResult.core = .error () := ⟨rfl,rfl,rfl⟩

-- spec: core.check.place-tuple.proofs
theorem erasure :
    LoanErase.stage.check outerResult.core =
      .ok (.one 0 (.node (.one 1 (.one 2 .nil)) .nil)) :=
  LoanErase.compiled about_outer.1

end Reference.Validity.LoanCases
