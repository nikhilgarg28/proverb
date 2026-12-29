import Reference.Validity.TupleJoinCases

/-! RFC 0135 marks the free occurrence in the second result. Entry,
return, receipt and release may all differ. The enclosing part's
kind controls the final! exception even through Option. -/
namespace Reference.Validity.TupleTimeCases
open TupleProgram TupleSyntaxCases TupleArithmetic TupleValues TupleReads
open TupleJoinCases (first)
open SignatureRows

-- spec: types.tuple.dependent fn.contract.final
def target : Context := ⟨fun _ => .mutableParam,fun i _ => i == 1,some,.resultList⟩

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
def eqThree (k : Kind) (n : Nat) : Part Nat :=
  ⟨.take,k,.app (.app (.rigid 5) (.ref n)) (.rigid 3)⟩

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
def results (a b : Part Nat) : TupleSyntax.Group :=
  ⟨[(.named 7,some a),(.named 8,some b)],false⟩

-- spec: types.tuple.dependent fn.contract.final
def setting (old now : Nat) : Arm :=
  ⟨rules,⟨fun _ => old,fun _ => now,id⟩,[.term (.runtime old old),.hole]⟩

-- spec: types.tuple.dependent fn.contract.final
theorem final_result (old : Nat) :
    (pipeline target (setting old 3)).check (results u32 (eqThree .proof 0)) =
      .ok [.runtime old old,.proof 0] := rfl

-- spec: types.tuple.dependent fn.contract.final
theorem entry :
    (pipeline {target with marks := fun _ _ => false} (setting 3 4)).check
      (results u32 (eqThree .proof 0)) = .ok [.runtime 3 3,.proof 0] ∧
    (pipeline target (setting 3 4)).check (results u32 (eqThree .proof 0)) =
      .error (.inr ()) := ⟨rfl,rfl⟩

-- spec: types.tuple.dependent fn.contract.final
theorem permission :
    (declare target).check (results u32 ⟨.take,.permission,.app (.rigid 10) (.ref 0)⟩) =
      .ok [⟨.take,.runtime,.rigid 0⟩,
        ⟨.take,.permission,.app (.rigid 10) (.ref ⟨.outer 0,true⟩)⟩] := rfl

-- spec: types.tuple.dependent fn.accessor.final
def yielded : Part Nat := ⟨.write,.runtime,.rigid 0⟩

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
def nestedProof : Part Nat := ⟨.take,.runtime,.app (.rigid 6) (eqThree .proof 7).type⟩

-- spec: types.tuple.dependent fn.contract.final fn.accessor.final
theorem nested :
    (declare target).check (results yielded nestedProof) = .error (.inr ()) := rfl

-- spec: types.tuple.dependent fn.accessor.final
theorem released (old : Nat) :
    (pipeline target {setting old 9 with world := ⟨id,fun _ => 9,fun _ => 3⟩}).check
      (results yielded (eqThree .proof 7)) = .ok [.runtime old old,.proof 0] := rfl

-- spec: types.tuple.dependent fn.accessor.final
theorem by_value :
    (declare target).check (results u32 (eqThree .proof 7)) = .error (.inr ()) := rfl

-- spec: types.tuple.dependent
theorem mutable_local :
    (declare {TupleJoinCases.context with classes := fun _ => .mutableLocal}).check optionArg =
      .error (.inr ()) ∧
    (declare {target with classes := fun _ => .mutableLocal,marks := fun _ _ => false}).check
      (results u32 (eqThree .proof 0)) = .error (.inr ()) := ⟨rfl,rfl⟩

-- spec: types.tuple.dependent fn.contract.final
theorem ordinary :
    (declare {TupleJoinCases.context with classes := fun _ => .mutableParam}).check optionArg =
      .error (.inr ()) ∧
    (declare {target with site := .type}).check (results u32 (eqThree .proof 0)) =
      .error (.inr ()) := ⟨rfl,rfl⟩

-- spec: types.tuple.dependent
theorem stable_names :
    (pipeline {TupleJoinCases.context with classes := fun _ => .immutable} (first 5)).check
      optionArg = .ok [.runtime 0 0,.proof 0] ∧
    (pipeline {TupleJoinCases.context with classes := fun _ => .logical} (first 5)).check
      optionArg = .ok [.runtime 0 0,.proof 0] := ⟨rfl,rfl⟩

end Reference.Validity.TupleTimeCases
