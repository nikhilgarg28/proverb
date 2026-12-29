import Reference.Validity.LoanCases

/-! Examples separating shape, proof order and timing. Both
lists in the last case contain exactly one proof, but the outer
proof cannot stand in for the inner one. -/
namespace Reference.Validity.LoanGuards
open LoanShape LoanRead LoanFacts LoanCases LoanCore

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def selfEq {A : Type} (x : A) : VersionRead.Tree A :=
  .app (.app (.rigid 5) (.ref x)) (.ref x)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def selfFact : Ty := selfEq (A := TupleReads.Use) ⟨.slot 0,false⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def double := part (.proof selfFact (part (.proof (fact 0 2) .nil)))

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def facts : Facts := ⟨fun
  | 8 => some (selfEq (some 0))
  | 7 => some (bound (some 0) (some 1))
  | _ => none,7⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def two : Context := context facts 3 datum

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def wire (ts : List Nat) : Group Nat := ⟨.one 0 (.one 1 .nil),ts⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem in_order :
    (stage two [] double).check (wire [8,7]) =
      .ok [datum 0,.proof 8,datum 1,.proof 7] ∧
    (stage two [] double).check (wire [7,8]) = .error () ∧
    (stage two [] double).check (wire [8]) = .error () ∧
    (stage two [] double).check (wire [8,7,7]) = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem interleaved :
    (pipeline two double).check (.place .read 0 (.term (some 8)
      (.place .read 1 (.term none .nil)))) =
      .ok ⟨[datum 0,.proof 8,datum 1,.proof 7],wire [8,7]⟩ ∧
    (pipeline two double).check (.place .read 0 (.place .read 1
      (.term (some 8) (.term (some 7) .nil)))) = .error (.inl ()) := ⟨rfl,rfl⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def no_places : Rows := .proof selfFact .nil

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem inner_empty :
    (pipeline two (pair no_places)).check
      (.place .read 0 (.nested (.term (some 8) .nil) .nil)) = .error (.inl ()) ∧
    (stage two [] (pair no_places)).check ⟨.one 0 (.node .nil [8] .nil),[]⟩ = .error () :=
  ⟨rfl,rfl⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def ghost_part : Rows := .logical (.rigid 5) (part .nil)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem logical :
    (pipeline two ghost_part).check (.place .read 0 (.place .read 1 .nil)) =
      .error (.inl ()) ∧
    (stage two [] ghost_part).check (wire []) = .error () := ⟨rfl,rfl⟩

-- Even an unexpanded inner tuple that contains proofs is passed
-- by one place, with no terms attached to the parent.
-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem intact (child : Rows) :
    (pipeline two (pair child)).check (.place .read 0 (.place .read 1 .nil)) =
      .ok ⟨[datum 0,datum 1],wire []⟩ ∧
    (stage two [] (pair child)).check (wire [7]) = .error () := ⟨rfl,rfl⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def perm : Rows := .place .permission (.rigid 1) (.proof selfFact .nil)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem permission :
    (pipeline (context facts 3 (fun _ => .permission 0 4)) perm).check
      (.place .read 5 (.term (some 8) .nil)) =
        .ok ⟨[.permission 0 4,.proof 8],⟨.one 5 .nil,[8]⟩⟩ ∧
    (pipeline (context facts 3 (fun _ => .permission 0 4)) perm).check
      (.term (some 5) (.term (some 8) .nil)) = .error (.inl ()) := ⟨rfl,rfl⟩

-- spec: core.check.place-tuple.proofs
theorem misplaced :
    (stage two [] cross).check ⟨.one 0 (.node (.one 1 (.one 2 .nil)) [] .nil),[7]⟩ =
      .error () := rfl

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def both := part (.nested (.rigid 0) (part (.proof (fact 0 1) .nil))
  (.proof selfFact .nil))

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def separate (a b : Nat) : Group Nat :=
  ⟨.one 0 (.node (.one 1 .nil) [a] .nil),[b]⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem levels :
    (stage two [] both).check (separate 7 8) = .ok [datum 0,datum 3,.proof 8] ∧
    (stage two [] both).check (separate 8 7) = .error () ∧
    LoanErase.stage.check (separate 7 8) = LoanErase.stage.check (separate 8 7) :=
  ⟨rfl,rfl,rfl⟩

end Reference.Validity.LoanGuards
