import Reference.Validity.TupleFields

/-! Grammar witnesses at the corresponding delimited sites. Rigid
tags 0, 1, 2, 3 and 4 stand for u32, Nat, an arrow, less-than and
less-than-or-equal. The proof obligations are a later judgment. -/
namespace Reference.Validity.TupleSyntaxCases
open SignatureRefs SignatureRows TupleSyntax
open VersionRead (Tree)

-- spec: syntax.type.tuple.dependent
def u32 : Part Nat := ⟨.take,.runtime,.rigid 0⟩

-- spec: syntax.type.tuple.dependent
def arrow : Part Nat := ⟨.take,.logical,.app (.app (.rigid 2) (.rigid 1)) (.rigid 1)⟩

-- spec: syntax.type.tuple.dependent
theorem paren_fn :
    stage.check ⟨[(.absent,some arrow)],false⟩ = .ok (.grouped arrow) := rfl

-- spec: syntax.type.tuple.dependent syntax.type
theorem paren :
    stage.check ⟨[(.absent,some u32)],false⟩ = .ok (.grouped u32) ∧
    stage.check ⟨[(.absent,some u32)],true⟩ = .ok (.components [⟨none,u32⟩]) := ⟨rfl,rfl⟩

-- spec: syntax.type.tuple.dependent
theorem named :
    stage.check ⟨[(.named 7,some u32)],true⟩ = .ok (.components [⟨some 7,u32⟩]) := rfl

-- spec: syntax.type.tuple.dependent
theorem malformed :
    stage.check ⟨[],true⟩ = .error () ∧
    stage.check ⟨[(.missingName,some u32)],false⟩ = .error () ∧
    stage.check ⟨[(.missingColon,some u32)],true⟩ = .error () ∧
    stage.check ⟨[(.named 7,none)],true⟩ = .error () := ⟨rfl,rfl,rfl,rfl⟩

-- spec: syntax.type.tuple.dependent types.tuple.dependent
def fact {A : Type} (op : Nat) (a b : A) : Part A :=
  ⟨.take,.proof,.app (.app (.rigid op) (.ref a)) (.ref b)⟩

-- spec: syntax.type.tuple.dependent types.tuple.dependent
def optionArg : Group :=
  ⟨[(.named 7,some u32),(.absent,some (fact 3 7 0))],false⟩

-- spec: syntax.type.tuple.dependent types.tuple.dependent
def maximum : Group :=
  ⟨[(.named 7,some u32),(.absent,some (fact 4 0 7)),(.absent,some (fact 4 1 7))],false⟩

-- spec: syntax.type.tuple.dependent types.tuple.dependent
def outer := start some

-- spec: syntax.type.tuple.dependent types.tuple.dependent types.tuple
theorem inside_option :
    (TupleFields.pipeline outer 0).check optionArg =
      .ok (TupleFields.pack [⟨.take,.runtime,.rigid 0⟩,fact 3 (.slot 0) (.outer 0)]) := rfl

-- spec: syntax.type.tuple.dependent types.tuple.dependent types.tuple
theorem max_join :
    (TupleFields.pipeline outer 0).check maximum =
      .ok (TupleFields.pack [⟨.take,.runtime,.rigid 0⟩,fact 4 (.outer 0) (.slot 0),
        fact 4 (.outer 1) (.slot 0)]) := rfl

-- spec: syntax.type.tuple.dependent types.tuple.dependent types.tuple
theorem renamed :
    (TupleFields.pipeline outer 0).check optionArg =
      (TupleFields.pipeline outer 0).check
        ⟨[(.named 8,some u32),(.absent,some (fact 3 8 0))],true⟩ := rfl

-- spec: types.tuple.dependent types.tuple
theorem captured :
    (TupleFields.pipeline outer 0).check optionArg ≠
      (TupleFields.pipeline outer 0).check
        ⟨[(.named 0,some u32),(.absent,some (fact 3 0 0))],false⟩ := by
  intro e
  have bad : Root.outer 0 = Root.slot 0 := by
    change Except.ok (α := TupleFields.Record Slot) (ε := Sum (Sum Unit Unit) Unit)
      (TupleFields.pack [⟨.take,.runtime,.rigid 0⟩,fact 3 (.slot 0) (.outer 0)]) =
        .ok (TupleFields.pack [⟨.take,.runtime,.rigid 0⟩,fact 3 (.slot 0) (.slot 0)]) at e
    have eq := (TupleFields.lossless ..).mp (Except.ok.inj e)
    simpa only [List.cons.injEq, fact,Part.mk.injEq,Tree.app.injEq,Tree.ref.injEq,
      true_and,and_true] using eq
  cases bad

end Reference.Validity.TupleSyntaxCases
