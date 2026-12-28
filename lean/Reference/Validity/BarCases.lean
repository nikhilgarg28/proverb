import Reference.Validity.BarArguments

/-! The type and expression argument judgments of trait-value-syntax.
Atoms 1 and 2 denote the two bound paths, 3 the body and 4 the
ordinary type argument. The path identity is supplied independently
of the text between bars. -/
namespace Reference.Validity.BarCases
open BarSyntax
open BarArguments (pipeline)

-- spec: syntax.any.type
def showBound : Bound := ⟨.plain,.node 1,[]⟩

-- spec: syntax.any.type
def entry (n : Nat) : Raw := ⟨false,some n,[],.bound showBound⟩

-- spec: syntax.any.type
def form (xs : List Raw) : Bars := ⟨xs,false,.arrow (.node 3)⟩

-- spec: syntax.any.type
def one := form [entry 0]

-- spec: syntax.any.type
def packageOf (bs : List BarResolve.Binder) :=
  BarArguments.Output.hidden ⟨bs,.node 3⟩

-- spec: syntax.any.type
theorem arrow :
    (pipeline .type .preludeAny).check [.bars one] = .ok (packageOf [(0,[showBound])]) := rfl

-- spec: syntax.any.type
theorem binding :
    let b : Bound := ⟨.plain,.node 1,[(8,.node 4)]⟩
    let x := form [⟨false,some 0,[],.bound b⟩]
    (pipeline .type .preludeAny).check [.bars x] = .ok (packageOf [(0,[b])]) ∧
    (pipeline .type (.other 0)).check [.bars x] = .error (.inr ()) := ⟨rfl,rfl⟩

-- spec: syntax.any.type fn.closure.type
theorem closure :
    let x : Raw := ⟨false,none,[],.bound ⟨.plain,.node 4,[]⟩⟩
    (pipeline .type (.other 5)).check [.bars (form [x]),.bars ⟨[{x with name := some 7}],false,.none⟩] =
      .ok (.args [.bars ⟨[(none,.node 4)],some (.node 3)⟩,.bars ⟨[(some 7,.node 4)],none⟩]) := rfl

-- spec: syntax.any.type
theorem constructor :
    (pipeline .expression .preludeAny).check [.bars one] =
      .ok (packageOf [(0,[showBound])]) := arrow

-- spec: syntax.any.type
def optionalBound : Bound := ⟨.optional,.node 2,[]⟩

-- spec: syntax.any.type
def marked : Raw := ⟨false,some 0,[showBound],.bound optionalBound⟩

-- spec: syntax.any.type
theorem expression :
    (BarArguments.nested ⟨.expression,.other 8,[.other 6],9,[]⟩ .type .preludeAny).check
      [.bars (form [marked])] =
      .ok (.args [.other 6,.other 9],packageOf [(0,[showBound,optionalBound])]) := rfl

-- spec: syntax.any.type
theorem nested :
    (BarArguments.nested ⟨.type,.other 7,[],9,[]⟩ .type .preludeAny).check [.bars one] =
      .ok (.args [.other 9],packageOf [(0,[showBound])]) := rfl

-- spec: syntax.any.type syntax.type
theorem several :
    (pipeline .type .preludeAny).check [.bars (form [marked,entry 1])] =
      .ok (packageOf [(0,[showBound,optionalBound]),(1,[showBound])]) := rfl

-- spec: syntax.any.type
theorem trailing :
    (pipeline .type .preludeAny).check [.bars {one with comma := true}] =
      .ok (packageOf [(0,[showBound])]) := rfl

-- spec: syntax.any.type
theorem plain :
    (pipeline .type .preludeAny).check [.other 4] = .error (.inr ()) := rfl

-- spec: syntax.any.type
theorem attributed :
    (pipeline .type .preludeAny).check [.bars (form [{entry 0 with attributePresent := true}])] =
      .error (.inl ()) := rfl

-- spec: syntax.any.type fn.closure.type syntax.type
theorem bounds :
    (pipeline .type (.other 2)).check
      [.bars (form [{entry 0 with initial := [⟨.plain,.node 2,[]⟩]}])] = .error (.inr ()) := rfl

-- spec: syntax.any.type
theorem constructor_plain :
    (pipeline .expression .preludeAny).check [.other 4] = .error (.inr ()) := plain

-- spec: syntax.any.type
theorem no_name :
    (pipeline .type .preludeAny).check [.bars (form [{entry 0 with name := none}])] =
      .error (.inr ()) := rfl

-- spec: syntax.any.type
theorem empty :
    (pipeline .type .preludeAny).check [.bars (form [])] = .error (.inr ()) := rfl

-- spec: syntax.any.type
theorem no_result :
    (pipeline .type .preludeAny).check [.bars {one with ending := .none}] =
      .error (.inr ()) := rfl

-- spec: syntax.any.type
theorem two :
    (pipeline .type .preludeAny).check [.bars one,.bars (form [entry 1])] =
      .error (.inr ()) := rfl

-- spec: syntax.any.type fn.closure.type syntax.type
theorem bang :
    let x := entry 0
    (pipeline .type (.other 1)).check [.bars (form [{x with last := .bang}])] =
      .ok (.args [.bars ⟨[(some 0,.never)],some (.node 3)⟩]) ∧
    (pipeline .type (.other 1)).check [.bars (form [{x with last := .bound ⟨.negative,.node 1,[]⟩}])] = .error (.inr ()) ∧
    (pipeline .type (.other 1)).check [.bars (form [{x with last := .bound optionalBound}])] =
      .error (.inr ()) := ⟨rfl,rfl,rfl⟩

-- spec: syntax.any.type
theorem same_text :
    (pipeline .type (.other 0)).check [.bars one] =
      .ok (.args [.bars ⟨[(some 0,.node 1)],some (.node 3)⟩]) ∧
    (pipeline .type .preludeAny).check [.bars one] =
      .ok (packageOf [(0,[showBound])]) := ⟨rfl,arrow⟩

-- spec: syntax.any.type
theorem none_given :
    (pipeline .type .preludeAny).check [] = .error (.inr ()) ∧
    (pipeline .type (.other 1)).check [.bars (form [])] =
      .ok (.args [.bars ⟨[],some (.node 3)⟩]) := ⟨rfl,rfl⟩

-- spec: syntax.any.type syntax.type
theorem incomplete :
    (pipeline .type .preludeAny).check [.bars (form [{entry 0 with last := .missing}])] =
      .error (.inl ()) ∧
    (pipeline .type (.other 4)).check [.bars ⟨[],true,.none⟩] = .error (.inl ()) ∧
    (pipeline .type (.other 4)).check [.bars {one with ending := .dangling}] =
      .error (.inl ()) := ⟨rfl,rfl,rfl⟩

end Reference.Validity.BarCases
