import Reference.Validity.SignatureValues

/-! Two orders for computing the ordinary call obligations.
Check the complete result shape independently of how a tuple is
later unpacked. A caller supplies every argument value, including
logical values. A result value belongs only to this invocation. -/
namespace Reference.Validity.CallbackSpecialize
open SignatureRefs SignatureRows SignatureValues
open CallbackScope (Signature Shape)

-- spec: fn.closure.type fn.closure.generic fn.closure.result
structure Values where
  args : List Nat
  results : List Nat

-- spec: fn.closure.type fn.closure.generic fn.closure.result
structure Frame where
  args : List Operand
  shape : Shape
  results : List Operand

variable (e : Outer) (s : Signature)

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def Valid (v : Values) (f : Frame) :=
  Applies e [] s.params v.args f.args ∧ f.shape = s.shape ∧
  Applies e v.args s.results v.results f.results

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def call (v : Values) : Except Unit Frame := do
  let ps ← applyRows e [] s.params v.args
  let rs ← applyRows e v.args s.results v.results
  return ⟨ps,s.shape,rs⟩

-- spec: fn.closure.type fn.closure.generic fn.closure.result
theorem called (v : Values) (f : Frame) :
    call e s v = .ok f ↔ Valid e s v f := by
  rcases f with ⟨ps,k,rs⟩
  simp only [call,bind_ok,applied,pure,Except.pure,Except.ok.injEq,Frame.mk.injEq,Valid]
  constructor
  · rintro ⟨_,a,_,b,rfl,rfl,rfl⟩; exact ⟨a,rfl,b⟩
  · rintro ⟨a,rfl,b⟩; exact ⟨_,a,_,b,rfl,rfl,rfl⟩

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def stage := Stage.ofDecision (call e s) (Valid e s) (called e s)

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def together (v : Values) : Except Unit Frame :=
  if v.args.length = s.params.length ∧ v.results.length = s.results.length then
    .ok ⟨v.args.zip (s.params.map (specialize e v.args)),s.shape,
      v.results.zip (s.results.map (specialize e (v.args ++ v.results)))⟩
  else .error ()

variable {s : Signature}

-- spec: fn.closure.type fn.closure.generic fn.closure.result fn.param.scope
theorem computed (ok : CallbackScope.Valid c x s) (v : Values) (f : Frame) :
    together e s v = .ok f ↔ Valid e s v f := by
  rcases f with ⟨ps,k,rs⟩
  simp only [together,guard_success,Except.ok.injEq,Frame.mk.injEq,Valid,
    batch e ok.1 (fresh c.outer) [] rfl,List.nil_append]
  have res (a : v.args.length = s.params.length) :=
    batch e ok.2.2 (CallbackScope.visible c x) v.args (a.trans (CallbackScope.sizes ok).1)
      v.results rs
  constructor
  · rintro ⟨⟨a,b⟩,rfl,rfl,rfl⟩
    exact ⟨⟨a,rfl⟩,rfl,(batch e ok.2.2 (CallbackScope.visible c x) v.args
      (a.trans (CallbackScope.sizes ok).1) _ _).mpr ⟨b,rfl⟩⟩
  · rintro ⟨⟨a,rfl⟩,rfl,r⟩
    obtain ⟨b,eq⟩ := (res a).mp r
    exact ⟨⟨a,b⟩,rfl,rfl,eq.symm⟩

-- spec: fn.closure.generic fn.closure.result fn.param.scope
theorem agree (ok : CallbackScope.Valid c x s) (v : Values) :
    call e s v = together e s v := by
  have same (f) := (called e s v f).trans (computed e ok v f).symm
  cases a : call e s v with
  | ok f => exact ((same f).mp a).symm
  | error =>
    cases b : together e s v with
    | ok f => cases a.symm.trans ((same f).mpr b)
    | error => rfl

-- spec: fn.closure.type fn.closure.generic fn.closure.result
theorem arity (ok : CallbackScope.Valid c x s) (v : Values) :
    (∃ f, Valid e s v f) ↔
      v.args.length = s.params.length ∧ v.results.length = s.results.length := by
  simp only [← computed e ok,together]
  split
  · exact iff_of_true ⟨_,rfl⟩ (by assumption)
  · exact iff_of_false (by rintro ⟨_,h⟩; cases h) (by assumption)

-- spec: fn.closure.type fn.closure.generic fn.closure.result
theorem caller (ok : Valid e s v f) :
    f.args.map Prod.fst = v.args ∧ f.results.map Prod.fst = v.results :=
  ⟨(supplied _ ok.1).2,(supplied _ ok.2.2).2⟩

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def pipeline (c : CallbackScope.Context) (v : Values) :=
  (CallbackScope.pipeline c).thenDo
    (Stage.ofDecision (fun y => call e y v) (fun y => Valid e y v) (fun y => called e y v))

-- spec: fn.closure.type fn.closure.generic fn.closure.result
theorem from_source (c : CallbackScope.Context) (v : Values) (x : BarSyntax.Bars) (f : Frame) :
    (pipeline e c v).check x = .ok f ↔
      ∃ y, (CallbackScope.pipeline c).valid x y ∧ Valid e y v f := Stage.accepts ..

end Reference.Validity.CallbackSpecialize
