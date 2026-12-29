import Reference.Validity.SignatureConcat

/-! Resolve the two incoming lists before the two outgoing lists.
The body sees the incoming scope. Its free occurrences include the
explicit values, permissions and proof terms supplied on return. -/
namespace Reference.Validity.ContractScope
open SignatureRefs SignatureRows
open VersionRead (Tree refs)

-- spec: fn.contract.scope fn.result.named fn.contract.sugar fn.param.scope
structure Header where
  params : List Row
  needs : List Row
  results : List Row
  gives : List Row
  body : Tree Nat

-- spec: fn.contract.scope fn.result.named fn.contract.sugar fn.param.scope
structure Checked where
  incoming : List Slot
  outgoing : List Slot
  body : Tree Root

-- spec: fn.contract.scope fn.contract.sugar fn.param.scope
def input (h : Header) := h.params ++ h.needs

-- spec: fn.contract.scope fn.contract.sugar fn.result.named
def output (h : Header) := h.results ++ h.gives

-- spec: fn.contract.scope fn.contract.sugar fn.param.scope fn.result.named
def locals (s : Scope) (h : Header) := after s 0 (input h)

-- spec: fn.contract.scope fn.contract.sugar fn.result.named
def promises (s : Scope) (h : Header) := after (locals s h) (input h).length h.results

variable (s : Scope)

-- spec: fn.contract.scope fn.result.named fn.contract.sugar fn.param.scope
def Valid (h : Header) (o : Checked) :=
  (∃ ps ns, Binds s 0 h.params ps ∧ Binds (after s 0 h.params) h.params.length h.needs ns ∧
    o.incoming = ps ++ ns) ∧
  (∃ rs gs, Binds (locals s h) (input h).length h.results rs ∧
    Binds (promises s h) ((input h).length+h.results.length) h.gives gs ∧
    o.outgoing = rs ++ gs) ∧
  Resolves (locals s h) h.body o.body

-- spec: fn.contract.scope fn.result.named fn.contract.sugar fn.param.scope
def check (h : Header) : Except Unit Checked := do
  let ins ← bindRows s 0 (input h)
  let outs ← bindRows (locals s h) (input h).length (output h)
  let b ← resolve (locals s h) h.body
  return ⟨ins,outs,b⟩

-- spec: fn.contract.scope fn.result.named fn.contract.sugar fn.param.scope
theorem joined (h : Header) (o : Checked) :
    Valid s h o ↔ Binds s 0 (input h) o.incoming ∧
      Binds (locals s h) (input h).length (output h) o.outgoing ∧
      Resolves (locals s h) h.body o.body := by
  simp only [Valid, input,output,promises,SignatureConcat.split,Nat.zero_add]

-- spec: fn.contract.scope fn.result.named fn.contract.sugar fn.param.scope
theorem checked (h : Header) (o : Checked) :
    check s h = .ok o ↔ Valid s h o := by
  simp only [check,bind_ok,bound,resolved,pure,Except.pure,Except.ok.injEq,joined]
  constructor
  · rintro ⟨_,a,_,b,_,c,rfl⟩; exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩; exact ⟨_,a,_,b,_,c,rfl⟩

-- spec: fn.contract.scope fn.result.named fn.contract.sugar fn.param.scope
def stage := Stage.ofDecision (check s) (Valid s) (checked s)

-- spec: fn.contract.scope fn.result.named fn.contract.sugar
def bodyFirst (h : Header) : Except Unit Checked := do
  let b ← resolve (locals s h) h.body
  let ps ← bindRows s 0 h.params
  let ns ← bindRows (after s 0 h.params) h.params.length h.needs
  let rs ← bindRows (locals s h) (input h).length h.results
  let gs ← bindRows (promises s h) ((input h).length+h.results.length) h.gives
  return ⟨ps ++ ns,rs ++ gs,b⟩

-- spec: fn.contract.scope fn.result.named fn.contract.sugar
theorem separated (h : Header) (o : Checked) :
    bodyFirst s h = .ok o ↔ Valid s h o := by
  simp only [bodyFirst,bind_ok,bound,resolved,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨_,b,_,p,_,n,_,r,_,g,rfl⟩
    exact ⟨⟨_,_,p,n,rfl⟩,⟨_,_,r,g,rfl⟩,b⟩
  · rcases o with ⟨a,c,b⟩
    rintro ⟨⟨_,_,p,n,e⟩,⟨_,_,r,g,f⟩,h⟩
    exact ⟨_,h,_,p,_,n,_,r,_,g,by rw [← e,← f]⟩

-- spec: fn.contract.scope fn.result.named fn.contract.sugar
theorem agree (h : Header) : check s h = bodyFirst s h := by
  cases c : check s h with
  | ok o => exact ((separated ..).mpr ((checked ..).mp c)).symm
  | error x =>
    cases f : bodyFirst s h with
    | ok o => cases c.symm.trans ((checked ..).mpr ((separated ..).mp f))
    | error y => rfl

end Reference.Validity.ContractScope
