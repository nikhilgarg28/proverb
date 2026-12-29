import Reference.Validity.GeneratedPlan

/-! X denotes argument tuples. The definition can only be used with
the original bounds and needs. At a recursive call the interpreter
receives the boolean and its law together, only for a smaller tuple.
The source predicate need only be equivalent to its unfolded body. -/
namespace Reference.Validity.GeneratedRun
open GeneratedBody GeneratedPlan DecisionCall DecisionFact DecisionInput DecisionForm
open CallTree RecursiveCall

variable {n : Nat} {X V B : Type} {arg : X → Fin n → V} {edge : Invokes X}

-- spec: logic.decide.fn logic.decide.itself
abbrev Earlier (s : Source n) (edge : Invokes X) (facts : X → Facts)
    (claim : X → Prop) (x : X) :=
  (y : X) → Next (calls s) edge y x → CanCall s.owner (facts y) → Decision (claim y)

-- spec: logic.decide.fn logic.decide.itself
def recur {s : Source n} {facts : X → Facts} {claim : X → Prop} {x : X}
    (earlier : Earlier s edge facts claim x) (site : Nat) (scope : Scope)
    (existsSite : Request.mk site scope (.application (some (publish s.owner))) ∈
      requests [] s.body) (y : X) (step : edge site x y) (allowed : CanCall s.owner (facts y)) :
    Term (context s) scope (.call site (some (publish s.owner))) (claim y) :=
  let c := StructuralCalls.Call.mk site (s.arguments site)
  let mem : c ∈ calls s := (occurs s c).mpr ⟨_,existsSite,⟨_,rfl,rfl⟩,rfl,rfl⟩
  let d := earlier y ⟨c,mem,step⟩ allowed
  let meaning : Meaning Unit :=
    ⟨fun _ => ((context s) site scope).context.facts,fun _ _ => claim y,fun _ _ => d.result⟩
  .call meaning (publish s.owner) () rfl (fun _ _ => d.correct)

-- spec: logic.decide.fn logic.decide.itself
structure Model (s : Source n) (edge : Invokes X) where
  facts : X → Facts
  claim : X → Prop
  body : X → Prop
  opens : ∀ x, CanCall s.owner (facts x) → (claim x ↔ body x)
  operands : ∀ x, CanCall s.owner (facts x) → Earlier s edge facts claim x →
    Term (context s) [] s.body (body x)

variable {s : Source n} (m : Model s edge)

-- spec: logic.decide.fn
abbrev Allowed (x : X) := CanCall s.owner (m.facts x)

-- spec: logic.decide.fn logic.decide.decider
def step (ok : Checked (context s) [] s.body) (x : X) (a : Allowed m x)
    (smaller : Earlier s edge m.facts m.claim x) : Decision (m.claim x) :=
  let result := DecisionRun.run (m.operands x a smaller) ok
  ⟨result.result,result.correct.trans (m.opens x a).symm⟩

-- spec: logic.decide.fn logic.decide.itself
def decideAt (ok : Checked (context s) [] s.body) (order : WellFounded (Next (calls s) edge)) :
    ∀ x, Allowed m x → Decision (m.claim x) :=
  order.fix (C := fun x => Allowed m x → Decision (m.claim x))
    (fun x smaller a => step m ok x a smaller)

-- spec: logic.decide.fn logic.decide.itself logic.decide.known
theorem equation (ok : Checked (context s) [] s.body) (order : WellFounded (Next (calls s) edge))
    (x : X) (a : Allowed m x) :
    (decideAt m ok order x a).result =
      (DecisionRun.run (m.operands x a (fun y _ => decideAt m ok order y)) ok).result := by
  unfold decideAt
  rw [WellFounded.fix_eq]
  rfl

-- spec: logic.decide.fn logic.decide.facts
theorem signed (ok : Checked (context s) [] s.body) (order : WellFounded (Next (calls s) edge))
    (x : X) (a : Allowed m x) (b : Bool) :
    (decideAt m ok order x a).result = b ↔ (Fact.mk (m.claim x) b).holds :=
  both (decideAt m ok order x a).correct b

-- spec: logic.decide.fn logic.fn.total
def Projection (s : Source n) (B : Type) (method : Method arg edge) :=
  method = .inferred → ∃ tree : X → Fin n → Tree B,
    Projects (DecisionRecursion.header s.parameters .body) (calls s) edge tree

-- spec: logic.decide.fn
abbrev Answer := (x : X) → Allowed m x → Bool

-- spec: logic.decide.fn logic.decide.itself
def generate (input : {method : Method arg edge // Projection s B method}) :
    Except GeneratedPlan.Error (Output arg edge × Answer m) :=
  match h : check input.val s with
  | .error e => .error e
  | .ok p =>
    let ok := (DecisionInput.checked ..).mpr ⟨_,GeneratedPlan.selected _ _ _ h⟩
    let order := terminates _ _ _ h input.property
    .ok (p,fun x a => (decideAt m ok order x a).result)

-- spec: logic.decide.fn logic.decide.decider
def Valid (input : {method : Method arg edge // Projection s B method})
    (out : Output arg edge × Answer m) :=
  GeneratedPlan.Valid input.val s out.1 ∧ ∀ x a, out.2 x a = true ↔ m.claim x

-- spec: logic.decide.fn logic.decide.decider
theorem generated (input : {method : Method arg edge // Projection s B method})
    (out : Output arg edge × Answer m) :
    generate m input = .ok out ↔ Valid m input out := by
  constructor
  · unfold generate
    split
    · intro h; contradiction
    · rename_i p h
      intro eq
      cases eq
      have ok := (DecisionInput.checked ..).mpr ⟨_,GeneratedPlan.selected _ _ _ h⟩
      exact ⟨(GeneratedPlan.checked ..).mp h,
        fun x a => (decideAt m ok (terminates _ _ _ h input.property) x a).correct⟩
  · rcases out with ⟨p,d⟩
    rintro ⟨valid,law⟩
    have accepted : check input.val s = .ok p := (GeneratedPlan.checked ..).mpr valid
    unfold generate
    split
    · rename_i e no; rw [accepted] at no; contradiction
    · rename_i q yes
      obtain rfl := Except.ok.inj (yes.symm.trans accepted)
      apply congrArg (fun fn => Except.ok (q,fn))
      funext x a
      have ok := (DecisionInput.checked ..).mpr ⟨_,GeneratedPlan.selected _ _ _ yes⟩
      exact Bool.eq_iff_iff.mpr
        ((decideAt m ok (terminates _ _ _ yes input.property) x a).correct.trans (law x a).symm)

-- spec: logic.decide.fn
theorem denied (input : {method : Method arg edge // Projection s B method})
    (e : GeneratedPlan.Error) :
    generate m input = .error e ↔ Denied input.val s e := by
  rw [← GeneratedPlan.denied]
  unfold generate
  split <;> simp_all

-- spec: logic.decide.fn
def stage (arg : X → Fin n → V) (B : Type) :
    Stage {method : Method arg edge // Projection s B method}
      (Output arg edge × Answer m) GeneratedPlan.Error :=
  ⟨Valid m,fun input => Denied input.val s,generate m,generated m,denied m⟩

end Reference.Validity.GeneratedRun
