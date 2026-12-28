import Reference.Validity.GenericAccess
import Reference.Validity.OverrideMember

/-! What information does one resolved method call supply? A call
through parameter evidence has only the trait surface. A selected
implementation may have an authorized restatement. The list of
bindings already contains signature expansions, never the records
that authorized them. Explicit opening is a separate request at the
caller site. The declaration may carry available code even when that
code cannot be exposed here. -/
namespace Reference.Validity.MemberKnowledge
open SignatureEntry SignatureCall SignatureView
open GenericAccess (Build check)

-- spec: gen.trait.default.contract gen.trait.contract.restate
inductive Route where
  | bound
  | inherited (id : Nat)
  | supplied (site : BodyContext.Member) (implementation : List Entry)

-- spec: gen.trait.default.contract gen.trait.contract.restate
def surface (decl : List Entry) : Route → List Binding
  | .bound => select decl [] .throughBound
  | .inherited _ => view decl
  | .supplied _ impl => select decl impl .concrete

-- spec: gen.trait.default.contract gen.trait.contract.restate
theorem views (d i : List Entry) (m : BodyContext.Member) (k : Nat) :
    surface d .bound = view d ∧ surface d (.inherited k) = view d ∧
    surface d (.supplied m i) = view i := ⟨rfl,rfl,rfl⟩

-- spec: gen.trait.default.contract logic.unfold.defaults logic.unfold.generic
def origin : Route → DefaultAccess.Source
  | .bound => .evidence
  | .inherited k => .inherited k
  | .supplied m _ => .supplied m

-- spec: gen.trait.default.contract
structure Call where
  kind : OverrideContract.Kind
  declaration : List Entry
  route : Route
  env : GenericBody.Environment
  id : Nat
  visible : Bool
  coherent : Bool
  code : Option GenericBody.Instance

-- spec: gen.trait.default.contract logic.unfold.generic
def opening (c : Call) : GenericAccess.Call :=
  ⟨c.env,c.visible,c.coherent,[⟨c.id,origin c.route,c.code⟩]⟩

-- spec: gen.trait.default.contract
structure Knowledge where
  signature : List Binding
  opened : Option OpeningRecord.Receipt

-- spec: gen.trait.default.contract
inductive Use where
  | ordinary
  | explicit

-- spec: gen.trait.default.contract logic.unfold.defaults logic.unfold.generic
def inspect (p : BodySite.Place) (b : Build) (c : Call) : Use → Except Unit Knowledge
  | .ordinary => .ok ⟨surface c.declaration c.route,none⟩
  | .explicit =>
    match c.kind with
    | .runtime => .error ()
    | .logical => (check p b (opening c)).map fun r =>
      ⟨surface c.declaration c.route,some r⟩

-- spec: gen.trait.default.contract logic.unfold.defaults logic.unfold.generic
def Permitted (p : BodySite.Place) (c : Call) (u : Use) (out : Knowledge) :=
  out.signature = surface c.declaration c.route ∧
    match u, out.opened with
    | .ordinary, none => True
    | .explicit, some r => c.kind = .logical ∧ GenericAccess.Valid p (opening c) r
    | _, _ => False

-- spec: gen.trait.default.contract logic.unfold.defaults logic.unfold.generic
theorem accepted (p : BodySite.Place) (b : Build) (c : Call) (u : Use) (out : Knowledge) :
    inspect p b c u = .ok out ↔ Permitted p c u out := by
  rcases out with ⟨s,o⟩
  cases u with
  | ordinary => cases o <;> simp [inspect,Permitted,eq_comm]
  | explicit =>
    cases k : c.kind <;> cases o <;> simp only [inspect,k,Permitted,← GenericAccess.accepted p _ b]
    all_goals cases h : check p b (opening c) <;> simp [Except.map,eq_comm]

-- spec: gen.trait.default.contract
def stage (p : BodySite.Place) (b : Build) (c : Call) : Stage Use Knowledge Unit :=
  Stage.ofDecision (inspect p b c) (Permitted p c) (accepted p b c)

end Reference.Validity.MemberKnowledge
