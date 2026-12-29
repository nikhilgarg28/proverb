import Reference.Validity.ContractPublish
import Reference.Validity.MemberAccess

/-! A pair is checked at one resolved substitution. The trait site
has abstract authority. The implementation site supplies the context
for the comparison. The emitted goal has the declaration's header
and binding positions and a proved spelling of every term. -/
namespace Reference.Validity.ContractPair
open OverrideContract ContractSyntax SignatureCall SignatureView

-- spec: gen.trait.contract gen.trait.contract.restate
structure Environment where
  context : ContractAlign.Context
  declaration : ContractPublish.Scope
  implementation : ContractPublish.Scope
  receiver : OpeningAccess.Receiver
  own : Nat
  supers : List Nat
  providers : Nat → Option RestateAccess.Provider

-- spec: gen.trait.contract gen.trait.contract.restate
def original (e : Environment) : ContractPublish.Scope :=
  {e.declaration with frame.owner := .traitMember}

-- spec: gen.trait.contract gen.trait.contract.restate
def localScope (e : Environment) : ContractPublish.Scope :=
  {e.implementation with frame.owner := .restated e.receiver}

-- spec: gen.trait.contract.restate
def catalog (e : Environment) : RestateAccess.Catalog :=
  ⟨e.own,e.supers,ContractAlign.protect e.context.selfType,e.providers⟩

-- spec: gen.trait.contract gen.trait.contract.restate
structure Pair where
  declared : Contract
  written : Contract

-- spec: gen.trait.contract gen.trait.contract.restate
def strip (bs : List Binding) : List SignatureEntry.Entry := bs.map fun b => ⟨b,[]⟩

-- spec: gen.trait.contract gen.trait.contract.restate
theorem stripped (bs : List Binding) : view (strip bs) = bs := by
  simp [view,strip,Function.comp_def]

-- spec: gen.trait.contract gen.trait.contract.restate
def check (e : Environment) (p : Pair) : Except Unit Contract :=
  if p.declared.header = p.written.header then
    (fun bs => Contract.mk p.declared.header (strip bs)) <$>
      RestateFields.check (catalog e) (localScope e).frame
        (view p.declared.fields) (view p.written.fields)
  else .error ()

-- spec: gen.trait.contract gen.trait.contract.restate
def Corresponds (e : Environment) (p : Pair) :=
  p.declared.header = p.written.header ∧
  RestateFields.Fits (catalog e) (localScope e).frame
    (view p.declared.fields) (view p.written.fields)

-- spec: gen.trait.contract gen.trait.contract.restate
theorem matched (e : Environment) (p : Pair) (out : Contract) :
    check e p = .ok out ↔ Corresponds e p ∧
      out = ⟨p.declared.header,strip (view p.written.fields)⟩ := by
  simp only [check,guard_success,map_ok,RestateFields.checked,Corresponds]
  constructor
  · rintro ⟨h,_,⟨a,rfl⟩,rfl⟩; exact ⟨⟨h,a⟩,rfl⟩
  · rintro ⟨⟨h,a⟩,rfl⟩; exact ⟨h,_,⟨a,rfl⟩,rfl⟩

-- spec: gen.trait.contract gen.trait.contract.restate
theorem denied (e : Environment) (p : Pair) (u : Unit) :
    check e p = .error u ↔ ¬ Corresponds e p := by
  cases u
  constructor
  · intro no yes
    have ok := (matched e p _).mpr ⟨yes,rfl⟩
    rw [no] at ok; contradiction
  · intro no
    cases h : check e p with
    | error v => cases v; rfl
    | ok out => exact False.elim (no ((matched ..).mp h).1)

-- spec: gen.trait.contract gen.trait.contract.restate
def stage (e : Environment) : Stage Pair Contract Unit :=
  ⟨fun p out => Corresponds e p ∧ out = ⟨p.declared.header,strip (view p.written.fields)⟩,
    fun p _ => ¬ Corresponds e p,check e,matched e,denied e⟩

-- spec: gen.trait.contract gen.trait.contract.restate gen.trait.default.override
theorem agreement (e : Environment) (p : Pair) (out : Contract) (ok : check e p = .ok out) :
    agree out p.written = .ok (view p.written.fields) ∧
    select p.declared.fields p.written.fields .concrete = view out.fields ∧
    select p.declared.fields p.written.fields .throughBound = view p.declared.fields := by
  obtain ⟨⟨same,_⟩,rfl⟩ := (matched ..).mp ok
  exact ⟨(OverrideContract.matched ..).mpr ⟨same,stripped _,rfl⟩,(stripped _).symm,rfl⟩

-- spec: gen.trait.contract gen.trait.contract.restate
theorem as_declared (e : Environment) (d : Contract) :
    check e ⟨d,d⟩ = .ok ⟨d.header,strip (view d.fields)⟩ := by
  rw [check,ite_eq_left rfl,RestateFields.exact]
  rfl

end Reference.Validity.ContractPair
