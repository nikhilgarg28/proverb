import Reference.Validity.DeterminePlan
import Reference.Validity.PermissionPlanCases

/-! Call projections for RFC 0003. The indices 1, 2 and 4 stand for
one, one half and one quarter in the fraction examples. For lookup,
keep the permission head and all its other indices fixed. The context
offers the named place for each fully normalized instance. -/
namespace Reference.Validity.DetermineCases
open DetermineInputs DetermineTree DetermineSignature
open DetermineAgreement (Holes choose)
open PermissionPlanCases

-- spec: fn.contract.determined
def noHoles : Holes := fun _ _ => false

-- spec: fn.contract.determined
def simple (ins : List Input) (ns : List Need) (gs : List (Term Key) := []) : Call :=
  ⟨ins,ns,gs,fun _ => none,fun _ => none⟩

-- spec: fn.contract.determined
def cell (key : A) : Term A := .app (.app (.fixed 0) (.ref (.slot 0))) (.generic key)

-- spec: fn.contract.determined
def readOne (v : Option Nat) (f : Option Nat) : Call :=
  { simple [.fixed 1] [match f with
      | some t => .passed (cell (.logical 0,t))
      | none => .omitted (cell (.logical 0))] with written := fun _ => v }

-- spec: fn.contract.determined
theorem entry : (stage noHoles).check (readOne none (some 4)) =
    .ok ⟨[cell (.logical 0,4)],[]⟩ := rfl

-- spec: fn.contract.determined
theorem fraction : (stage noHoles).check (readOne (some 1) none) =
    .ok ⟨[cell (.logical 0,1)],[]⟩ := rfl

-- spec: fn.contract.determined
theorem disagree : (stage noHoles).check (readOne (some 1) (some 2)) = .error () := rfl

-- spec: fn.contract.determined
theorem proof : (stage (fun t v => decide (t = 7 ∧ v = 8))).check (readOne (some 8) (some 7)) =
    .ok ⟨[cell (.logical 0,8)],[]⟩ := rfl

-- spec: fn.contract.determined
theorem permission :
    choose noHoles (simple [.fixed 1,cell (.logical 0,4)] []) (.logical 0) = .ok 4 := rfl

-- spec: fn.contract.determined
def alive (p : A) : Term A := .app (.fixed 3) (.generic p)

-- spec: fn.contract.determined
def touch (k : Option Nat) : Call :=
  { simple [] [.omitted (alive (.logical 0))] with written := fun _ => k }

-- spec: fn.contract.determined
theorem from_reference :
    (stage noHoles).check
      { touch none with ordinary := [.app (.app (.fixed 4) (.generic (.logical 0,5))) (.fixed 6)] } =
        .ok ⟨[alive (.logical 0,5)],[]⟩ := rfl

-- spec: fn.contract.determined fn.contract.find
def lookup : Call → Output → List PermissionPlan.Entry
  | _,⟨[.app _ (.generic (_,v))],_⟩ => [need .read v]
  | _,_ => []

-- spec: fn.contract.determined fn.contract.find
def single := ctx [item 41 true 2]

-- spec: fn.contract.determined fn.contract.find
def both := ctx [item 42 true 4,item 41 true 2]

-- spec: fn.contract.determined fn.contract.find
theorem no_fraction : DeterminePlan.run noHoles lookup ⟨readOne none none,none,single,[]⟩ =
    .error (.inl ()) := rfl

-- spec: fn.contract.determined fn.contract.find
theorem no_lifetime :
    DeterminePlan.run noHoles lookup ⟨touch none,none,single,[]⟩ = .error (.inl ()) := rfl

local macro "read_place" : tactic =>
  `(tactic| (
    apply (DeterminePlan.ran ..).mpr
    refine ⟨(DetermineSignature.ran ..).mp rfl, ?_⟩
    change PermissionPlan.Fills both [] [need .read 2] [⟨41,.read⟩]
    apply (PermissionPlan.filled ..).mp
    simp only [PermissionPlan.fill,PermissionPlan.pick,need,PermissionChoice.pipeline,
      PermissionType.before,PermissionChoice.stage,PermissionChoice.search,
      PermissionChoice.choose,PermissionChoice.unnamedTest,PermissionChoice.test,
      PermissionPlan.scope, List.find?_cons, PermissionNotation.code,both,ctx,item]
    rfl))

-- spec: fn.contract.determined fn.contract.find
theorem lifetime : DeterminePlan.run noHoles lookup ⟨touch (some 2),none,both,[]⟩ =
    .ok ⟨⟨[alive (.logical 0,2)],[]⟩,[⟨41,.read⟩]⟩ := by read_place

/- A named ordinary parameter's value is a slot reference, even when
   its logical type is Frac or Lifetime. Read the actual slot at lookup. -/
-- spec: fn.contract.determined fn.contract.find
def bySlot (v : Nat) : Call → Output → List PermissionPlan.Entry
  | _,⟨[.app _ (.ref (.slot _))],_⟩ => [need .read v]
  | _,_ => []

-- spec: fn.contract.determined fn.contract.find
theorem ordinary_fraction :
    let t := Term.app (.app (.fixed 0) (.ref (.slot 0))) (.ref (.slot 1))
    DeterminePlan.run noHoles (bySlot 2)
      ⟨simple [.fixed 1,.fixed 2] [.omitted t],none,both,[]⟩ =
        .ok ⟨⟨[.app (.app (.fixed 0) (.ref (.slot 0))) (.ref (.slot 1))],[]⟩,[⟨41,.read⟩]⟩ := by read_place

-- spec: fn.contract.determined fn.contract.find
theorem ordinary_lifetime :
    DeterminePlan.run noHoles (bySlot 2)
      ⟨simple [.fixed 5] [.omitted (.app (.fixed 3) (.ref (.slot 0)))],none,both,[]⟩ =
        .ok ⟨⟨[.app (.fixed 3) (.ref (.slot 0))],[]⟩,[⟨41,.read⟩]⟩ := by read_place

end Reference.Validity.DetermineCases
