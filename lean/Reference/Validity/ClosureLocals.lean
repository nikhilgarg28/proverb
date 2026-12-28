import Reference.Validity.ClosureInvocation
import Reference.Validity.MergedFrame

/-! Body entries have declaration positions, unrelated to the places
chosen at any particular call. A name is an additional way to refer
to the same position. For borrowed uses the ordinary place rules
further restrict owned and exclusive operands (including mutability,
prior moves and loans). Consumption goes through the original mode. -/
namespace Reference.Validity.ClosureLocals
open ClosureEntries ClosureInvocation
open ClosureMethod (Entry)
open MergedPlace (Path)
open UnitOperand (Borrow)

-- spec: fn.closure.needs
abbrev Slot := Entry × Nat

-- spec: fn.closure.needs
def named (y : Interface) (label : Nat) : List Slot :=
  y.entries.zipIdx.filter (fun x => decide (x.1.label = some label))

-- spec: fn.closure.needs
theorem lookup (y : Interface) (label : Nat) (e : Entry) (i : Nat) :
    (e,i) ∈ named y label ↔ y.entries[i]? = some e ∧ e.label = some label := by
  rw [named,List.mem_filter,decide_eq_true_eq,List.mk_mem_zipIdx_iff_getElem?]

-- spec: fn.closure.needs fn.contract.explicit.named
theorem same_position (supplied : Supplies c args y f) (m : (e,i) ∈ named y label) :
    ∃ t a, f.entries[i]? = some t ∧ ContractRequest.Routes i e.need a t :=
  bound supplied ((lookup ..).mp m).1

-- spec: fn.closure.needs fn.contract.modes
def access : PermissionPlan.Mode → Borrow
  | .read => .shared
  | .write | .take => .exclusive

-- spec: fn.closure.needs perm.merged
def decl (x : Slot) : MergedFrame.Decl := ((access x.1.need.mode,x.1.need.type),[.slot x.2])

-- spec: fn.closure.needs perm.merged
def declarations (y : Interface) := y.entries.zipIdx.map decl

-- spec: fn.closure.needs fn.contract.find.choice
def bodyEnv (e : MergedScope.Env) (y : Interface) : MergedScope.Env :=
  { e with named := fun p => match p with
    | [.slot i] => (y.entries[i]?.bind Entry.label).isSome
    | _ => e.named p }

-- spec: fn.closure.needs fn.contract.find.choice
theorem direct_name {y : Interface} (pos : y.entries[i]? = some x) (e : MergedScope.Env) :
    (bodyEnv e y).named [.slot i] = x.label.isSome := by simp only [bodyEnv,pos]; rfl

-- spec: fn.closure.needs perm.merged
def stage (e : MergedScope.Env) (y : Interface) := MergedFrame.stage (bodyEnv e y) (declarations y)

-- spec: fn.closure.needs perm.merged
theorem found (e : MergedScope.Env) (y : Interface) (xs : List MergedFrame.Entry)
    (out : MergedFrame.Output) :
    (stage e y).check xs = .ok out ↔ MergedFrame.Valid (bodyEnv e y) (declarations y) xs out :=
  Stage.accepts ..

-- spec: fn.closure.needs fn.contract.modes perm.merged
theorem shared (env : MergedScope.Env) (e : Entry) (i : Nat)
    (h : e.need.mode = .read) (x : PermissionChoice.Candidate) :
    (MergedScope.shelf env (MergedFrame.install env (decl (e,i)))).available
        .exclusive x = false := by
  simp only [MergedFrame.install,decl,h,access]
  exact MergedShape.no_write (MergedShape.opened ..) _ _

end Reference.Validity.ClosureLocals
