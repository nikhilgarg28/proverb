import Proverb.RuntimeModel

/-! A match arm's payload telescope and equation are derived from the actual
enum declaration. This is not an assumed exhaustiveness theorem or a proof
supplied by source metadata. Whole-program admission still checks ownership.
The domains precede the equation; all field values include its final binder. -/
namespace Proverb.EnumBranch
abbrev Term := ProofKernel.Term

structure Branch where
  tag : String
  names : List String
  types : List Ty
  domains : List Term
  equation : Term
  body : Stmt
  deriving Inhabited

def Branch.values (branch : Branch) : List Term :=
  (List.range branch.names.length).map fun index => .bound (branch.names.length - index)

/-- A borrowed match observes the model at dispatch. The symbolic read adds no runtime copy. -/
def observation : Stmt → Option (Operand × Arms × Option CaseAccess)
  | .caseE o arms => some (o, arms, none)
  | .casePlace access p arms => some (.copy p, arms, some access)
  | _ => none

def branchOperand (subject : Stmt) (observed : Operand) (names : List String) : Operand :=
  match subject with
  | .casePlace .moveBound place _ => if names.isEmpty then observed else .move place
  | _ => observed

private def entries : Arms → List (String × List String × Stmt)
  | .nil => []
  | .cons tag names body rest => (tag,names,body) :: entries rest

def derive (p : Program) (models : RuntimeModel.Models) (ty : Ty) (value : Term)
    (arms : Arms) (access : Option CaseAccess := none) (exclusiveUnary := false) : Except String (List Branch) := do
  let (shape,variants) ← RuntimeModel.enumModel p models ty
  let arms := entries arms
  unless arms.length == shape.variants.length &&
      (arms.map (·.1)).eraseDups.length == arms.length do
    throw "enum proof branch: arms must cover every variant exactly once"
  (shape.variants.zip variants).mapM fun ((tag,types),fields) => do
    let some (_,names,body) := arms.find? (·.1 == tag) |
      throw "enum proof branch: missing declared variant"
    let arityOK := match access with
      | some (.borrow .mut) => names.isEmpty || (exclusiveUnary && names.length == 1 && fields.length == 1)
      | some (.borrow _) => names.isEmpty
      | some .moveBound | some .shareBound => names.isEmpty || names.length == fields.length
      | none => names.length == fields.length
    unless arityOK && names.eraseDups.length == names.length do
      throw "enum proof branch: payload bindings must match the declared fields"
    let count := fields.length
    let domains := fields.zipIdx.map fun (field,index) => RuntimeModel.shift index field
    let models := models.map fun (name,model) => (name,RuntimeModel.shift count model)
    let fields := (List.range count).map fun index => ProofKernel.Term.bound (count-1-index)
    let constructed ← RuntimeModel.variantValue p models ty tag fields
    let model ← RuntimeModel.type p models ty
    let equation := [model,RuntimeModel.shift count value,constructed].foldl
      ProofKernel.Term.app (.constant "Eq" [1])
    return {tag,names,types,domains,equation,body}

end Proverb.EnumBranch
