import Reference.Validity.DecisionAtom

/-! The resolved tree retains all alternatives, including ones not
taken on a particular execution. A branch carries its pattern key.
A universal has its own selection site and the residual formula supplied
by range decomposition. A block contains its resolved local scope. -/
namespace Reference.Validity.DecisionForm
open DecisionAtom DecisionHeader

-- spec: logic.decide.forms logic.facts.flow
inductive Assumption where
  | truth (site : Nat) (positive : Bool)
  | pattern (key : Nat)
  | localFacts (block : Nat)
  | inRange (binder : Nat)
  deriving DecidableEq

-- spec: logic.decide.forms
abbrev Scope := List Assumption

-- spec: logic.decide.forms
inductive Binary where
  | and | or | implies | iff
  deriving DecidableEq

-- spec: logic.decide.forms
inductive Form where
  | boolean (site : Nat)
  | numeric (site : Nat) (kind : Number) (first : Op) (rest : List Op)
  | bits (site : Nat) (op : Equality)
  | comparison (site type : Nat) (op : Equality)
  | call (site : Nat) (sig : Option Signature)
  | excluded (site : Nat) (reason : Excluded)
  | matchesP (site : Nat)
  | guarded (site : Nat) (guard : Form)
  | neg (p : Form)
  | binary (op : Binary) (leftSite : Nat) (left right : Form)
  | branch (guardSite : Nat) (yes no : Form)
  | alternatives (left right : Form)
  | arm (key : Nat) (result : Form)
  | impossible
  | block (key : Nat) (result : Form)
  | unfolded (body : Form)
  | universal (site : Nat) (binder : RangePlan.Binder) (residual : Form)

-- spec: logic.decide.forms
structure Request where
  site : Nat
  scope : Scope
  atom : Atom

-- spec: logic.decide.forms logic.facts.flow
def right (ctx : Scope) (site : Nat) : Binary → Scope
  | .and | .implies => .truth site true :: ctx
  | .or => .truth site false :: ctx
  | .iff => ctx

-- spec: logic.decide.forms logic.facts.flow
def requests (ctx : Scope) : Form → List Request
  | .boolean i => [⟨i,ctx,.boolean⟩]
  | .numeric i k op rest => [⟨i,ctx,.numeric k op rest⟩]
  | .bits i op => [⟨i,ctx,.bits op⟩]
  | .comparison i t op => [⟨i,ctx,.comparison t op⟩]
  | .call i sig => [⟨i,ctx,.application sig⟩]
  | .excluded i reason => [⟨i,ctx,.excluded reason⟩]
  | .matchesP i => [⟨i,ctx,.pattern⟩]
  | .guarded i g => ⟨i,ctx,.pattern⟩ :: requests (.pattern i :: ctx) g
  | .neg p | .unfolded p => requests ctx p
  | .binary op i p q => requests ctx p ++ requests (right ctx i op) q
  | .branch i p q => requests (.truth i true :: ctx) p ++ requests (.truth i false :: ctx) q
  | .alternatives p q => requests ctx p ++ requests ctx q
  | .arm i p => requests (.pattern i :: ctx) p
  | .impossible => []
  | .block i p => requests (.localFacts i :: ctx) p
  | .universal i b p => ⟨i,ctx,.universal b⟩ :: requests (.inRange i :: ctx) p

/-- A semantic predicate on the required checks can be instantiated
with local availability or with a proof obligation. Each branch specifies
its premises without reference to a traversal of the tree. -/
-- spec: logic.decide.forms logic.facts.flow
def Every (ok : Request → Prop) (ctx : Scope) : Form → Prop
  | .boolean i => ok ⟨i,ctx,.boolean⟩
  | .numeric i k op rest => ok ⟨i,ctx,.numeric k op rest⟩
  | .bits i op => ok ⟨i,ctx,.bits op⟩
  | .comparison i t op => ok ⟨i,ctx,.comparison t op⟩
  | .call i sig => ok ⟨i,ctx,.application sig⟩
  | .excluded i reason => ok ⟨i,ctx,.excluded reason⟩
  | .matchesP i => ok ⟨i,ctx,.pattern⟩
  | .guarded i g => ok ⟨i,ctx,.pattern⟩ ∧ Every ok (.pattern i :: ctx) g
  | .neg p | .unfolded p => Every ok ctx p
  | .binary op i p q => Every ok ctx p ∧
    match op with
    | .and | .implies => Every ok (.truth i true :: ctx) q
    | .or => Every ok (.truth i false :: ctx) q
    | .iff => Every ok ctx q
  | .branch i p q => Every ok (.truth i true :: ctx) p ∧ Every ok (.truth i false :: ctx) q
  | .alternatives p q => Every ok ctx p ∧ Every ok ctx q
  | .arm i p => Every ok (.pattern i :: ctx) p
  | .impossible => True
  | .block i p => Every ok (.localFacts i :: ctx) p
  | .universal i b p => ok ⟨i,ctx,.universal b⟩ ∧ Every ok (.inRange i :: ctx) p

-- spec: logic.decide.forms logic.facts.flow
theorem all (ok : Request → Prop) (ctx : Scope) (f : Form) :
    (∀ q ∈ requests ctx f, ok q) ↔ Every ok ctx f := by
  induction f generalizing ctx with
  | binary op _ _ _ l r =>
    cases op <;> simp [requests,Every,right,or_imp,forall_and,l,r]
  | _ => simp_all [requests,Every,or_imp,forall_and]

-- spec: logic.decide.forms logic.facts.flow
theorem split (ctx : Scope) (op : Binary) (i : Nat) (p q : Form) :
    requests ctx (.binary op i p q) =
      requests ctx p ++ requests (right ctx i op) q := rfl

-- spec: logic.decide.forms
theorem unfolding (ctx : Scope) (p : Form) :
    requests ctx (.unfolded p) = requests ctx p := rfl

end Reference.Validity.DecisionForm
