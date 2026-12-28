import Reference.Validity.AliasProgram

/-! A binding starts with the value of its operand and seals the final typed field tree at the first exit. The output records the exact observations, surviving name, store, exit plan, checked tree and unconsumed suffix. The field judgment supplies the tree after any required dependency checks. -/
namespace Reference.Validity.AliasExecute
open AliasBind AliasProgram AliasStep AliasBody YieldBase

variable {S V : Type}

-- spec: values.alias values.alias.meaning
structure Input (S V : Type) where
  arg : Arg S
  items : List (Item V)

-- spec: values.alias values.alias.meaning
structure Output (S V : Type) where
  name : Binding
  body : AliasBody.Output S V
  exit : BundleWhole.Out V
  tail : List (Item V)

-- spec: values.alias values.alias.meaning
structure Context (S V : Type) where
  solver : SepHoles.Solver
  prior : List SepPair.Use
  env : BundleIndex.Env
  key : Nat
  block : Nat
  mode : Loan
  layout : Layout S V
  tree : S → ScopeEnd.Tree V

variable (c : Context S V)

-- spec: values.alias values.alias.meaning
def leave (i : Input S V) (o : AliasBody.Output S V) : BundleWhole.Path V :=
  ⟨i.items.map stamp,c.tree o.state⟩

-- spec: values.alias values.alias.meaning
def execute (i : Input S V) : Except Unit (Output S V) := do
  let start ← enter c.solver c.prior c.env c.key c.block c.mode i.arg
  if ScopeReturn.whole (c.tree start.initial) then do
    let body := split start.name.key start.name.block i.items
    let r ← AliasBody.run c.solver (active start.name c.prior)
      start.name.key start.name.mode c.layout start.initial body.lines
    let endAt ← BundleWhole.check start.name.key start.name.block (leave c i r)
    return ⟨start.name,r,endAt,body.tail⟩
  else .error ()

-- spec: values.alias values.alias.meaning
def Valid (i : Input S V) (out : Output S V) :=
  ∃ x cut, Opens c.solver c.prior c.env c.key c.block c.mode i.arg ⟨out.name,x⟩ ∧
    ScopeReturn.Whole (c.tree x) ∧ Exact out.name.key out.name.block i.items cut ∧
    Runs c.solver (active out.name c.prior) out.name.key out.name.mode c.layout x cut.lines out.body ∧
    BundleWhole.Good out.name.key out.name.block (leave c i out.body) out.exit ∧ cut.tail = out.tail

-- spec: values.alias values.alias.meaning
theorem executed (i : Input S V) (out : Output S V) :
    execute c i = .ok out ↔ Valid c i out := by
  rw [execute,bind_ok]
  constructor
  · rintro ⟨⟨n,x⟩,h,r⟩
    rw [guard_success,ScopeReturn.intact] at r
    obtain ⟨initial,r⟩ := r
    rw [bind_ok] at r
    obtain ⟨b,u,f⟩ := r
    rw [bind_ok] at f
    obtain ⟨t,a,g⟩ := f
    cases g
    exact ⟨x,_,(entered ..).mp h,initial,partitioned ..,(computed ..).mp u,(BundleWhole.checked ..).mp a,rfl⟩
  · rcases out with ⟨name,b,e,tail⟩
    rintro ⟨x,d,h,initial,a,u,t,z⟩
    have eq := (unique ..).mpr a
    refine ⟨_,(entered ..).mpr h,?_⟩
    rw [guard_success,ScopeReturn.intact]
    refine ⟨initial,?_⟩
    rw [bind_ok]
    dsimp only at *
    rw [eq]
    refine ⟨_,(computed ..).mpr u,?_⟩
    rw [bind_ok]
    subst tail
    exact ⟨_,(BundleWhole.checked ..).mpr t,rfl⟩

-- spec: values.alias values.alias.meaning
def stage := Stage.ofDecision (execute c) (Valid c) (executed c)

-- spec: values.alias values.alias.meaning values.alias.fixed
theorem same_name (h : Valid c i out) :
    out.name = bind c.env c.key c.block c.mode i.arg.actual i.arg.type := by
  obtain ⟨_,_,op,_⟩ := h
  exact op.2.2.2.2.2

-- spec: values.alias values.alias.meaning
theorem boundary (h : Valid c i out) :
    out.exit.plan = (split c.key c.block i.items).plan ∧
    out.tail = (split c.key c.block i.items).tail := by
  have eq := same_name _ h
  obtain ⟨_,cut,_,_,a,_,e,hTail⟩ := h
  rw [eq] at e a
  have fixed : split c.key c.block i.items = cut := (unique ..).mpr a
  rw [fixed]
  have b := e.1
  exact ⟨((BundleExit.planned ..).mpr b).symm.trans ((BundleExit.planned ..).mpr a.1),hTail.symm⟩

-- spec: values.alias values.alias.meaning core.check.hold
theorem initialized (h : Valid c i out) (exits : out.exit.plan.outcome ≠ .pending) :
    ScopeReturn.Whole out.exit.tree := by
  obtain ⟨_,_,_,_,_,_,e,_⟩ := h
  exact BundleWhole.boundary_whole _ _ e exits

end Reference.Validity.AliasExecute
