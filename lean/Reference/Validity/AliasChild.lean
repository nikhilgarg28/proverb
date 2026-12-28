import Reference.Validity.AliasReach

/-! A reborrow uses a projection of its parent's fresh name. During the child, the parent's reservation remains active. Once the child returns, its effect on that projection is a call through the parent, leaving the rest of the parent in place. -/
namespace Reference.Validity.AliasChild
open AliasBind AliasFocus AliasExecute AliasStore AliasStep AliasCell YieldBase
variable {S T V : Type} (parent : Start S) (prior : List SepPair.Use)
  (c : Context T V) (site : Site S T) (layout : Layout S T)

-- spec: values.alias values.alias.meaning core.check.hold values.alias.exclusive
def Derived :=
  c.prior = active parent.name prior ∧ site.path.root = parent.name.key ∧
  site.authority = parent.name.mode ∧ layout site.path.path = place c site

-- spec: values.alias values.alias.meaning core.check.hold values.alias.exclusive
def asCall (mode : Loan) (t : T) : Act T :=
  match mode with
  | .shared => .look .argument
  | .exclusive => .mutate .argument (fun _ => t)

variable {parent prior c site layout}

-- spec: values.alias values.alias.meaning core.check.hold values.alias.exclusive
theorem authority (a : Derived parent prior c site layout)
    (r : Returns c site lines parent.initial out) : Provides parent.name.mode c.mode := by
  rw [← a.2.2.1]
  exact r.1.2.1

-- spec: values.alias values.alias.meaning core.check.hold values.alias.exclusive
theorem retains (a : Derived parent prior c site layout) (old : p ∈ active parent.name prior)
    (r : Returns c site lines parent.initial out) :
    p ∈ active out.group.name c.prior ∧
    reservation out.group.name = ⟨⟨parent.name.key,site.path.path⟩,mode c.mode⟩ := by
  have eq := same_name _ ((AliasCall.equivalent ..).mpr r.1)
  refine ⟨List.mem_cons_of_mem _ (a.1.symm ▸ old),?_⟩
  rw [eq]
  change SepPair.Use.mk site.path _ = _
  rw [← a.2.1]; rfl

-- spec: values.alias values.alias.meaning core.check.hold values.alias.exclusive
theorem call (a : Derived parent prior c site layout)
    (r : Returns c site lines parent.initial out) :
    ∃ observed, UseAt c.solver (active parent.name prior) parent.name.key parent.name.mode
      layout parent.initial (.through site.path.path (asCall c.mode out.group.body.state))
      ⟨out.store,observed⟩ := by
  have ok := authority a r
  obtain ⟨x,read,_⟩ := r.1.2.2.2.2.1
  change (place c site).get parent.initial = some x at read
  have clear : AliasGuard.Clear c.solver (active parent.name prior)
      ⟨⟨parent.name.key,site.path.path⟩,mode c.mode⟩ := by
    rw [← a.1,← a.2.1]
    exact r.1.2.2.2.1
  have h : (layout site.path.path).get parent.initial = some x := by
    rw [a.2.2.2,read]
  refine ⟨some x,?_⟩
  cases m : c.mode with
  | shared =>
    rw [AliasStore.shared _ _ _ m r,asCall]
    have e : Effect parent.name.mode ((layout site.path.path).get parent.initial)
        (.look .argument) ⟨some x,some x⟩ := by rw [h]; exact .read
    rw [m] at clear
    have b := UseAt.through (layout := layout) (s := parent.initial) (key := parent.name.key)
      (p := site.path.path) (a := .look .argument) clear e
    simpa only [record,← h,Lens.same] using b
  | exclusive =>
    have me : parent.name.mode = .exclusive := by
      rcases ok with g | g
      · cases g.symm.trans m
      · exact g
    rw [asCall,me,r.2.2,← a.2.2.2]
    rw [m] at clear
    exact UseAt.through (o := ⟨some x,some out.group.body.state⟩) clear (by rw [h]; exact .update)

end Reference.Validity.AliasChild
