import Reference.Validity.AliasExecute

/-! The corresponding function takes the resolved operand at this point, uses the argument mode on its parameter and keeps the caller's actual place reserved until the end of its body. The relation does not consult the alias name to pick the actual, mode, block, type, observations or exit. -/
namespace Reference.Validity.AliasCall
open AliasBind AliasExecute AliasProgram YieldBase
variable {S V : Type} (c : Context S V) (i : Input S V)

-- spec: values.alias values.alias.meaning
def actual := SepPair.Use.mk i.arg.actual (mode c.mode)

-- spec: values.alias values.alias.meaning
def argument (o : Output S V) :=
  AliasType.Ordinary i.arg.type ∧ Provides i.arg.authority c.mode ∧
  Fresh c.prior c.key i.arg.actual ∧ AliasGuard.Clear c.solver c.prior (actual c i) ∧
  (∃ x, i.arg.current = some x ∧ ScopeReturn.Whole (c.tree x) ∧
    AliasBody.Runs c.solver (actual c i :: c.prior) c.key c.mode c.layout x
      (split c.key c.block i.items).lines o.body) ∧
  BundleWhole.Good c.key c.block (leave c i o.body) o.exit ∧
  o.tail = (split c.key c.block i.items).tail ∧
  o.name = bind c.env c.key c.block c.mode i.arg.actual i.arg.type

-- spec: values.alias values.alias.meaning
theorem equivalent (o : Output S V) : Valid c i o ↔ argument c i o := by
  constructor
  · intro h
    have n := same_name _ h
    have t := (boundary _ h).2
    obtain ⟨x,cut,a,init,p,r,e,_⟩ := h
    rw [n] at p r e
    have d : split c.key c.block i.items = cut := (unique ..).mpr p
    rw [← d] at r
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,⟨x,a.2.2.2.2.1,init,r⟩,e,t,n⟩
  · rintro ⟨a,b,d,f,⟨x,g,init,r⟩,e,t,n⟩
    refine ⟨x,split c.key c.block i.items,⟨a,b,d,f,g,n⟩,init,?_,?_,?_,t.symm⟩
    · rw [n]; exact partitioned ..
    · rw [n]; exact r
    · rw [n]; exact e

-- spec: values.alias values.alias.meaning
theorem success (o : Output S V) :
    (stage c).check i = .ok o ↔ argument c i o := by
  rw [Stage.accepts]; exact equivalent ..

-- spec: values.alias values.alias.meaning
theorem failure : (stage c).check i = .error () ↔ ¬∃ o, argument c i o := by
  rw [Stage.errors]
  change (¬∃ o, Valid c i o) ↔ _
  simp only [equivalent]

-- spec: values.alias values.alias.meaning core.check.hold values.alias.exclusive
theorem unchanged (m : c.mode = .shared) (ok : (stage c).check i = .ok o) :
    i.arg.current = some o.body.state := by
  obtain ⟨_,_,_,_,⟨x,h,_,r⟩,_⟩ := (success ..).mp ok
  unfold actual at r
  rw [m] at r
  rw [AliasBody.same r,h]

-- spec: values.alias core.check.hold values.alias.exclusive
theorem protected_use (k : SepProof.Kernel) (recheck : SepHoles.Rechecks c.solver k)
    (sound : SepProof.Correct k v) (ok : (stage c).check i = .ok o)
    (mem : AliasBody.Line.mk extras (.outside (.current phase x)) ∈
      (split c.key c.block i.items).lines)
    (meet : SepFootprint.Share v x.place i.arg.actual) :
    x.mode = .read ∧ c.mode = .shared := by
  obtain ⟨_,_,_,_,⟨_,_,_,r⟩,_⟩ := (success ..).mp ok
  have h := AliasBody.blocked r k recheck sound mem List.mem_cons_self meet
  have a : mode c.mode = .read := h.2
  refine ⟨h.1,?_⟩
  cases eq : c.mode with
  | shared => rfl
  | exclusive => rw [eq] at a; cases a

-- spec: values.alias values.alias.fixed
theorem bound_once (ok : (stage c).check i = .ok o) (p : SepPath.Path) (q : SepPath.Place)
    (younger : List SepPair.Use) :
    o.name.saved = BundleIndex.freeze c.env i.arg.actual.path ∧
    AliasBody.Line.mk younger (.through p (.redirect q)) ∉ (split c.key c.block i.items).lines := by
  obtain ⟨_,_,_,_,⟨_,_,_,r⟩,_,_,n⟩ := (success ..).mp ok
  rw [n]; exact ⟨rfl,AliasBody.fixed r p q younger⟩

end Reference.Validity.AliasCall
