import Reference.Validity.WrittenConversion
import Reference.Validity.NameEffect

/-! RFC 0101 adds named equations to strategies. Only paths written
at the strategy site can contribute grants. A successful step must
justify the original goal. A grant is never itself a U2 marker. -/
namespace Reference.Validity.WrittenStrategy
open OpeningAccess NameGrant NameEffect StrategyOpen StrategyGoal
open NameList (Request Fault)

-- spec: logic.unfold.scope logic.unfold.open logic.strategy.names logic.strategy.steps
def run (c : Caller) (p : Presentation) (env : Environment) (g : Goal)
    (r : Request) : Except Fault Goal :=
  (NameList.select c r).map (fun us => openNames (us.map (step p env)) g)

-- spec: logic.unfold.scope logic.unfold.open logic.strategy.names logic.strategy.steps
def Valid (c : Caller) (p : Presentation) (env : Environment) (g : Goal)
    (r : Request) (out : Goal) :=
  ∃ us, NameList.Valid c r us ∧ Sequence g.proposition (us.map (step p env)) out.proposition ∧
    g.facts = out.facts

-- spec: logic.unfold.scope logic.unfold.open logic.strategy.names logic.strategy.steps
theorem accepted (c : Caller) (p : Presentation) (env : Environment) (g : Goal)
    (r : Request) (out : Goal) : run c p env g r = .ok out ↔ Valid c p env g r out := by
  unfold run Valid
  simp only [← NameList.selected,← StrategyOpen.opened]
  cases NameList.select c r <;> simp [Except.map]

-- spec: logic.unfold.scope logic.unfold.open logic.strategy.names logic.strategy.steps
theorem rejected (c : Caller) (p : Presentation) (env : Environment) (g : Goal)
    (r : Request) (e : Fault) : run c p env g r = .error e ↔ NameList.Rejects c r e := by
  rw [run,← NameList.denied]
  cases NameList.select c r <;> simp [Except.map]

-- spec: logic.unfold.scope logic.unfold.open logic.strategy.names logic.strategy.steps
def stage (c : Caller) (p : Presentation) (env : Environment) (g : Goal) :
    Stage Request Goal Fault :=
  ⟨Valid c p env g,NameList.Rejects c,run c p env g,accepted c p env g,rejected c p env g⟩

-- spec: logic.unfold.scope logic.unfold.open logic.strategy.names logic.strategy.steps
theorem origin (c : Caller) (p : Presentation) (env : Environment)
    (r : Request) (us : List Grant) (chosen : NameList.select c r = .ok us)
    (f : Lookup) (mem : f ∈ us.map (step p env)) (t : StrategyTerm.Source)
    (e : StrategySwap.Equation) (hit : f t = some e) :
    ∃ path ∈ r.paths, ∃ u ∈ us, NameGrant.issue c path = some u ∧
      ∃ i, use env u (p.encode t) = some i ∧ p.encode e.right = i.equation.right ∧ e.left = t := by
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨path,inList,good⟩ := NameList.origin _ _ _ ((NameList.selected ..).mp chosen).2.2 _ h
  obtain ⟨i,yes,r,rhs,rfl⟩ := (NameEffect.offered ..).mp hit
  exact ⟨path,inList,u,h,(issued ..).mpr good,i,yes,rhs,rfl⟩

-- spec: logic.unfold.scope logic.unfold.open logic.strategy.names logic.strategy.steps
theorem original (c : Caller) (p : Presentation) (env : Environment) (g : Goal)
    (r : Request) (out : Goal) (ok : run c p env g r = .ok out)
    (m : StrategySwap.Meaning)
    (laws : ∀ path ∈ r.paths, ∀ u, issue c path = some u → Lawful m (step p env u))
    (found : m.holds out.proposition) : m.holds g.proposition := by
  obtain ⟨us,good,h⟩ := (accepted ..).mp ok
  cases (StrategyOpen.opened ..).mpr h
  apply StrategyOpen.proof m g _ _ found
  intro f mem
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨a,inList,yes⟩ := NameList.origin _ _ _ good.2.2 _ h
  exact laws a inList u ((issued ..).mpr yes)

-- spec: logic.unfold.scope logic.unfold.open logic.strategy.steps
theorem unnamed (c : Caller) (p : Presentation) (env : Environment) (g : Goal) (loc : Nat) :
    run c p env g ⟨loc,.byClosure,[]⟩ = .ok g := rfl

-- spec: logic.unfold.scope logic.unfold.open logic.strategy.names
theorem separate (c : Caller) (p : Presentation) (env : Environment) (g out : Goal)
    (r : Request) (ok : run c p env g r = .ok out)
    (f : SignatureCall.Frame) (a b : EquationPattern.Expr) (mode : WrittenConversion.Mode)
    (h : a ≠ b) :
    g.facts = out.facts ∧ WrittenConversion.elaborate f mode .proof
      ⟨.body (.plain a),.body (.plain b)⟩ = .error .different := by
  obtain ⟨_,_,_,facts⟩ := (accepted ..).mp ok
  refine ⟨facts,?_⟩
  simp [WrittenConversion.elaborate,WrittenCheck.verify,WrittenCheck.read,
    WrittenEquality.term,SignatureTree.check,WrittenEquality.align,WrittenEquality.strip,h,Except.map]

-- A helper called by the strategy may select any forwarded grant.
-- This implication does not assume an order or particular search.
-- spec: logic.unfold.scope logic.unfold.open logic.strategy.names
theorem forwarded (c : Caller) (r : Request) (us : List Grant)
    (selected : NameList.select c r = .ok us) (env : Environment)
    (given : List Grant) (subset : ∀ u ∈ given, u ∈ us)
    (u : Grant) (mem : u ∈ given) (t : EquationPattern.Expr) (i : Instance)
    (hit : use env u t = some i) (id v : Nat) (body : i.body = some (id,v)) :
    ∃ path ∈ r.paths, id = path.key ∧
      ∃ target b, path.subject = .definition target (some b) ∧
        Allowed c target ∧ b.version = v := by
  apply (NameEffect.body_iff _ _ _ ((NameList.selected ..).mp selected).2.2 id v).mp
  have eq := ((used ..).mp hit).2.2
  exact List.mem_filterMap.mpr ⟨u,subset _ mem,eq.symm.trans body⟩

end Reference.Validity.WrittenStrategy
