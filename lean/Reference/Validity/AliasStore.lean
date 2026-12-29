import Reference.Validity.AliasCall

/-! Ordinary return of a path loan. Resolve a single storage projection at the binding, read its input and put the returned contents back at that exact projection. A transferred hold and an unfinished hold have no ordinary return yet. -/
namespace Reference.Validity.AliasStore
open AliasBind AliasFocus AliasExecute AliasProgram AliasCall YieldBase BundleIndex

variable {S T V : Type}

-- spec: values.alias values.alias.fixed values.alias.meaning
structure Site (S T : Type) where
  path : SepPath.Place
  type : AliasType.Ty
  authority : Loan
  resolve : Nat → List Fixed → Lens S (Option T)

-- spec: values.alias values.alias.fixed values.alias.meaning
structure Returned (S T V : Type) where
  store : S
  group : Output T V

variable (c : Context T V) (site : Site S T) (items : List (Item V))

-- spec: values.alias values.alias.fixed values.alias.meaning
def place := site.resolve site.path.root (freeze c.env site.path.path)

-- spec: values.alias values.alias.fixed values.alias.meaning
def input (s : S) : Input T V :=
  ⟨⟨site.path,site.type,site.authority,(place c site).get s⟩,items⟩

-- spec: values.alias values.alias.fixed values.alias.meaning
def ordinary (s : S) : Except Unit (Returned S T V) := do
  let r ← execute c (input c site items s)
  if r.exit.plan.outcome = .release then
    return ⟨(place c site).put s (some r.body.state),r⟩
  else .error ()

-- spec: values.alias values.alias.fixed values.alias.meaning
def Returns (s : S) (out : Returned S T V) :=
  argument c (input c site items s) out.group ∧ out.group.exit.plan.outcome = .release ∧
    out.store = (place c site).put s (some out.group.body.state)

-- spec: values.alias values.alias.fixed values.alias.meaning
theorem returned (s : S) (out : Returned S T V) :
    ordinary c site items s = .ok out ↔ Returns c site items s out := by
  rw [ordinary,bind_ok]
  constructor
  · rintro ⟨r,h,q⟩
    split at q
    · cases q; exact ⟨(equivalent ..).mp ((executed ..).mp h),by assumption,rfl⟩
    · cases q
  · cases out
    rintro ⟨a,h,b⟩
    refine ⟨_,(executed ..).mpr ((equivalent ..).mpr a),?_⟩
    dsimp only at b
    rw [ite_eq_left h,b]; rfl

-- spec: values.alias values.alias.fixed values.alias.meaning
def stage := Stage.ofDecision (ordinary c site items) (Returns c site items) (returned c site items)

-- spec: values.alias values.alias.fixed values.alias.meaning core.check.hold
theorem original (h : Returns c site items s out) :
    let loc := site.resolve out.group.name.actual.root out.group.name.saved
    loc.get out.store = some out.group.body.state ∧
    out.store = loc.put s (some out.group.body.state) := by
  have n := same_name _ ((equivalent ..).mpr h.1)
  dsimp only; rw [n,h.2.2]
  exact ⟨Lens.written (place c site) ..,rfl⟩

-- spec: values.alias values.alias.fixed values.alias.meaning core.check.hold
theorem restored (h : Returns c site items s out) :
    (place c site).get out.store = some out.group.body.state ∧ ScopeReturn.Whole out.group.exit.tree := by
  refine ⟨by rw [h.2.2,Lens.written],initialized _ ((equivalent ..).mpr h.1) ?_⟩
  rw [h.2.1]; decide

-- spec: values.alias values.alias.fixed values.alias.meaning core.check.hold values.alias.exclusive
theorem shared (m : c.mode = .shared) (h : Returns c site items s out) : out.store = s := by
  have q : (place c site).get s = some out.group.body.state :=
    unchanged c _ m ((success ..).mpr h.1)
  rw [h.2.2,← q,Lens.same]

-- spec: values.alias values.alias.fixed values.alias.meaning core.check.hold
theorem other (f : Lens S W) (apart : Independent (place c site) f)
    (h : Returns c site items s out) : f.get out.store = f.get s := by
  rw [h.2.2]; exact apart _ _

end Reference.Validity.AliasStore
