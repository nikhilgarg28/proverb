import Reference.Validity.LawTarget
import Reference.Validity.Traversal
import Reference.Validity.EvidencePrior

/-! Resolved calls of one logical body. Direct self recursion has its
own syntax here, after the ordinary recursion judgment identifies a
call of the current member with the same Self. Every other member call
uses the chosen witness, even if it returns to the same declaration.
A required body or proof uses the strict edge of EvidenceOrder. -/
namespace Reference.Validity.LawReference
open LawTarget WitnessRoute WitnessBinding
open StrategyCycle (Kind)

-- spec: core.check.generic-logic
inductive Ref where
  | recursive
  | helper (decl : Nat) (actuals : List Route)
  | member (receiver : Route) (method : Nat)
  | earlier (proof : Key)

-- spec: core.check.generic-logic
inductive Use where
  | assumed
  | needs (target : Key) (kind : Kind)

-- spec: core.check.generic-logic
inductive Uses (c : Context) (k : Key) : Ref → Use → Prop where
  | recursive : Uses c k .recursive (.needs k .call)
  | helper {id : Nat} : Instantiates c.table k.inputs rs bs →
      Uses c k (.helper id rs) (.needs ⟨id,bs⟩ .call)
  | given : Resolves c.table k.inputs r b → Selects (c.member b m) none →
      Uses c k (.member r m) .assumed
  | dispatch : Resolves c.table k.inputs r b → Selects (c.member b m) (some target) →
      Uses c k (.member r m) (.needs target .opening)
  | earlier : Uses c k (.earlier t) (.needs t .opening)

-- spec: core.check.generic-logic
def use (c : Context) (k : Key) : Ref → Except Unit Use
  | .recursive => .ok (.needs k .call)
  | .helper id rs =>
    match instantiate c.table k.inputs rs with
    | some bs => .ok (.needs ⟨id,bs⟩ .call)
    | none => .error ()
  | .member r m =>
    match dispatch c k.inputs r m with
    | .ok none => .ok .assumed
    | .ok (some target) => .ok (.needs target .opening)
    | .error _ => .error ()
  | .earlier t => .ok (.needs t .opening)

-- spec: core.check.generic-logic
theorem used (c : Context) (k : Key) (ref : Ref) (u : Use) :
    use c k ref = .ok u ↔ Uses c k ref u := by
  constructor
  · intro h
    cases ref with
    | recursive | earlier => cases Except.ok.inj h; constructor
    | helper id rs =>
      rw [use] at h
      split at h
      · rename_i he
        cases Except.ok.inj h
        exact .helper ((instantiated ..).mp he)
      · contradiction
    | member r m =>
      rw [use] at h
      split at h
      · rename_i he
        cases Except.ok.inj h
        obtain ⟨_,path,body⟩ := (dispatched ..).mp he
        exact .given path body
      · rename_i he
        cases Except.ok.inj h
        obtain ⟨_,path,body⟩ := (dispatched ..).mp he
        exact .dispatch path body
      · contradiction
  · intro h
    cases h with
    | recursive | earlier => rfl
    | helper ok => rw [use,(instantiated ..).mpr ok]
    | given path body | dispatch path body =>
      rw [use,(dispatched ..).mpr ⟨_,path,body⟩]

-- spec: core.check.generic-logic
def stage (c : Context) (k : Key) : Stage Ref Use Unit :=
  Stage.ofDecision (use c k) (Uses c k) (used c k)

-- spec: core.check.generic-logic
theorem via (c : Context) (k : Key) (id : Nat) (rs : List Route) (bs : List Nat)
    (edge : use c k (.helper id rs) = .ok (.needs ⟨id,bs⟩ .call))
    (r : Route) (m : Nat) (direct : Route) (eq : substitute rs r = some direct) :
    use c ⟨id,bs⟩ (.member r m) = use c k (.member direct m) := by
  cases (used ..).mp edge with
  | helper ok =>
    simp only [use,through_helper c k.inputs rs bs ok r m direct eq]

end Reference.Validity.LawReference
