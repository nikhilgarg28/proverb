import Reference.Validity.RestRelease

/-! Apply the restoration proof at a typed yield site. The public types, address resolution, frame and parents are supplied by the typing context. A resolved proof obligation is evidence for the law or its negation. No decision procedure for arbitrary propositions is assumed. -/
namespace Reference.Validity.RestDefinition
open RestFrame RestLaw RestRelease YieldColumns

variable {V : Type}

-- spec: fn.accessor.restore core.check.accessor-def
structure Site (V : Type) where
  ctx : YieldReturn.Scope
  layout : Layout
  address : SepPath.Place → Address
  types : Types V
  cut : Cut V

-- spec: fn.accessor.restore core.check.accessor-def
def exposed (p : Part V) := p.role.map (fun m => (m,p.atHome))

-- spec: fn.accessor.restore core.check.accessor-def
def Matches (s : Site V) (v : View) :=
  s.cut.parts.filterMap exposed = v.places.map (fun p => (p.1,s.address p.2))

-- spec: fn.accessor.restore core.check.accessor-def
def Lawful (s : Site V) (v : View) :=
  Matches s v ∧ s.types.valid (outputs s.cut.parts (initial s.cut.parts)) () ∧ Safe s.types s.cut

variable (s : Site V) (evidence : Decidable (Safe s.types s.cut))

-- spec: fn.accessor.restore core.check.accessor-def
def approve (v : View) : Except Unit View :=
  if s.cut.parts.filterMap exposed = v.places.map (fun p => (p.1,s.address p.2)) then
    if @decide (Safe s.types s.cut) evidence then
      (s.types.check (outputs s.cut.parts (initial s.cut.parts))).map (fun _ => v)
    else .error ()
  else .error ()

-- spec: fn.accessor.restore core.check.accessor-def
theorem approved (v w : View) :
    approve s evidence v = .ok w ↔ Lawful s v ∧ v = w := by
  letI := evidence
  unfold approve
  simp only [guard_success,decide_eq_true_eq,Lawful,Matches,← Stage.accepts]
  cases s.types.check (outputs s.cut.parts (initial s.cut.parts)) <;>
    simp [Except.map,and_assoc,and_comm]

-- spec: fn.accessor.restore core.check.accessor-def
def obligations := Stage.ofDecision (approve s evidence)
  (fun v w => Lawful s v ∧ v = w) (approved s evidence)

-- spec: fn.accessor.restore core.check.accessor-def
def stage := (YieldReturn.stage s.ctx s.layout).thenDo (obligations s evidence)

-- spec: fn.accessor.restore core.check.accessor-def
theorem accepted (ps : List Piece) (v : View) :
    (stage s evidence).check ps = .ok v ↔
      YieldReturn.Valid s.ctx s.layout ps v ∧ Lawful s v := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨_,h,k,rfl⟩
    exact ⟨(YieldReturn.accepted ..).mp ((Stage.accepts ..).mpr h),k⟩
  · rintro ⟨h,k⟩
    exact ⟨_,(Stage.accepts ..).mp ((YieldReturn.accepted ..).mpr h),k,rfl⟩

-- spec: fn.accessor.restore core.check.accessor-def
theorem invalid (h : YieldReturn.Valid s.ctx s.layout ps v)
    (bad : ¬Safe s.types s.cut) :
    (stage s evidence).check ps = .error (.inr ()) := by
  rw [Stage.errors]
  refine ⟨v,(Stage.accepts ..).mp ((YieldReturn.accepted ..).mpr h),?_⟩
  rintro ⟨_,k,_⟩
  exact bad k.2.2

-- spec: fn.accessor.restore core.check.accessor-def core.check.release
theorem through_release (ok : (stage s evidence).check ps = .ok v)
    (write : Allowed s.types s.cut xs) :
    (RestRelease.stage s.types s.cut).check ⟨.parent,[],receipts s.cut.parts xs⟩ = .ok xs ∧
    ∀ p ∈ s.cut.parents, Restored p xs :=
  ⟨arbitrary_write _ _ write,((accepted ..).mp ok).2.2.2 _ write⟩

-- spec: core.check.accessor-def
inductive Definition where
  | declaration
  | body (trusted : Bool) (pieces : List Piece)

-- spec: core.check.accessor-def
def Checks : Definition → Option View → Prop
  | .declaration,out => out = none
  | .body _ ps,out => ∃ v, out = some v ∧ YieldReturn.Valid s.ctx s.layout ps v ∧ Lawful s v

-- spec: core.check.accessor-def
def inspect : Definition → Except Unit (Option View)
  | .declaration => .ok none
  | .body _ ps => ((stage s evidence).check ps).mapError (fun _ => ()) |>.map some

-- spec: core.check.accessor-def
theorem inspected (d : Definition) (out : Option View) :
    inspect s evidence d = .ok out ↔ Checks s d out := by
  cases d with
  | declaration => simp [inspect,Checks,eq_comm]
  | body _ ps =>
    simp only [inspect,Checks,← accepted s evidence]
    cases (stage s evidence).check ps <;> simp [Except.mapError,Except.map,eq_comm]

-- spec: core.check.accessor-def
def definition := Stage.ofDecision (inspect s evidence) (Checks s) (inspected s evidence)

-- spec: core.check.accessor-def
theorem trusted (ps : List Piece) :
    (definition s evidence).check (.declaration) = .ok none ∧
    (definition s evidence).check (.body true ps) =
    (definition s evidence).check (.body false ps) := ⟨rfl,rfl⟩

end Reference.Validity.RestDefinition
