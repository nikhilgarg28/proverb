import Reference.Validity.DropAgreement

/-! A whole value with no drop available. The context supplies an
authorized destination (including pattern access and visibility).
This judgment checks the complete transfer to that destination before
any subsequent decomposition. -/
namespace Reference.Validity.DropTransfer
open LinearHome CoreDrop

-- spec: core.ctx.drop values.drop.param
inductive Linear : Source → Prop where
  | explicit : Linear .declaredLinear
  | instanceAt : Linear .linearInstance
  | inapplicable : Linear (.concrete o none)
  | unbounded : Linear (.marked k none)

-- spec: core.ctx.drop values.drop.param
theorem without (src : Source) :
    Linear src ↔ src ≠ .plain ∧ select src = none := by
  constructor
  · intro h
    cases h with
    | @inapplicable o => cases o <;> exact ⟨(by intro e; cases e),rfl⟩
    | _ => exact ⟨(by intro e; cases e),rfl⟩
  · rintro ⟨ne,h⟩
    cases src with
    | plain => exact False.elim (ne rfl)
    | unmarked => cases h
    | declaredLinear => exact .explicit
    | linearInstance => exact .instanceAt
    | concrete o m => cases m with
      | none => exact .inapplicable
      | some => cases o <;> cases h
    | marked k m => cases m with
      | none => exact .unbounded
      | some => cases h

-- spec: core.ctx.drop
inductive Destination where
  | call (arg : Nat)
  | result
  | pattern (site : Nat)

-- spec: core.ctx.drop
inductive Exit where
  | moveTo (dest : Destination)
  | endLocal | implicitDrop

variable {F : Type}

-- spec: core.ctx.drop
structure Delivery (F : Type) where
  source : Place F
  target : Destination
  payload : Bundle F

-- spec: core.ctx.drop
def deliver (p : Place F) : Exit → Except Unit (Delivery F)
  | .moveTo dest => (move p).map (fun o => ⟨o.1,dest,o.2⟩)
  | .endLocal | .implicitDrop => .error ()

-- spec: core.ctx.drop
theorem delivered (p : Place F) (x : Exit) (o : Delivery F) :
    deliver p x = .ok o ↔ x = .moveTo o.target ∧ p = .whole o.payload ∧ o.source = .moved := by
  rcases o with ⟨s,d,b⟩
  cases x <;> cases p <;> simp [deliver,move,Except.map,eq_comm,and_assoc,and_comm]

-- spec: core.ctx.drop
def stage (p : Place F) : Stage Exit (Delivery F) Unit :=
  Stage.ofDecision (deliver p) (fun x o =>
    x = .moveTo o.target ∧ p = .whole o.payload ∧ o.source = .moved) (delivered p)

-- spec: core.ctx.drop values.drop.discharges
theorem only_move (invoke : Invoke (Bundle F) S) (s : S) (lin : Linear src) (b : Bundle F) :
    execute invoke s src (.whole .linear b) = .error () ∧
    ¬ ScopeEnd.Clean (ScopeEnd.Tree.whole .linear b) ∧
    ∀ x, (∃ o, deliver (.whole b) x = .ok o) ↔ ∃ d, x = .moveTo d := by
  refine ⟨absent _ _ _ _ ((without _).mp lin).2,(by intro h; cases h),?_⟩
  intro x
  simp only [delivered]
  exact ⟨fun ⟨o,h,_,_⟩ => ⟨o.target,h⟩,
    by rintro ⟨d,rfl⟩; exact ⟨⟨.moved,d,b⟩,rfl,rfl,rfl⟩⟩

-- spec: core.ctx.drop values.drop.discharges
theorem all_held {p : Place F} (ok : deliver p x = .ok o) :
    held (.whole o.payload) = held p ∧ held o.source = [] ∧ move o.source = .error () := by
  obtain ⟨_,rfl,h⟩ := (delivered ..).mp ok
  rw [h]
  exact ⟨rfl,rfl,rfl⟩

end Reference.Validity.DropTransfer
