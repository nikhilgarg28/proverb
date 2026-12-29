import Reference.Validity.EntryClose

/-! Projection to a single hold, starting immediately after acquisition. The full call stages return bindings and operand effects to ordinary checking. Here only the record in G persists across unrelated work. Release additionally needs the separate whole-place and restoration judgments. -/
namespace Reference.Validity.EntryStep
open EntryMethod

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
inductive Phase where
  | fresh | active (pin : Pin) | exited (pin : Pin) | released
  deriving DecidableEq

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
inductive Action where
  | enter (ctx : EntryOpen.Context) (call : EntryOpen.Input)
  | leave (call : EntryClose.Call)
  | release

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
def pins : Phase → List AuxPins.Operand
  | .active p | .exited p => reserved p
  | _ => []

variable (e : Env) (r : Receiver)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
inductive Step : Phase → Action → Phase → Prop where
  | enter : EntryOpen.Valid e r c i o → Step .fresh (.enter c i) (.active o.pin)
  | leave : EntryClose.Valid e p a rem → Step (.active p) (.leave a) (.exited p)
  | bare : Step .fresh .release .released
  | release : Step (.exited p) .release .released

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
def run : Phase → Action → Except Unit Phase
  | .fresh,.enter c i => (fun o => Phase.active o.pin) <$> EntryOpen.check e r c i
  | .active p,.leave a => (fun _ => Phase.exited p) <$> EntryClose.check e p a
  | .fresh,.release | .exited _,.release => .ok .released
  | _,_ => .error ()

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem checked (s : Phase) (a : Action) (t : Phase) :
    run e r s a = .ok t ↔ Step e r s a t := by
  constructor
  · cases s <;> cases a <;> simp only [run,map_ok,EntryOpen.checked,EntryClose.checked]
    all_goals try solve | intro h; cases h
    · rintro ⟨o,h,rfl⟩; exact .enter h
    · intro h; cases h; exact .bare
    · rintro ⟨rem,h,rfl⟩; exact .leave h
    · intro h; cases h; exact .release
  · intro h
    cases h with
    | enter v => exact (map_ok ..).mpr ⟨_,(EntryOpen.checked ..).mpr v,rfl⟩
    | leave v => exact (map_ok ..).mpr ⟨_,(EntryClose.checked ..).mpr v,rfl⟩
    | bare | release => rfl

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
def stage (s : Phase) := Stage.ofDecision (run e r s) (Step e r s) (checked e r s)

variable {e r}

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem unique_entry (h : Step e r s (.enter c i) t) :
    s = .fresh ∧ t = .active i.pin ∧ i.pin.self = r ∧ i.fn = entry i.pin := by
  cases h with
  | enter ok =>
    obtain ⟨a,_,_,_,_,rfl⟩ := ok
    exact ⟨rfl,rfl,a.2.1,a.2.2.2.2.1⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem only_exit (h : Step e r (.active p) cmd t) :
    t = .exited p ∧ pins t = pins (.active p) ∧
    ∃ a rem, cmd = .leave a ∧ EntryClose.Valid e p a rem := by
  cases h with
  | leave ok => exact ⟨rfl,rfl,_,_,rfl,ok⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem release_iff (s t : Phase) :
    Step e r s .release t ↔ (s = .fresh ∨ ∃ p, s = .exited p) ∧ t = .released := by
  constructor
  · intro h; cases h
    · exact ⟨.inl rfl,rfl⟩
    · exact ⟨.inr ⟨_,rfl⟩,rfl⟩
  · rintro ⟨rfl|⟨_,rfl⟩,rfl⟩
    · exact .bare
    · exact .release

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release
theorem ended (h : Step e r s .release t) : pins t = [] ∧ ∀ a u, ¬ Step e r t a u := by
  rw [(release_iff ..).mp h |>.2]
  exact ⟨rfl, fun _ _ h => by cases h⟩

end Reference.Validity.EntryStep
