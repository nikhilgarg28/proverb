import Reference.Validity.EntryPaths

/-! Focused update at the place supplied by Core name resolution. Ordinary names have no hold entry. A record contains the complete group even when only one name is used. The other records are framed through the update. -/
namespace Reference.Validity.EntryRecord
open EntryStep EntryMerge EntryPaths

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release core.ctx.content
def focus (h : Record) (a : Action) := History.mk h.parent h.origin h.components [a]

variable (e : EntryMethod.Env) (name : Nat)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release core.ctx.content
inductive Update : Option Record → Action → Table → Prop where
  | hold : h.parent.name = name → Step e h.parent (phase h) a p →
      Update (some h) a (live (focus h a) p)

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release core.ctx.content
def change : Option Record → Action → Except Unit Table
  | none,_ => .error ()
  | some h,a =>
    if h.parent.name = name then live (focus h a) <$> EntryStep.run e h.parent (phase h) a
    else .error ()

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release core.ctx.content
theorem changed (atName : Option Record) (a : Action) (out : Table) :
    change e name atName a = .ok out ↔ Update e name atName a out := by
  constructor
  · cases atName with
    | none => intro h; cases h
    | some h =>
      rw [change,guard_success,map_ok]
      rintro ⟨n,p,ok,rfl⟩
      exact .hold n ((EntryStep.checked ..).mp ok)
  · intro h; cases h with
    | hold n ok =>
      rw [change,guard_success,map_ok]
      exact ⟨n,_,(EntryStep.checked ..).mpr ok,rfl⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release core.ctx.content
def stage (atName : Option Record) := Stage.ofDecision (change e name atName)
  (Update e name atName) (changed e name atName)

variable {e name}

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release core.ctx.content
theorem must_hold (ok : Update e name slot a out) :
    ∃ h, slot = some h ∧ h.parent.name = name ∧
      ∀ x ∈ out, x.parent = h.parent ∧ x.origin = h.origin ∧ x.components = h.components := by
  cases ok with
  | hold n step =>
    refine ⟨_,rfl,n,fun x m => ?_⟩
    obtain ⟨f,g,d,_⟩ := (faithful ..).2 x m
    exact ⟨f,g,d⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release core.ctx.content
theorem entered (ok : Update e name (some h) (.enter c i) out) :
    h.call = none ∧ out = [{h with call := some (i.pin,false)}] ∧
    i.pin.self = h.parent ∧ i.fn = EntryMethod.entry i.pin := by
  cases ok with
  | hold _ step =>
    obtain ⟨fresh,rfl,r,s⟩ := unique_entry step
    refine ⟨?_,rfl,r,s⟩
    cases h with
    | mk _ _ _ slot =>
      rcases slot with _|⟨p,_|_⟩ <;> first | rfl | cases fresh

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release core.ctx.content
theorem left (ok : Update e name (some h) (.leave a) out) :
    ∃ p rem, h.call = some (p,false) ∧ out = [{h with call := some (p,true)}] ∧
      EntryClose.Valid e p a rem := by
  cases ok with
  | hold _ step =>
    rcases h with ⟨r,o,parts,_|⟨p,_|_⟩⟩ <;> simp only [phase] at step
    all_goals cases step
    exact ⟨_,_,rfl,rfl,by assumption⟩

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release core.ctx.content
theorem release (ok : Update e name (some h) .release out) :
    out = [] ∧ (h.call = none ∨ ∃ p, h.call = some (p,true)) := by
  cases ok with
  | hold _ step =>
    obtain ⟨prev,rfl⟩ := (release_iff ..).mp step
    refine ⟨rfl,?_⟩
    rcases h with ⟨r,o,parts,_|⟨p,_|_⟩⟩ <;> simp_all [phase]

-- spec: core.check.enter core.check.enter.key core.check.enter.pinned core.check.hold.exit core.check.release core.ctx.content
theorem absent (e : EntryMethod.Env) (n : Nat) (a : Action) :
    (stage e n none).check a = .error () := rfl

end Reference.Validity.EntryRecord
