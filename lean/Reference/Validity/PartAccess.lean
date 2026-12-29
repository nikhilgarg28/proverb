import Reference.Validity.ViewOrigin

/-! The element/range restriction is intersected with the ordinary
requirements for Copy, a case on an enum and writable borrows. Hold
conflicts, ownership and availability have already been checked. -/
namespace Reference.Validity.PartAccess
open ViewOrigin (Access)

-- spec: core.check.element values.element.move
inductive Kind where
  | elem (copyable isEnum : Bool)
  | slice

-- spec: core.check.element values.element.move
inductive Use where
  | copy
  | pass (mode : Access)
  | hold (mode : Access)
  | branch (mode : Access)
  | replace
  | move | assign | unpack | take | put

-- spec: core.check.element values.element.move
inductive Allows : Kind → Access → Use → Prop where
  | copy : Allows (.elem true e) a .copy
  | shared : Allows k a (.pass .shared)
  | exclusive : Allows k .exclusive (.pass .exclusive)
  | named : Allows k a (.hold .shared)
  | loan : Allows k .exclusive (.hold .exclusive)
  | inspect : Allows (.elem c true) a (.branch .shared)
  | change : Allows (.elem c true) .exclusive (.branch .exclusive)
  | replace : Allows (.elem c e) .exclusive .replace

-- spec: core.check.element values.element.move
def allowed (k : Kind) (a : Access) : Use → Bool
  | .copy => match k with
    | .elem c _ => c
    | .slice => false
  | .hold m | .pass m => ViewOrigin.borrow a m
  | .branch m => match k with
    | .elem _ e => e && ViewOrigin.borrow a m
    | .slice => false
  | .replace => match k with
    | .elem .. => decide (a = .exclusive)
    | .slice => false
  | .move | .assign | .unpack | .take | .put => false

-- spec: core.check.element values.element.move
theorem permitted (k : Kind) (a : Access) (u : Use) :
    allowed k a u = true ↔ Allows k a u := by
  constructor
  · cases k with
    | elem c e =>
      cases u <;> cases a <;> cases c <;> cases e <;>
        (try rename_i m; cases m) <;> intro h <;> cases h <;> constructor
    | slice =>
      cases u <;> cases a <;> (try rename_i m; cases m) <;>
        intro h <;> cases h <;> constructor
  · intro h; cases h <;> rfl

-- spec: core.check.element values.element.move
def use (k : Kind) (a : Access) (u : Use) : Except Unit Use :=
  if allowed k a u then .ok u else .error ()

-- spec: core.check.element values.element.move
theorem used (k : Kind) (a : Access) (u v : Use) :
    use k a u = .ok v ↔ Allows k a u ∧ u = v := by
  simp only [use,guard_success,permitted,Except.ok.injEq]

-- spec: core.check.element values.element.move
def stage (k : Kind) (a : Access) : Stage Use Use Unit :=
  Stage.ofDecision (use k a) (fun u v => Allows k a u ∧ u = v) (used k a)

-- spec: core.check.element values.element.move
theorem forbidden (k : Kind) (a : Access) :
    use k a .move = .error () ∧ use k a .assign = .error () ∧
    use k a .unpack = .error () ∧ use k a .take = .error () ∧
    use k a .put = .error () := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: core.check.element values.element.move
theorem reads (a : Access) (e : Bool) :
    use (.elem false e) a .copy = .error () ∧
    use (.elem false e) a (.hold .shared) = .ok (.hold .shared) ∧
    use (.elem true e) a .copy = .ok .copy ∧
    use .slice a .copy = .error () ∧ use .slice a (.branch .shared) = .error () :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: core.check.element values.element.move core.check.replace
theorem exchange (c e : Bool) :
    use (.elem c e) .exclusive .replace = .ok .replace ∧
    use (.elem c e) .exclusive (.pass .exclusive) = .ok (.pass .exclusive) ∧
    use .slice .exclusive .replace = .error () ∧
    use .slice .exclusive (.pass .exclusive) = .ok (.pass .exclusive) := ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.PartAccess
