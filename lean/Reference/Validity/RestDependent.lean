import Reference.Validity.RestChecks
import Reference.Validity.FieldCases

/-! Interpret parent requirements with the existing dependent-field judgments. In one cut an index changes while an old proof remains. In another, changing a length invalidates both retained permission types. -/
namespace Reference.Validity.RestDependent
open TupleValues FieldFreeze FieldCases RestFrame RestLaw RestTypes RestChecks

-- spec: fn.accessor.restore values.open.dependent core.check.accessor-def
def cells (ns : Store Cell) := ns.map Prod.snd

-- spec: fn.accessor.restore values.open.dependent core.check.accessor-def
def ringParent : Parent Cell :=
  ⟨0,fun s => ∃ out, (FieldRepack.stage rules world).check
    ((cells s).map (.whole .plain ·)) = .ok out,
    fun _ => True,fun s => FieldClose.Ready rules world (cells s)⟩

-- spec: fn.accessor.restore values.open.dependent core.check.accessor-def
theorem reclose (xs : Store Cell) :
    Restored ringParent xs ↔ FieldClose.Ready rules world (cells xs) := by
  refine ⟨fun h => h.2.2,fun ok => ⟨?_,trivial,ok⟩⟩
  exact ⟨_,(FieldRepack.checked ..).mpr
    ⟨_,(FieldRepack.collected ..).mp (FieldRepack.whole ..),ok,rfl⟩⟩

-- spec: fn.accessor.restore values.open.dependent core.check.accessor-def
def ringParts (n : Nat) : List (Part Cell) :=
  [savedPart (addr 0) ⟨field 1,data 0,⟨.take,.runtime,.rigid 1⟩⟩,
   savedPart (addr 1) ⟨field 2,data 1,⟨.take,.runtime,.rigid 2⟩⟩,
   mutablePart (addr 2) ⟨field 2,data n,⟨.take,.runtime,.rigid 2⟩⟩,
   savedPart (addr 3) ⟨inv,.proof 0,expected world ((ring n).map Prod.snd) inv⟩]

-- spec: fn.accessor.restore values.open.dependent core.check.accessor-def
def after (old now : Nat) :=
  (initial (ringParts old)).set 2 (addr 2,⟨field 2,data now,⟨.take,.runtime,.rigid 2⟩⟩)

-- spec: fn.accessor.restore values.open.dependent core.check.accessor-def
theorem stale (old now : Nat) (ne : old ≠ now) :
    Restored ringParent (initial (ringParts old)) ∧
    Fits (ringParts old) (after old now) ∧ ¬Restored ringParent (after old now) := by
  refine ⟨(reclose _).mpr ((FieldClose.closed ..).mp
    (FieldClose.untouched rules world (ring old))).1,
    .fixed (by intro h; cases h) (.fixed (by intro h; cases h)
      (.write rfl (.fixed (by intro h; cases h) .nil))),?_⟩
  intro ok
  have fits : FieldClose.Ready rules world (changed old now) := (reclose _).mp ok
  have bad := different old now ne
  rw [(FieldClose.ready ..).mpr fits] at bad
  cases bad

-- spec: fn.accessor.restore values.open.dependent core.check.accessor-def
def permissionParent : Parent Cell :=
  ⟨0,fun xs => xs.length = 3,fun xs => FieldClose.Ready rules world (cells xs),fun _ => True⟩

-- spec: fn.accessor.restore values.open.dependent core.check.accessor-def
def bufferParts : List (Part Cell) :=
  [mutablePart (addr 0) ⟨field 2,data 1,⟨.take,.runtime,.rigid 2⟩⟩,
   savedPart (addr 1) ⟨range 6,.permission 1 0,expected world ((buffer 1).map Prod.snd) (range 6)⟩,
   savedPart (addr 2) ⟨range 7,.permission 2 0,expected world ((buffer 1).map Prod.snd) (range 7)⟩]

-- spec: fn.accessor.restore values.open.dependent core.check.accessor-def
def grown := (initial bufferParts).set 0
  (addr 0,⟨field 2,data 2,⟨.take,.runtime,.rigid 2⟩⟩)

-- spec: fn.accessor.restore values.open.dependent core.check.accessor-def
theorem permissions :
    Restored permissionParent (initial bufferParts) ∧ Fits bufferParts grown ∧
    FieldClose.report rules world (cells grown) = [1,2] ∧
    ¬Restored permissionParent grown := by
  refine ⟨⟨rfl,(FieldClose.ready ..).mp rfl,trivial⟩,
    .write rfl (.fixed (by intro h; cases h) (.fixed (by intro h; cases h) .nil)),rfl,?_⟩
  intro h
  have eq : [1,2] = ([] : List Nat) := (FieldClose.ready rules world (cells grown)).mpr h.2.1
  cases eq

-- spec: fn.accessor.restore values.open.dependent core.check.accessor-def
theorem forbid (t : Types Cell)
    (ordinary : t.valid (outputs bufferParts grown) ()) :
    ¬ Safe t ⟨bufferParts,[permissionParent]⟩ :=
  fun ok => permissions.2.2.2 (ok _ ⟨permissions.2.1,ordinary⟩ _ List.mem_cons_self)

end Reference.Validity.RestDependent
