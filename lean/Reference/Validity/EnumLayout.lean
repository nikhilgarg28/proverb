import Reference.Validity.EnumMarker
import Reference.Validity.ElideCode

/-! A declaration that does not request the marker defers to ordinary layout, including any eligible pointer niche. The marker case has no runtime tag, no field bytes and no runtime branch selector. Ghost values still carry a valid variant index. -/
namespace Reference.Validity.EnumLayout
open ElideClass EnumMarker

-- spec: types.class.phantom types.enum erase.phantom mach.value.size
inductive Layout where
  | ordinary (id : Nat)
  | erased (field : RecordLayout.Field) (tagBytes : Nat)

-- spec: types.class.phantom types.enum erase.phantom mach.value.size
def realize : Part → Layout
  | .runtime n => .ordinary n
  | _ => .erased EmptyLayout.empty 0

-- spec: types.class.phantom types.enum erase.phantom mach.value.size
def lower (i : Input) := (EnumMarker.check i).map realize

-- spec: types.class.phantom types.enum erase.phantom mach.value.size
inductive Valid : Input → Layout → Prop where
  | ordinary : Valid ⟨n,false,s⟩ (.ordinary n)
  | phantom : Admissible s → Valid ⟨n,true,s⟩ (.erased EmptyLayout.empty 0)

-- spec: types.class.phantom types.enum erase.phantom mach.value.size
theorem lowered (i : Input) (l : Layout) : lower i = .ok l ↔ Valid i l := by
  constructor
  · cases eq : EnumMarker.check i with
    | error e => rw [lower,eq]; intro h; cases h
    | ok p =>
      rw [lower,eq]
      intro h
      cases h
      cases (EnumMarker.checked ..).mp eq with
      | ordinary => exact .ordinary
      | requested a => exact .phantom a
  · intro h
    cases h with
    | ordinary => rfl
    | phantom a => rw [lower,(EnumMarker.checked ..).mpr (.requested a)]; rfl

-- spec: types.class.phantom types.enum erase.phantom mach.value.size
def stage := Stage.ofDecision lower Valid lowered

-- spec: types.class.phantom types.enum erase.phantom mach.value.size
theorem agrees (i : Input) (o : Layout) : stage.check i = .ok o ↔
    ∃ p, EnumMarker.stage.check i = .ok p ∧ realize p = o := by
  rw [Stage.accepts]
  change Valid i o ↔ _
  rw [← lowered]
  constructor
  · cases h : EnumMarker.check i with
    | error => rw [lower,h]; intro a; cases a
    | ok p =>
      rw [lower,h]
      exact fun eq => ⟨p,(EnumMarker.stage.accepts ..).mpr ((EnumMarker.checked ..).mp h),
        Except.ok.inj eq⟩
  · rintro ⟨p,h,rfl⟩
    rw [lower,(EnumMarker.checked ..).mpr ((EnumMarker.stage.accepts ..).mp h)]
    rfl

-- spec: types.class.phantom types.enum erase.phantom mach.value.size
theorem absent {tag : Nat} (h : stage.check ⟨n,true,s⟩ = .ok (.erased f tag)) :
    f.bytes = 0 ∧ f.align = 1 ∧ tag = 0 ∧
    ∀ ds u i j, ElideCode.emit ds (.data i u ⟨j,.value,.marked n⟩) = none := by
  cases (stage.accepts ..).mp h
  exact ⟨rfl,rfl,rfl,fun ds u i j => ElideCode.payload ds .marked u i j⟩

-- spec: types.class.phantom types.enum erase.phantom mach.value.size
theorem empty_payload (h : stage.check ⟨n,true,s⟩ = .ok o)
    (layout : Part → Option RecordLayout.Field)
    (zero : ∀ p, Phantom p → ∀ f, layout p = some f → f.bytes = 0) :
    EmptyLayout.aggregate ((parts s).map layout) = EmptyLayout.empty := by
  cases (stage.accepts ..).mp h with
  | phantom a =>
    have chk := (EnumMarker.checked ..).mpr (EnumMarker.Valid.requested (n := n) a)
    exact ElideClass.packed ((ElideClass.checked ..).mp chk) layout zero

-- spec: types.class.phantom types.enum erase.phantom
theorem unique (n : Nat) (r : Bool) (arms : List (List Part))
    (ok : stage.check ⟨n,true,.variants r arms⟩ = .ok o)
    (selected : Fin arms.length) : selected.val = 0 := by
  obtain ⟨p,h,_⟩ := (agrees ..).mp ok
  cases (EnumMarker.stage.accepts ..).mp h with
  | requested a =>
    cases a with
    | variants small _ =>
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le selected.isLt small))

-- spec: types.class.phantom types.enum erase.phantom
theorem test (ok : stage.check ⟨n,true,.variants r arms⟩ = .ok o)
    (branch : Nat → A) (selected : Fin arms.length) :
    branch selected.val = branch 0 := by rw [unique n r arms ok selected]

-- spec: types.class.phantom types.enum erase.phantom
theorem void (xs : List (List Part)) (empty : xs = []) : ¬ Nonempty (Fin xs.length) := by
  subst xs
  rintro ⟨i⟩
  exact Nat.not_lt_zero _ i.isLt

end Reference.Validity.EnumLayout
