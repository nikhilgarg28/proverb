import Reference.Validity.MergedKind

/-! Check a permission type at a use site. Inputs exclude storage of
non-permissions, which has no Fungible premise. The ordinary type
argument restriction applies to inferred arguments too. -/
namespace Reference.Validity.MergedUse
open PermissionType MergedKind
open UnitOperand (Borrow)

-- spec: perm.merged fn.contract.sugar
inductive Channel where
  | parameter | entry

-- spec: perm.merged
inductive Storage where
  | field | local | result | value (c : Channel) | move | construct

-- spec: perm.merged types.param.type types.static
inductive Source where
  | written | inferred

-- spec: perm.merged types.param.type gen.trait.perm.modes
inductive Site where
  | borrow (channel : Channel) (mode : Borrow)
  | tuplePart
  | mergedArgument
  | storage (form : Storage)
  | generic (origin : Source)

-- spec: perm.merged types.param.type gen.trait.perm.modes
inductive OpenSite : Site → Prop where
  | borrow : OpenSite (.borrow c k)
  | tuplePart : OpenSite .tuplePart
  | mergedArgument : OpenSite .mergedArgument

-- spec: perm.merged types.static
def needsSize : Site → Bool
  | .generic _ | .storage _ => true
  | _ => false

-- spec: perm.merged types.static
theorem restriction (s : Site) : needsSize s = false ↔ OpenSite s := by
  cases s <;> constructor <;> intro h <;> cases h <;> constructor

-- spec: perm.merged gen.trait.perm.modes
inductive Error where
  | notFungible | unsized

-- spec: perm.merged types.param.type gen.trait.perm.modes
def Valid (f : Facts) (s : Site) (t u : Ty) :=
  t = u ∧ Permitted f t ∧ (OpenSite s ∨ Sized f t)

-- spec: perm.merged
def Rejected (f : Facts) (s : Site) (t : Ty) : Error → Prop
  | .notFungible => ¬ Permitted f t
  | .unsized => Permitted f t ∧ ¬ OpenSite s ∧ ¬ Sized f t

-- spec: perm.merged types.static types.param.type gen.trait.perm.modes
def check (f : Facts) (s : Site) (t : Ty) : Except Error Ty :=
  if eligible f t then
    if needsSize s && !sized f t then .error .unsized else .ok t
  else .error .notFungible

-- spec: perm.merged types.static types.param.type gen.trait.perm.modes
theorem valid (f : Facts) (s : Site) (t u : Ty) :
    check f s t = .ok u ↔ Valid f s t u := by
  simp only [check,Valid,← eligible_iff,← sized_iff,← restriction]
  cases eligible f t <;> cases needsSize s <;> cases sized f t <;> simp

-- spec: perm.merged types.static gen.trait.perm.modes
theorem errors (f : Facts) (s : Site) (t : Ty) (e : Error) :
    check f s t = .error e ↔ Rejected f s t e := by
  cases e <;> simp only [check,Rejected,← eligible_iff,← sized_iff,← restriction] <;>
    cases eligible f t <;> cases needsSize s <;> cases sized f t <;> simp

-- spec: perm.merged
def stage (f : Facts) (s : Site) : Stage Ty Ty Error :=
  ⟨Valid f s,Rejected f s,check f s,valid f s,errors f s⟩

-- spec: perm.merged perm.lookup.normalize
def pipeline (d : Definitions) (f : Facts) (s : Site) := lookup d (stage f s)

-- spec: perm.merged perm.lookup.normalize gen.trait.perm.modes
theorem specialized (d : Definitions) (f : Facts) (s : Site) (q : Request) (t : Ty) :
    (pipeline d f s).check q = .ok t ↔
      Resolves d q t ∧ Permitted f t ∧ (OpenSite s ∨ Sized f t) := by
  rw [pipeline,searched]
  change (∃ u, Resolves d q u ∧ Valid f s u t) ↔ _
  constructor
  · rintro ⟨_,ok,rfl,h⟩; exact ⟨ok,h⟩
  · rintro ⟨ok,h⟩; exact ⟨_,ok,rfl,h⟩

-- spec: perm.merged types.param.type types.static
theorem only_borrowed (f : Facts) (s : Site) (a b : Ty) :
    check f s (.merged a b) = .ok (.merged a b) ↔
      Permitted f a ∧ Permitted f b ∧ OpenSite s := by
  rw [valid]
  constructor
  · rintro ⟨_,h,p⟩
    cases h with
    | merged l r => exact ⟨l,r,p.resolve_right (by intro bad; cases bad)⟩
  · exact fun h => ⟨rfl,.merged h.1 h.2.1,.inl h.2.2⟩

-- spec: perm.merged fn.contract.sugar
theorem channels (f : Facts) (t : Ty) (k : Borrow) :
    check f (.borrow .entry k) t = check f (.borrow .parameter k) t := rfl

-- spec: perm.merged types.static types.param.type gen.trait.perm.modes
theorem p0263 (ok : Permitted f t) (no : ¬ Sized f t) (o : Source) :
    check f (.generic o) t = .error .unsized :=
  (errors ..).mpr ⟨ok,(by intro h; cases h),no⟩

-- spec: perm.merged gen.trait.perm.modes
theorem no_value (ok : Permitted f t) (no : ¬ Sized f t) (v : Storage) :
    check f (.storage v) t = .error .unsized :=
  (errors ..).mpr ⟨ok,(by intro h; cases h),no⟩

-- spec: perm.merged gen.trait.perm.modes
theorem unknown_need (yes : f.fungible x = true) (unknown : f.sized x = false) (s : Site) :
    check f s (.atom x) = .ok (.atom x) ↔ OpenSite s := by
  rw [valid]
  have no : ¬ Sized f (.atom x) := by rw [← sized_iff,sized,unknown]; decide
  exact ⟨fun h => h.2.2.resolve_right no,fun h => ⟨rfl,.leaf yes,.inl h⟩⟩

end Reference.Validity.MergedUse
