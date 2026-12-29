import Reference.Validity.SealBoundary

/-! The source uses the owner. Core uses the private fields recorded
in the declaration. Any one private field suffices for reflection,
even at an operation that moves some other field out. -/
namespace Reference.Validity.SealAgreement
open OpeningAccess OpeningAudience SealLayout SealBoundary
variable {s : Schema}

-- spec: perm.struct mod.vis.default
theorem core_iff (ok : Sealed s) (r : Core) (a : Action) :
    Allowed s r a ↔ Permitted s r.site r.op ∧ a = r.op := by
  obtain ⟨f,m,p⟩ := barrier _ ok
  exact ⟨fun h => ⟨fun d => (p _).mp (h.1 f m p d),h.2⟩,
    fun h => ⟨fun _ _ q d => (q _).mpr (h.1 d),h.2⟩⟩

-- spec: perm.struct mod.vis.default
theorem same (ok : Sealed s) (r : Source) :
    (source s).check r = .ok (lower r) ↔ (core s).check (lower r) = .ok r.act := by
  rw [Stage.accepts,Stage.accepts]
  exact ⟨fun h => (core_iff ok _ _).mpr ⟨h.1,rfl⟩,
    fun h => ⟨((core_iff ok _ _).mp h).1,rfl⟩⟩

-- spec: perm.struct
theorem joined (ok : Sealed s) (r : Source) (a : Action) :
    (pipeline s).check r = .ok a ↔ Permitted s r.caller.home r.act ∧ a = r.act := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,h⟩
    exact (core_iff ok _ _).mp h
  · exact fun h => ⟨lower r,⟨h.1,rfl⟩,(core_iff ok _ _).mpr h⟩

-- spec: perm.struct
theorem rejects (ok : Sealed s) (r : Core) (act : Direct r.op)
    (external : ¬ Descendant s.home r.site) :
    (core s).check r = .error () := by
  rw [Stage.errors]
  rintro ⟨a,h⟩
  exact external (((core_iff ok _ a).mp h).1 act)

-- spec: perm.struct
theorem client (ok : Sealed s) (site : SealDefault.Location) (name : Nat) :
    (pipeline s).check ⟨site,.call name⟩ = .ok (.call name) :=
  (joined ok ..).mpr ⟨fun h => False.elim h,rfl⟩

-- spec: perm.struct
theorem owner (ok : Sealed s) (loc : SealDefault.Location)
    (under : Descendant s.home loc.home) (a : Action) :
    (pipeline s).check ⟨loc,a⟩ = .ok a :=
  (joined ok ..).mpr ⟨fun _ => under,rfl⟩

-- spec: perm.struct mod.vis.fields
theorem public_move (ok : Sealed s) (i : Nat) (site : Home)
    (external : ¬ Descendant s.home site) :
    (core s).check ⟨site,.move i⟩ = .error () ∧
      (core s).check ⟨site,.read i⟩ = .ok (.read i) :=
  ⟨rejects ok _ trivial external,(Stage.accepts ..).mpr
    ((core_iff ok _ _).mpr ⟨fun h => False.elim h,rfl⟩)⟩

end Reference.Validity.SealAgreement
