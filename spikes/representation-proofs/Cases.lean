import Recovery
namespace Repr.Cases
open Proverb.Machine
variable {R : Type}

abbrev padded (R : Type) := (Code.byte (R := R)).pair ((Code.pad 3).pair (Code.byte.array 4))
abbrev wide (R : Type) := (Code.byte (R := R)).pair
  (Code.byte.pair ((Code.pad 2).pair (Code.byte.array 4)))

theorem noWiden (x : (padded R).X) (y : (wide R).X) :
    ¬ Maps (padded R) (wide R) x y := by
  intro h
  have impossible := (h.reads _ (realized _)).2.1
  simp at impossible

theorem narrow (x y : UInt8) (n : (Code.byte.array (R := R) 4).X) :
    Maps (wide R) (padded R) (x,y,(),n) (x,(),n) := by
  constructor
  · intro m h
    cases m with
    | nil => cases h
    | cons a m =>
      cases m with
      | nil => cases h.2
      | cons b m => exact ⟨h.1,.inl rfl,h.2.2⟩
  · rfl

theorem paddedNoBytes (x : (padded R).X) (v : Bytes (padded R).n) :
    ¬ Encodes (padded R) x v := by
  intro h
  have eq := congrArg (fun m : Mask => m[1]?) h.1
  have e : (1 : Nat) < v.val.length := by rw [v.property];exact (by decide : 1 < 8)
  change some (none : Option AByte) = ((v.val.map AByte.data).map some)[1]? at eq
  simp [e] at eq

abbrev word (R : Type) : Code R := Code.scalar UInt32 4 GhostCast.pack
  (fun _ => rfl) (fun x y h =>
    Option.some.inj ((GhostCast.unpack_pack x).symm.trans
      ((congrArg GhostCast.unpack h).trans (GhostCast.unpack_pack y))))

theorem allBits (x : UInt32) :
    Maps (word R) (octets 4) x (⟨[x.toUInt8,(x >>> 8).toUInt8,(x >>> 16).toUInt8,
      (x >>> 24).toUInt8],rfl⟩ : Bytes 4) := ⟨fun _ h => h,rfl⟩

/-- Read a bounded, potentially unaligned span by value. Never form a
    misaligned reference. The caller still owes read access to the span. -/
theorem load {V : Values} {m : Mem V} {b : Block V} {i off : Nat}
    (live : m.live i = some b) (a : Code R) (x : a.X)
    (bound : off+a.n ≤ b.size) (data : Bytes a.n)
    (slice : b.read off a.n = asData data) (checked : Reads a data x) :
    Raw.Step m.raw (.read ⟨i,off⟩ a.n 1) (.bytes (asData data)) m.raw ∧
    Maps (octets a.n) a data x := by
  refine ⟨?_,parse checked⟩
  rw [← slice]
  exact .read _ _ _ _ _ (Mem.raw_live live) ⟨bound,Nat.mod_one _,Nat.one_dvd _⟩

/-- A byte range constrained by a user predicate. -/
abbrev percent (R : Type) := (Code.byte (R := R)).refine (fun x : UInt8 => x ≤ 100)
theorem percentValid (x : UInt8) (ok : x ≤ 100) :
    Maps Code.byte (percent R) x (⟨x,ok⟩ : {a : UInt8 // a ≤ 100}) :=
  restoreProof Code.byte (fun x : UInt8 => x ≤ 100) x ok

theorem percentInvalid (x : UInt8) (bad : 100 < x) :
    ¬ ∃ y, Maps Code.byte (percent R) x y := by
  rintro ⟨⟨y,hy⟩,h⟩
  have eq : (some (.data y) : Option AByte) = some (.data x) :=
    (h.reads _ (realized _)).1.resolve_left (by simp)
  have e : (y : UInt8) = x := AByte.data.inj (Option.some.inj eq)
  have l : x ≤ 100 := e ▸ hy
  exact (show ¬ x ≤ 100 by simpa using bad) l

/-- Unsoundness of the tempting mutable bound "any source can be read
    now". A write of 101 would break the refinement. -/
theorem noPercentLens : ¬ Nonempty (Lens (percent R) Code.byte) := by
  rintro ⟨v⟩
  have x : (percent R).X := (⟨0,by decide⟩ : {a : UInt8 // a ≤ 100})
  exact percentInvalid (R := R) 101 (by decide) ⟨_,v.backward x (101 : UInt8)⟩

/-- Changing the active logical alternative is allowed when the bytes and
    resources agree. A physical discriminant cannot change. -/
theorem unionRead (a : Code R) (x : a.X) :
    Maps (a.choice a rfl) a (Sum.inl x : Sum a.X a.X) x :=
  ⟨fun _ h => h,rfl⟩
theorem tagMismatch (p q : Mask) (x y : UInt8) (ne : x ≠ y) :
    ¬ Covers (some (.data x) :: p) (some (.data y) :: q) := by
  intro h
  have bad := (h _ (realized _)).1
  simp [Ne.symm ne] at bad
end Repr.Cases
