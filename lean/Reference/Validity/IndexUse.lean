import Reference.Validity.IndexProof
import Reference.Validity.WitnessRoute

/-! Selection takes only the ordinary head. Its result includes all
required evidence and the offered indices after substitution. A failed
equation cannot send the comparison back to selection. The witness
retains its original substitution even if two terms are proved equal. -/
namespace Reference.Validity.IndexUse
open IndexProof

variable {H W I V D E : Type}

-- spec: gen.trait.logical gen.impl.coherence
structure Supply (W I : Type) where
  witness : W
  offered : List I

-- spec: gen.trait.logical gen.impl.coherence
structure Use (W I : Type) where
  source : Supply W I
  requested : List I

variable (select : Stage H (Supply W I) D) (prove : Stage (I × I) Unit E)

-- spec: gen.trait.logical gen.impl.coherence
def compare (target : List I) (s : Supply W I) :=
  Use.mk s <$> check prove s.offered target

-- spec: gen.trait.logical gen.impl.coherence
theorem compared (target : List I) (s : Supply W I) (out : Use W I) :
    compare prove target s = .ok out ↔ Matches prove s.offered target ∧ out = ⟨s,target⟩ := by
  simp only [compare,map_ok,checked]
  constructor
  · rintro ⟨_,⟨m,rfl⟩,rfl⟩; exact ⟨m,rfl⟩
  · rintro ⟨m,rfl⟩; exact ⟨_,⟨m,rfl⟩,rfl⟩

-- spec: gen.trait.logical gen.impl.coherence
def obligation (target : List I) : Stage (Supply W I) (Use W I) Unit :=
  Stage.ofDecision (compare prove target)
    (fun s out => Matches prove s.offered target ∧ out = ⟨s,target⟩) (compared prove target)

-- spec: gen.trait.logical gen.impl.coherence
def stage (target : List I) : Stage H (Use W I) (Sum D Unit) :=
  select.thenDo (obligation prove target)

-- spec: gen.trait.logical gen.impl.coherence
theorem accepted (target : List I) (h : H) (u : Use W I) :
    (stage select prove target).check h = .ok u ↔
      select.valid h u.source ∧ Matches prove u.source.offered target ∧ u.requested = target := by
  rw [Stage.accepts]
  change (∃ s, select.valid h s ∧ Matches prove s.offered target ∧ u = ⟨s,target⟩) ↔ _
  cases u with
  | mk s r =>
    constructor
    · rintro ⟨_,a,b,same⟩; cases same; exact ⟨a,b,rfl⟩
    · rintro ⟨a,b,eq⟩; exact ⟨s,a,b,congrArg (Use.mk s) eq⟩

-- spec: gen.trait.logical gen.impl.coherence
theorem missing (target : List I) (h : H) (d : D) :
    (stage select prove target).check h = .error (.inl d) ↔ select.rejects h d :=
  (stage select prove target).errors ..

-- spec: gen.trait.logical gen.impl.coherence
theorem mismatch (target : List I) (h : H) :
    (stage select prove target).check h = .error (.inr ()) ↔
      ∃ s, select.valid h s ∧ ¬ Matches prove s.offered target := by
  rw [Stage.errors]
  change (∃ s, select.valid h s ∧ ¬ ∃ u : Use W I, Matches prove s.offered target ∧
      u = ⟨s,target⟩) ↔ _
  simp

-- spec: gen.trait.logical gen.impl.coherence
theorem stable {F : Type} (other : Stage (I × I) Unit F)
    (x y : List I) (h : H) (a b : Use W I)
    (ok : (stage select prove x).check h = .ok a)
    (ok' : (stage select other y).check h = .ok b) : a.source = b.source :=
  select.unique ((accepted ..).mp ok).1 ((accepted ..).mp ok').1

-- spec: gen.trait.logical
theorem identity (val : I → V) (sound : ∀ x y, prove.valid (x,y) () → val x = val y)
    (target : List I) (h : H) (u : Use W I)
    (ok : (stage select prove target).check h = .ok u) :
    u.requested = target ∧ u.source.offered.map val = target.map val :=
  ⟨((accepted ..).mp ok).2.2,meaning prove val sound _ _ ((accepted ..).mp ok).2.1⟩

-- spec: gen.trait.logical gen.impl.coherence
theorem impossible (val : I → V) (sound : ∀ x y, prove.valid (x,y) () → val x = val y)
    (target : List I) (h : H) (s : Supply W I)
    (chosen : select.valid h s) (different : s.offered.map val ≠ target.map val) :
    (stage select prove target).check h = .error (.inr ()) :=
  (mismatch ..).mpr ⟨s,chosen,fun ok => different (meaning prove val sound _ _ ok)⟩

end Reference.Validity.IndexUse
