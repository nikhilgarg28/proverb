import Reference.Validity.KeptDeedBind

/-! Local term identities for a single assignment. Populate the
table from the source and the target, preserving exact captured versions.
Distinct syntax never shares an identity even if a proof can subsequently
relate the terms. -/
namespace Reference.Validity.KeptDeedTerms
open VersionRead VersionPath JoinFactFresh KeptDeedBind KeptDeedIndex FieldIndices

-- spec: logic.kept.deed perm.index-eq
abbrev Book := List Statement

-- spec: logic.kept.deed perm.index-eq
def number (b : Book) (p : Statement) := b.idxOf p

-- spec: logic.kept.deed perm.index-eq
theorem recover (b : Book) (mem : p ∈ b) :
    b[number b p]? = some p := by
  rw [number,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem),List.getElem_idxOf]

-- spec: logic.kept.deed perm.index-eq
theorem faithful (b : Book) (hp : p ∈ b) (hq : q ∈ b) :
    number b p = number b q ↔ p = q := by
  constructor
  · intro h
    have r := recover b hp
    rw [h,recover b hq] at r
    exact (Option.some.inj r).symm
  · rintro rfl; rfl

-- spec: logic.kept.deed perm.index-eq logic.version
theorem different_version (b : Book) (old now : Versions) (p : Fact)
    (x : read old p ∈ b) (y : read now p ∈ b) :
    number b (read old p) = number b (read now p) ↔ ∀ a ∈ refs p, old a = now a := by
  rw [faithful b x y,current]

-- spec: logic.kept.deed perm.index-eq
structure Value where
  id : Nat
  head : Nat
  indices : List Statement

variable (t : Template) (now : Versions) (a : Value)

-- spec: logic.kept.deed perm.index-eq
def book := a.indices ++ t.indices.map (read now)

-- spec: logic.kept.deed perm.index-eq
def site (eqs : Solver) : Site := ⟨now,number (book t now a),eqs⟩

-- spec: logic.kept.deed perm.index-eq
def owned : Owned := ⟨a.id,a.head,a.indices.map (number (book t now a))⟩

-- spec: logic.kept.deed perm.index-eq
theorem at_position (eqs : Solver) (n : Nat)
    (x : a.indices[n]? = some term) (y : t.indices[n]? = some p) :
    (owned t now a).shape.indices[n]? = (expected (site t now a eqs) t).indices[n]? ↔
      term = read now p := by
  have left : term ∈ book t now a := List.mem_append_left _ (List.mem_of_getElem? x)
  have right : read now p ∈ book t now a :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? y))
  simp only [owned,List.getElem?_map,x,Option.map_some,observed _ _ _ y,site,
    Option.some.injEq,faithful _ left right]

-- spec: logic.kept.deed perm.index-eq logic.kept logic.version
theorem necessary (eqs : Solver) (n : Nat)
    (x : a.indices[n]? = some term) (y : t.indices[n]? = some p)
    (different : term ≠ read now p)
    (h : assign (site t now a eqs) t (.explicit (some (owned t now a))) = .ok out) :
    eqs.valid (number (book t now a) term,number (book t now a) (read now p)) () := by
  have src : (owned t now a).shape.indices[n]? = some (number (book t now a) term) := by
    simp [owned,x]
  have dst := observed (site t now a eqs) t n y
  apply (indices _ _ _ h).2.2.2
  · exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨src,dst⟩)
  · intro eq
    apply different
    apply (at_position t now a eqs n x y).mp
    rw [src,dst,eq]
    rfl

end Reference.Validity.KeptDeedTerms
