import Proverb.CoreSpec.Consuming

/-! A single visible field of an ordinary transparent wrapper. The
wrapper's invariant may depend on the owner's pure history. Keep that
history fixed while considering every replacement of the field. -/
namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter

variable {K : Coerce.Basis} {A : Coerce.Shape K} {P : A.Val → Prop}

/-- A restoration proof for all replacements is sufficient even
when only some lengths are reachable from this particular place. -/
theorem structural_returns {B : Coerce.Shape K}
    (restore : ∀ y, Coerce.Takes B A y) : Coerce.Returns A B := by
  intro y
  obtain ⟨x,same⟩ := restore y
  exact ⟨x,Coerce.parts_back same⟩

/-- This is the exact guard for returning an unrestricted mutable field.
An entry proof alone cannot establish it. -/
theorem restores_iff :
    (∀ y, Coerce.Takes A (Coerce.wrap A P) y) ↔ ∀ y, P y := by
  constructor
  · intro restore y
    obtain ⟨z,h⟩ := restore y
    exact (A.inj y z.1 h).symm ▸ z.2
  · intro ok y
    exact ⟨⟨y,ok y⟩,rfl⟩

/-- A dependent field has to be proved again at the replacement, even
if no bytes are stored for it. -/
def fieldPut (restore : ∀ y, Coerce.Takes A (Coerce.wrap A P) y)
    (_x : (Coerce.wrap A P).Val) (y : A.Val) : (Coerce.wrap A P).Val :=
  ⟨y, restores_iff.mp restore y⟩

theorem field_laws (restore : ∀ y, Coerce.Takes A (Coerce.wrap A P) y)
    (x : (Coerce.wrap A P).Val) (y z : A.Val) :
    fieldPut restore x x.1 = x ∧ (fieldPut restore x y).1 = y ∧
    fieldPut restore (fieldPut restore x y) z = fieldPut restore x z ∧
    Coerce.Same (Coerce.wrap A P) A (fieldPut restore x y) y :=
  ⟨Subtype.ext rfl,rfl,rfl,rfl⟩

/-- A whole replacement keeps the encoding, all marks and the exact
ghost of the new field. The decoders accept the same set of images. -/
theorem field_replacement {S : Setting} {D : Type}
    {enc : PartEncoding K S.Vs} {accepts : (t : K.B) → K.Val t → List AByte → Prop}
    {s t : S.Vs.Ty} (src : PartLaw S.Vs enc accepts (Coerce.wrap A P) s)
    (dst : PartLaw S.Vs enc accepts A t)
    (marks : (u : K.B) → K.Val u → List D)
    (restore : ∀ y, Coerce.Takes A (Coerce.wrap A P) y)
    (x : (Coerce.wrap A P).Val) (y : A.Val) :
    let owner := fieldPut restore x y
    S.Vs.encode (src.repr owner) = S.Vs.encode (dst.repr y) ∧
    S.Vs.ghost (src.repr owner) = S.Vs.ghost (dst.repr y) ∧
    Coerce.fields marks (Coerce.wrap A P) owner = Coerce.fields marks A y ∧
    ∀ bs, S.Vs.decode s bs (S.Vs.ghost (src.repr owner)) = some (src.repr owner) ↔
      S.Vs.decode t bs (S.Vs.ghost (dst.repr y)) = some (dst.repr y) := by
  let same := (field_laws restore x y y).2.2.2
  obtain ⟨bytes,ghost⟩ := PartEncoding.same_encoding src.toRealizes dst.toRealizes same
  obtain ⟨forward,fields,_⟩ := transport_parts (S := S) src dst marks same
  obtain ⟨back,_,_⟩ := transport_parts (S := S) dst src marks (Coerce.parts_back same)
  exact ⟨bytes,ghost,fields,fun bs => ⟨forward bs,back bs⟩⟩

end Proverb.CoreSpec.Kernel.Protection
