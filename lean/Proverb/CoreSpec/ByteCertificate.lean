import Proverb.CoreSpec.Consuming

/-! Discharge the two machine premises of Foundation's byte selector
against a real representation. A validator which merely accepts every
successful read cannot supply the first premise. -/
namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter

/-- A successful decoder supplies a witness. This equivalence puts the
remaining burden on the proof that a class's valid test decides whether
its decoder succeeds. It does not install an axiom about that test. -/
theorem reader_witnesses {V : Values} {t : V.Ty} {A : Type} (reader : Reader V t A)
    (bytes : List AByte) :
    (∃ v, V.decode t bytes reader.g = some v) ↔ ∃ x, reader.read bytes = some x := by
  constructor
  · rintro ⟨v,ok⟩
    obtain ⟨x,read,_⟩ := reader.of_decode ok
    exact ⟨x,read⟩
  · rintro ⟨x,read⟩
    exact ⟨reader.repr x,reader.decodes read⟩

variable {P : Program} {S : Setting} {D : Type} {lower : Ty → S.Vs.Ty}
    {caller : Option String} {x y : Endpoint P S D lower caller}

/-- The source is a writer, the target only needs to read. A proof
about *one* common list of bytes suffices because the writer's exact
law rules out any other source image. Retain the two empty-occurrence
checks independently of whether the ghost contributes to a holding. -/
theorem common_bytes {A B : Type} {u : Ty} (src : Writer S.Vs (lower x.ty) A)
    (dst : Reader S.Vs (lower u) B) {a : A} {b : B} {bs : List AByte}
    (left : x.val = src.repr a) (right : y.val = dst.repr b) (ty : y.ty = u)
    (size : S.Vs.size (lower x.ty) = S.Vs.size (lower u))
    (free : issued x.repr.read x.plan = []) (clear : issued y.repr.read y.plan = [])
    (source : src.read bs = some a) (target : dst.read bs = some b) : Transport x y := by
  apply bytes_transport src dst left right ty size free clear
  rw [src.exact bs a source]
  exact target

/-- Replacing a validator by the constant true preserves reads-imply-valid
but would make it possible to manufacture a witness for a rejected image. -/
theorem incomplete_validator :
    ∃ (read : List AByte → Option Unit) (valid : List AByte → Prop),
      (∀ bs x, read bs = some x → valid bs) ∧ ¬(∀ bs, valid bs → ∃ x, read bs = some x) := by
  refine ⟨fun _ => none,fun _ => True,fun _ _ _ => trivial,?_⟩
  intro all
  obtain ⟨_,impossible⟩ := all [] trivial
  contradiction

end Proverb.CoreSpec.Kernel.Protection
