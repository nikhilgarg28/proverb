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

/-- Interpret the exact selector supplied by Foundation's byte_move.
Only the selected reading needs a target. The protected occurrence
checks come from class eligibility, never from successful validation. -/
theorem request_common {A B : Type} {u : Ty} (src : Writer S.Vs (lower x.ty) A)
    (dst : Reader S.Vs (lower u) B) (a : A) (bytes : List AByte) (post : B → Prop)
    (left : x.val = src.repr a)
    (size : S.Vs.size (lower x.ty) = S.Vs.size (lower u))
    (free : issued x.repr.read x.plan = [])
    (selected : ∃ b, (src.read bytes = some a ∧ dst.read bytes = some b) ∧
      post b ∧ ∀ c, post c → b = c)
    (realize : ∀ b, post b → ∃ y : Endpoint P S D lower caller,
      y.ty = u ∧ y.val = dst.repr b ∧ issued y.repr.read y.plan = []) :
    Request x u (fun v => ∃ b, post b ∧ v = dst.repr b) := by
  obtain ⟨b,⟨source,target⟩,ok,one⟩ := selected
  obtain ⟨z,ty,val,clear⟩ := realize b ok
  have move := common_bytes src dst left val ty size free clear source target
  refine ⟨z,ty,move,⟨b,ok,val⟩,?_⟩
  rintro _ ⟨c,hc,rfl⟩
  rw [← one c hc,val]

/-- The checked reference and aligned middle paths supply a reading
conditional on the length of the tested input. Recover that length
from the source writer and the actual extent of the borrowed place.
An unrelated successful check supplies no fact about this loan. This
does not derive either the address or ownership from the reading. -/
theorem checked_reading {A B : Type} {u : Ty} (src : Writer S.Vs (lower x.ty) A)
    (dst : Reader S.Vs (lower u) B) (a : A) (bytes : List AByte)
    (left : x.val = src.repr a) (tested : bytes = S.Vs.encode (src.repr a))
    (size : S.Vs.size (lower x.ty) = S.Vs.size (lower u))
    (free : issued x.repr.read x.plan = [])
    (valid : bytes.length = S.Vs.size (lower u) → ∃ b, dst.read bytes = some b)
    (realize : ∀ b, dst.read bytes = some b → ∃ y : Endpoint P S D lower caller,
      y.ty = u ∧ y.val = dst.repr b ∧ issued y.repr.read y.plan = []) :
    Request x u (fun v => ∃ b, dst.read bytes = some b ∧ v = dst.repr b) := by
  have width : bytes.length = S.Vs.size (lower u) := by
    rw [tested]
    exact (S.Vs.encode_len _ _ (src.typed a)).trans size
  obtain ⟨b,read⟩ := valid width
  apply request_common src dst a bytes (fun z => dst.read bytes = some z)
    left size free _ realize
  refine ⟨b,⟨?_,read⟩,read,fun c hc => Option.some.inj (read.symm.trans hc)⟩
  rw [tested,src.inverse]

/-- A replacement through a byte view must restore the owner, even
when the selected target was only a subset of the owner's possible
values. A total owner reader supplies existence. Its Writer law makes
the restored image exact, so the replacement can be read back and
both directions preserve every occurrence. This is a statement about
the bytes of one cell. It grants no right to write or move the cell. -/
theorem byte_replacement {A B : Type} {t : Ty}
    (owner : Writer S.Vs (lower t) A) (view : Writer S.Vs (lower y.ty) B)
    (any : owner.toReader.Any)
    (size : S.Vs.size (lower t) = S.Vs.size (lower y.ty))
    (b : B) (right : y.val = view.repr b)
    (clear : issued y.repr.read y.plan = [])
    (realize : ∀ a, ∃ x : Endpoint P S D lower caller, x.ty = t ∧
      x.val = owner.repr a ∧ issued x.repr.read x.plan = []) :
    ∃ a, owner.read (S.Vs.encode y.val) = some a ∧
      (∀ c, owner.read (S.Vs.encode y.val) = some c → a = c) ∧
      ∃ x : Endpoint P S D lower caller, x.ty = t ∧ x.val = owner.repr a ∧
        S.Vs.encode x.val = S.Vs.encode y.val ∧
        view.read (S.Vs.encode x.val) = some b ∧ Transport y x ∧ Transport x y := by
  have width := (S.Vs.encode_len _ _ (view.typed b)).trans size.symm
  obtain ⟨a,read⟩ := any _ width (view.data b)
  obtain ⟨z,zt,za,empty⟩ := realize a
  subst t
  have same := owner.exact _ a read
  refine ⟨a,by rw [right]; exact read,?_,z,rfl,za,?_,?_,?_,?_⟩
  · intro c hc
    rw [right] at hc
    exact Option.some.inj (read.symm.trans hc)
  · rw [right,za,same]
  · rw [za,same,view.inverse]
  · exact common_bytes view owner.toReader right za rfl size.symm clear empty
      (view.inverse b) read
  · exact common_bytes owner view.toReader za right rfl size empty clear
      read (view.inverse b)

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
