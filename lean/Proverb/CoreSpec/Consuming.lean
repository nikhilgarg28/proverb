import Proverb.CoreSpec.RecordProjection
import Proverb.Coerce
import Proverb.Machine.ByteViews

/-!
Specialize the single consuming request to the two chapter 111 predicates.
Each endpoint must supply its own layout and representation evidence.
The byte proof uses a Writer only on the source. A reader may accept
several different images of one target, including different padding.
-/
namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter

variable {P : Program} {S : Setting} {D : Type} {lower : Ty → S.Vs.Ty}
    {caller : Option String} {x y : Endpoint P S D lower caller}

theorem Transport.refl (typed : S.Vs.hasTy x.val (lower x.ty)) : Transport x x :=
  ⟨typed, rfl, fun _ h => h, rfl⟩

/-- Only values satisfying the original postcondition need a realized
endpoint. Package them into a machine postcondition without choice. -/
theorem request_of_unique {B : Type} {u : Ty} (repr : B → S.Vs.V) (post : B → Prop)
    (valid : ∃ b, post b) (one : ∀ b c, post b → post c → b = c)
    (witness : ∀ b, post b → ∃ dst : Endpoint P S D lower caller,
      dst.ty = u ∧ dst.val = repr b ∧ Transport x dst) :
    Request x u (fun v => ∃ b, post b ∧ v = repr b) := by
  obtain ⟨b,hb⟩ := valid
  obtain ⟨dst,ty,val,proof⟩ := witness b hb
  refine ⟨dst,ty,proof,⟨b,hb,val⟩,?_⟩
  rintro _ ⟨c,hc,rfl⟩
  rw [← one b c hb hc, val]

/-- Each side independently translates typed parts to runtime fields.
Equality of the parts therefore carries every protected occurrence. -/
theorem request_parts {K : Coerce.Basis} {A B : Coerce.Ty K} {u : Ty}
    (fields : (t : K.B) → K.Val t → List (Occurrence S D))
    (a : A.Val) (repr : B.Val → S.Vs.V)
    (takes : Coerce.Takes A.toShape B.toShape a)
    (typed : S.Vs.hasTy x.val (lower x.ty)) (src : FieldDecoder x)
    (left : x.runtimeFields = Coerce.fields fields A.toShape a)
    (size : Storage.bytesOf P x.ty = .ok (A.size, A.align))
    (layout : Storage.bytesOf P u = .ok (B.size, B.align))
    (right : ∀ b, ∃ dst : Endpoint P S D lower caller, dst.ty = u ∧
      dst.val = repr b ∧ FieldDecoder dst ∧ dst.runtimeFields = Coerce.fields fields B.toShape b) :
    Request x u (fun v => ∃ b, Coerce.Same A.toShape B.toShape a b ∧ v = repr b) := by
  apply request_of_unique repr _ takes (fun _ _ => Coerce.parts_one)
  intro b same
  obtain ⟨dst,ty,val,dec,fs⟩ := right b
  obtain ⟨sz,al⟩ := Coerce.coerces_layout (Coerce.coerces_of_same same)
  exact ⟨dst,ty,val,(records src dec typed (by rw [ty,size,layout,sz,al])
    (by rw [left,fs,Coerce.same_fields fields same])).1⟩

/-- A Writer identifies *every* admitted image. A fixed ghost alone
does not rule out zero-sized obligations. Require both issuances empty. -/
theorem bytes_transport {A B : Type} {u : Ty} (src : Writer S.Vs (lower x.ty) A)
    (dst : Reader S.Vs (lower u) B) {a : A} {b : B}
    (left : x.val = src.repr a) (right : y.val = dst.repr b) (ty : y.ty = u)
    (size : S.Vs.size (lower x.ty) = S.Vs.size (lower u))
    (free : issued x.repr.read x.plan = []) (clear : issued y.repr.read y.plan = [])
    (read : dst.read (S.Vs.encode (src.repr a)) = some b) : Transport x y := by
  refine ⟨by rw [left]; exact src.typed a, by rw [ty,size], ?_, free.trans clear.symm⟩
  intro bs ok
  unfold Endpoint.admits at ok ⊢
  rw [left,src.canonical _ (src.typed a)] at ok
  obtain ⟨c,h,eq⟩ := src.of_decode ok
  rw [src.inj c a eq] at h
  rw [ty,right,dst.canonical _ (dst.typed b),← src.exact bs a h]
  exact dst.decodes read

theorem request_bytes {A B : Type} {u : Ty} (src : Writer S.Vs (lower x.ty) A)
    (dst : Reader S.Vs (lower u) B) (a : A)
    (left : x.val = src.repr a) (free : issued x.repr.read x.plan = [])
    (size : S.Vs.size (lower x.ty) = S.Vs.size (lower u))
    (valid : ∃ b, dst.read (S.Vs.encode (src.repr a)) = some b)
    (right : ∀ b, ∃ y : Endpoint P S D lower caller,
      y.ty = u ∧ y.val = dst.repr b ∧ issued y.repr.read y.plan = []) :
    Request x u (fun v => ∃ b, dst.read (S.Vs.encode (src.repr a)) = some b ∧ v = dst.repr b) := by
  apply request_of_unique dst.repr _ valid (fun _ _ p q => Option.some.inj (p.symm.trans q))
  intro b read
  obtain ⟨y,ty,val,clear⟩ := right b
  exact ⟨y,ty,val,bytes_transport src dst left val ty size free clear read⟩

end Proverb.CoreSpec.Kernel.Protection
