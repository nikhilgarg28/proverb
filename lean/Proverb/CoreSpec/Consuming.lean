import Proverb.Machine.Coerce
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

namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter

variable {P : Program} {S : Setting} {D : Type} {lower : Ty → S.Vs.Ty}
    {caller : Option String}

/-- The first explicit introduction opens only records with no protected
slots. Scalars have no declaration to open. Both describe the same kind
of field sequence. The unit contributes an empty sequence by construction. -/
structure DataView (P : Program) (S : Setting) (D : Type) (lower : Ty → S.Vs.Ty) where
  ty : Ty
  val : S.Vs.V
  fields : List (Occurrence S D)
  fits : ∃ n, fitsAt P n ty = true
  layout : Storage.bytesOf P ty = .ok (S.Vs.size (lower ty), S.Vs.align (lower ty))
  free : S.gst (S.Vs.ghost val) = empty
  decoder : ∀ bs : List AByte, bs.length = S.Vs.size (lower ty) →
    (S.Vs.decode (lower ty) bs (S.Vs.ghost val) = some val ↔ fieldReads lower bs 0 fields)

def DataView.ofRecord (x : Endpoint P S D lower caller) (law : FieldDecoder x)
    (noSlots : x.plan = []) : DataView P S D lower where
  ty := x.ty
  val := x.val
  fields := x.runtimeFields
  fits := x.fits
  layout := x.layout
  free := by
    have h := (x.repr.keeps x.checked).1
    rw [noSlots] at h
    exact h
  decoder := fun bs len => (law bs).trans (and_iff_right len)

/-- This constructor uses the ordinary Copy law for a primitive. There
is no test for an empty holding that would admit a nominal marker. -/
def DataView.scalar (t : Ty) (v : S.Vs.V) (_leaf : treatment t = .data)
    (copy : S.Vs.copyable (S.Vs.ghost v))
    (bound : ∃ n, fitsAt P n t = true)
    (size : Storage.bytesOf P t = .ok (S.Vs.size (lower t), S.Vs.align (lower t))) :
    DataView P S D lower where
  ty := t
  val := v
  fields := [⟨t,v,[]⟩]
  fits := bound
  layout := size
  free := S.gst_copy _ copy
  decoder := by
    intro bs len
    have pos := S.Vs.align_pos (lower t)
    have off : Storage.alignUp 0 (S.Vs.align (lower t)) = 0 := by
      unfold Storage.alignUp
      rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul]
    simp [fieldReads, off, ← len]

theorem DataView.transfer (x y : DataView P S D lower)
    (layout : Storage.bytesOf P x.ty = Storage.bytesOf P y.ty)
    (same : x.fields = y.fields)
    (bs : List AByte) (len : bs.length = S.Vs.size (lower x.ty))
    (read : S.Vs.decode (lower x.ty) bs (S.Vs.ghost x.val) = some x.val)
    (mem : Mem S.Vs) (frame : Holding S.F)
    (inv : Inv S ⟨mem,join (S.gst (S.Vs.ghost x.val)) frame⟩) :
    S.Vs.decode (lower y.ty) bs (S.Vs.ghost y.val) = some y.val ∧
      Inv S ⟨mem,join (S.gst (S.Vs.ghost y.val)) frame⟩ := by
  rw [x.layout,y.layout] at layout
  injection layout with pair
  apply And.intro
  · apply (y.decoder bs (len.trans (congrArg Prod.fst pair))).mpr
    rw [← same]
    exact (x.decoder bs len).mp read
  · rw [y.free,← x.free]
    exact inv

end Proverb.CoreSpec.Kernel.Protection

namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter

variable {K : Coerce.Basis} {S : Setting} {D : Type}

/-- A leaf decoder takes its own subimage, including any padding.
Consume one cell even at size zero. An empty array marker has no
payload, whereas a base type of size zero still has a typed value. -/
def partReads (accepts : (t : K.B) → K.Val t → List AByte → Prop) :
    List (Coerce.Cell K) → List AByte → Prop
  | [], bs => bs = []
  | ⟨.none _, _⟩ :: rest, bs => partReads accepts rest bs
  | ⟨.base t, v⟩ :: rest, bs =>
    K.size t ≤ bs.length ∧ accepts t v (bs.take (K.size t)) ∧
    partReads accepts rest (bs.drop (K.size t))

/-- Strengthen the original canonical encoding model with an independent
decoder law for each endpoint. A proof about canonical bytes alone does
not satisfy this law. -/
structure PartLaw (V : Values) (enc : PartEncoding K V)
    (accepts : (t : K.B) → K.Val t → List AByte → Prop)
    (A : Coerce.Shape K) (t : V.Ty) extends PartEncoding.Realizes enc A t where
  decoder : ∀ a bs, V.decode t bs (V.ghost (repr a)) = some (repr a) ↔
    partReads accepts (A.parts a) bs

variable {enc : PartEncoding K S.Vs} {accepts : (t : K.B) → K.Val t → List AByte → Prop}
    {A B : Coerce.Shape K} {s t : S.Vs.Ty}

/-- The transport premise of structural_move, including the erased
obligations and the original holding in any frame. The sequence of
marks is independent of whether any individual mark carries a stake. -/
theorem transport_parts (src : PartLaw S.Vs enc accepts A s)
    (dst : PartLaw S.Vs enc accepts B t)
    (marks : (u : K.B) → K.Val u → List D)
    {a : A.Val} {b : B.Val} (same : Coerce.Same A B a b) :
    (∀ bs, S.Vs.decode s bs (S.Vs.ghost (src.repr a)) = some (src.repr a) →
      S.Vs.decode t bs (S.Vs.ghost (dst.repr b)) = some (dst.repr b)) ∧
    Coerce.fields marks A a = Coerce.fields marks B b ∧
    (∀ mem : Mem S.Vs, ∀ frame : Holding S.F,
      Inv S ⟨mem,join (S.gst (S.Vs.ghost (src.repr a))) frame⟩ →
      Inv S ⟨mem,join (S.gst (S.Vs.ghost (dst.repr b))) frame⟩) := by
  refine ⟨?_, Coerce.same_fields marks same, ?_⟩
  · intro bs h
    apply (dst.decoder b bs).mpr
    rw [← show A.parts a = B.parts b from same]
    exact (src.decoder a bs).mp h
  · intro mem frame inv
    have ghost := (PartEncoding.same_encoding src.toRealizes dst.toRealizes same).2
    rw [← ghost]
    exact inv

/-- The source validity premise supplies the witness. Proofs about the
entire structural key, including the type of an empty part, need no
enumeration of intermediate values. -/
theorem structural_move (src : PartLaw S.Vs enc accepts A s)
    (dst : PartLaw S.Vs enc accepts B t) (marks : (u : K.B) → K.Val u → List D)
    {a : A.Val} (valid : Coerce.Takes A B a) :
    ∃ b, Coerce.Same A B a b ∧ (∀ c, Coerce.Same A B a c → b = c) ∧
      Coerce.fields marks A a = Coerce.fields marks B b ∧
      ∀ bs, S.Vs.decode s bs (S.Vs.ghost (src.repr a)) = some (src.repr a) →
        S.Vs.decode t bs (S.Vs.ghost (dst.repr b)) = some (dst.repr b) := by
  obtain ⟨b,same⟩ := valid
  obtain ⟨read,parts,_⟩ := transport_parts (S := S) src dst marks same
  exact ⟨b,same,fun _ => Coerce.parts_one same,parts,read⟩

/-- The exclusive loan fixes its part count at entry. For each
replacement with that count, ReturnsAt supplies the reverse witness.
It is unique and restoring it exchanges the new holdings, without
requiring any particular contents of padding. -/
theorem structural_restore (src : PartLaw S.Vs enc accepts A s)
    (dst : PartLaw S.Vs enc accepts B t) (marks : (u : K.B) → K.Val u → List D)
    (back : Coerce.ReturnsAt A B) (entry : A.Val) (y : B.Val)
    (count : (A.parts entry).length = (B.parts y).length) :
    ∃ x, Coerce.Same A B x y ∧ (∀ a, Coerce.Same A B a y → x = a) ∧
      Coerce.fields marks B y = Coerce.fields marks A x ∧
      S.Vs.encode (dst.repr y) = S.Vs.encode (src.repr x) ∧
      (∀ bs, S.Vs.decode t bs (S.Vs.ghost (dst.repr y)) = some (dst.repr y) →
        S.Vs.decode s bs (S.Vs.ghost (src.repr x)) = some (src.repr x)) ∧
      (∀ mem : Mem S.Vs, ∀ frame : Holding S.F,
        Inv S ⟨mem,join (S.gst (S.Vs.ghost (dst.repr y))) frame⟩ →
        Inv S ⟨mem,join (S.gst (S.Vs.ghost (src.repr x))) frame⟩) := by
  obtain ⟨x,same⟩ := back y ⟨entry,count⟩
  have rev := Coerce.parts_back same
  obtain ⟨read,parts,hold⟩ := transport_parts (S := S) dst src marks rev
  have bytes := (PartEncoding.same_encoding dst.toRealizes src.toRealizes rev).1
  exact ⟨x,same,fun _ h => Coerce.parts_one rev (Coerce.parts_back h),parts,bytes,read,hold⟩

end Proverb.CoreSpec.Kernel.Protection
