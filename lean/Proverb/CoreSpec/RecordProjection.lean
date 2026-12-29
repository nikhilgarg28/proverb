import Proverb.CoreSpec.SharedProjection

/-!
Field-by-field transport on the original image. Each record has a
decoder law about its *own* fields. The proof below compares records
through those fields, without a cross-type decoder assumption. This
covers records with padding, arbitrary inaccessible subobjects carried
intact, and distinct logical witnesses between the same runtime fields.
-/
namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter

variable {S : Setting} {P : Program} {D : Type} {lower : Ty → S.Vs.Ty}
    {caller : Option String} {x y : Endpoint P S D lower caller}

/-- Omit only the logical fields classified as pure. Keep unit-size and
zero-size opaque objects. In particular the filter never tests size. -/
def runtime (fields : List (Occurrence S D)) : List (Occurrence S D) :=
  fields.filter (fun f => decide (treatment f.ty ≠ .pure))

def protectedFields (fields : List (Occurrence S D)) : List (Occurrence S D) :=
  fields.filter (fun f => decide (treatment f.ty = .intact))

private theorem selected (read : SlotValues S D) (i : Nat) (fs : List Field)
    (ok : WellFormed P read i fs) (plan : List (Nat × Ty)) (h : select i fs = some plan) :
    issued read plan = protectedFields (runtime (allFields read i fs)) := by
  induction fs generalizing i plan with
  | nil =>
    simp [select] at h
    simp [h, issued, runtime, allFields, protectedFields]
  | cons hd tail ih =>
    obtain ⟨name,t⟩ := hd
    obtain ⟨ty,_,_,_,rest⟩ := ok
    cases e : select (i+1) tail with
    | none => simp [select,e] at h
    | some ps =>
      have hyp := ih (i+1) rest ps e
      unfold issued protectedFields runtime at hyp ⊢
      cases ht : treatment t <;> simp [select,ht,e] at h
      all_goals subst plan; simp [allFields,ty,ht,hyp]

def Endpoint.runtimeFields (x : Endpoint P S D lower caller) :=
  runtime (allFields x.repr.read 0 x.repr.fields)

theorem Endpoint.selectedFields (x : Endpoint P S D lower caller) :
    issued x.repr.read x.plan = protectedFields x.runtimeFields := by
  apply selected x.repr.read 0 x.repr.fields x.repr.wf
  exact selected_record x.repr.actual x.checked

/-- Inspect only the bytes of each field. Advance from the unpadded
end of the preceding field, as in Storage.bytesTuple. The gap before
the field and the trailing padding are unconstrained. -/
def fieldReads (lower : Ty → S.Vs.Ty) (bs : List AByte) (off : Nat) :
    List (Occurrence S D) → Prop
  | [] => True
  | f :: fs =>
    let t := lower f.ty
    let pos := Storage.alignUp off (S.Vs.align t)
    let n := S.Vs.size t
    pos + n ≤ bs.length ∧
    S.Vs.decode t ((bs.drop pos).take n) (S.Vs.ghost f.value) = some f.value ∧
    fieldReads lower bs (pos + n) fs

/-- An individual record must have this decoder before the structural
rule applies. This law depends on no other endpoint. -/
def FieldDecoder (x : Endpoint P S D lower caller) : Prop :=
  ∀ bs, x.admits bs ↔ bs.length = S.Vs.size (lower x.ty) ∧ fieldReads lower bs 0 x.runtimeFields

/-- One proof of field correspondence discharges *both* the image
requirement and the ordered occurrence requirement. -/
theorem records (src : FieldDecoder x) (dst : FieldDecoder y)
    (typed : S.Vs.hasTy x.val (lower x.ty))
    (layout : Storage.bytesOf P x.ty = Storage.bytesOf P y.ty)
    (fields : x.runtimeFields = y.runtimeFields) :
    Transport x y ∧ S.Vs.align (lower x.ty) = S.Vs.align (lower y.ty) := by
  rw [x.layout,y.layout] at layout
  injection layout with pair
  have extent : S.Vs.size (lower x.ty) = S.Vs.size (lower y.ty) := congrArg Prod.fst pair
  refine ⟨⟨typed,extent,?_,?_⟩,congrArg Prod.snd pair⟩
  · intro bs read
    rw [src bs] at read
    rw [dst bs, ← fields, ← extent]
    exact read
  · rw [x.selectedFields,y.selectedFields,fields]

/-- At matching alignment the source place alone supplies the bounds
and alignment for the target read. No projection of a padding byte
and no second authority at the same location are needed. -/
theorem read_record {a : Loc} (facts : Transport x y ∧ S.Vs.align (lower x.ty) = S.Vs.align (lower y.ty))
    {w : World S} (inv : Inv S w)
    {c : Nat} {Q : Type} (I : PlaceImpl S c (lower x.ty) a Q) (r : Q) (ready : I.ready r)
    (source : I.value r ready = x.val)
    (frame : Holding S.F) (own : w.own = join (I.stakes r) frame) :
    observe w.mem (lower x.ty) a = some x.val ∧
    ∃ bs, Raw.Step w.mem.raw (.read a.addr (S.Vs.size (lower y.ty)) (S.Vs.align (lower y.ty)))
      (.bytes bs) w.mem.raw ∧ y.admits bs := by
  apply Projection.read ⟨facts.1⟩ inv I r ready source frame own
  intro b live
  have read := via_read inv I ready own
  unfold observe at read
  rw [live, Option.bind_some] at read
  have fit := (observe_parts read).1
  unfold fits at fit ⊢
  rw [← facts.1.extent, ← facts.2]
  exact fit

end Proverb.CoreSpec.Kernel.Protection
