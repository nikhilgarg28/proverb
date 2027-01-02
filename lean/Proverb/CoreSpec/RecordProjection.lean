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

/-- Interpret the executable plan with the sizes of the actual machine
types. If its equality obligations hold, *every* readable source image
satisfies the target fields. The proof also accounts for all zero-size
occurrences, even when skipping other fields leaves the same offset. -/
def fieldPlan (lower : Ty → S.Vs.Ty) :=
  projectFields (α := Occurrence S D) (·.ty)
    (fun t => some (S.Vs.size (lower t), S.Vs.align (lower t)))

theorem project_reads {fs gs : List (Occurrence S D)} {i j : Nat}
    {pairs : List (Occurrence S D × Occurrence S D)}
    (plan : fieldPlan (D := D) lower fs gs i j = some pairs)
    (agree : ∀ pair ∈ pairs, pair.1 = pair.2) :
    protectedFields fs = protectedFields gs ∧
      ∀ bs, fieldReads lower bs i fs → fieldReads lower bs j gs := by
  unfold fieldPlan at plan
  induction fs generalizing gs i j pairs with
  | nil =>
    cases gs with
    | nil => exact ⟨rfl,fun _ _ => trivial⟩
    | cons => simp [projectFields] at plan
  | cons f fs ih =>
    let next := Storage.alignUp i (S.Vs.align (lower f.ty)) + S.Vs.size (lower f.ty)
    have skip (data : treatment f.ty = .data)
        (rest : fieldPlan (D := D) lower fs gs next j = some pairs) :
        protectedFields (f :: fs) = protectedFields gs ∧
          ∀ bs, fieldReads lower bs i (f :: fs) → fieldReads lower bs j gs := by
      obtain ⟨kept,h⟩ := ih rest agree
      refine ⟨?_, fun bs r => h bs r.2.2⟩
      simpa [protectedFields,data] using kept
    cases gs with
    | nil =>
      simp [projectFields, guard] at plan
      split at plan
      · exact skip (by assumption) (by simpa [fieldPlan, next] using plan)
      · contradiction
    | cons g gs =>
      simp [projectFields] at plan
      split at plan
      · rename_i same
        simp [Option.bind_eq_some_iff] at plan
        obtain ⟨tail,rest,rfl⟩ := plan
        have e : f = g := agree (f,g) (by simp)
        subst g
        obtain ⟨kept,h⟩ := ih rest (fun p hp => agree p (by simp [hp]))
        refine ⟨?_,?_⟩
        · simp only [protectedFields, List.filter_cons] at kept ⊢
          rw [kept]
        · intro bs r
          exact ⟨by rw [← same.1]; exact r.1, by rw [← same.1]; exact r.2.1, h bs r.2.2⟩
      · simp [guard] at plan
        split at plan
        · exact skip (by assumption) (by simpa [fieldPlan, next] using plan)
        · contradiction

/-- One-way movement may forget data in a target hole. Only the
matched occurrences have equalities. No converse follows. -/
theorem projected_records (src : FieldDecoder x) (dst : FieldDecoder y)
    (typed : S.Vs.hasTy x.val (lower x.ty))
    (layout : Storage.bytesOf P x.ty = Storage.bytesOf P y.ty)
    {pairs : List (Occurrence S D × Occurrence S D)}
    (plan : fieldPlan (D := D) lower x.runtimeFields y.runtimeFields 0 0 = some pairs)
    (agree : ∀ pair ∈ pairs, pair.1 = pair.2) :
    Transport x y ∧ S.Vs.align (lower x.ty) = S.Vs.align (lower y.ty) := by
  obtain ⟨kept,reads⟩ := project_reads plan agree
  rw [x.layout,y.layout] at layout
  injection layout with pair
  have extent : S.Vs.size (lower x.ty) = S.Vs.size (lower y.ty) := congrArg Prod.fst pair
  refine ⟨⟨typed,extent,?_,?_⟩,congrArg Prod.snd pair⟩
  · intro bs read
    rw [src bs] at read
    rw [dst bs, ← extent]
    exact ⟨read.1, reads bs read.2⟩
  · rw [x.selectedFields,y.selectedFields,kept]

/-- The source address and block alignment are both multiples of the
target alignment. A smaller alignment suffices when the layouts have
the required power-of-two alignment. This includes a nonzero offset. -/
theorem read_weaker {a : Loc} (p : Projection a x y)
    (src : ∃ n : Nat, S.Vs.align (lower x.ty) = 2 ^ n)
    (dst : ∃ n : Nat, S.Vs.align (lower y.ty) = 2 ^ n)
    (le : S.Vs.align (lower y.ty) ≤ S.Vs.align (lower x.ty))
    {w : World S} (inv : Inv S w)
    {c : Nat} {Q : Type} (I : PlaceImpl S c (lower x.ty) a Q) (r : Q) (ready : I.ready r)
    (source : I.value r ready = x.val)
    (frame : Holding S.F) (own : w.own = join (I.stakes r) frame) :
    observe w.mem (lower x.ty) a = some x.val ∧
    ∃ bs, Raw.Step w.mem.raw (.read a.addr (S.Vs.size (lower y.ty)) (S.Vs.align (lower y.ty)))
      (.bytes bs) w.mem.raw ∧ y.admits bs := by
  have divides : S.Vs.align (lower y.ty) ∣ S.Vs.align (lower x.ty) := by
    obtain ⟨i,hi⟩ := src
    obtain ⟨j,hj⟩ := dst
    rw [hi,hj] at le ⊢
    exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)
  apply p.read inv I r ready source frame own
  intro b live
  have obs := via_read inv I ready own
  unfold observe at obs
  rw [live, Option.bind_some] at obs
  obtain ⟨bound,off,block⟩ := (observe_parts obs).1
  exact ⟨by rw [← p.transport.extent]; exact bound,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans divides (Nat.dvd_of_mod_eq_zero off)),
    Nat.dvd_trans divides block⟩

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

/-- Read once through the original place. Both projections admit this
very image. Even when their types agree, distinct logical witnesses
cannot both be recorded observations of this cell. -/
theorem simultaneous {z : Endpoint P S D lower caller} {a : Loc}
    (p : Projection a x y) (q : Projection a x z)
    (hy : S.Vs.align (lower x.ty) = S.Vs.align (lower y.ty))
    (hz : S.Vs.align (lower x.ty) = S.Vs.align (lower z.ty))
    {w : World S} (inv : Inv S w)
    {c : Nat} {Q : Type} (I : PlaceImpl S c (lower x.ty) a Q) (r : Q) (ready : I.ready r)
    (source : I.value r ready = x.val)
    (frame : Holding S.F) (own : w.own = join (I.stakes r) frame) :
    observe w.mem (lower x.ty) a = some x.val ∧
    (∃ bs, Raw.Step w.mem.raw (.read a.addr (S.Vs.size (lower y.ty)) (S.Vs.align (lower y.ty)))
      (.bytes bs) w.mem.raw ∧
      Raw.Step w.mem.raw (.read a.addr (S.Vs.size (lower z.ty)) (S.Vs.align (lower z.ty)))
      (.bytes bs) w.mem.raw ∧ y.admits bs ∧ z.admits bs) ∧
    (observe w.mem (lower y.ty) a = some y.val →
      observe w.mem (lower z.ty) a = some z.val → y.val = z.val) := by
  have identity : Transport x x := ⟨p.transport.typed,rfl,fun _ read => read,rfl⟩
  obtain ⟨obs,bs,raw,read⟩ := read_record ⟨identity,rfl⟩ inv I r ready source frame own
  refine ⟨obs,⟨bs,?_,?_,p.transport.accepts bs read,q.transport.accepts bs read⟩,?_⟩
  · rw [← p.transport.extent, ← hy]
    exact raw
  · rw [← q.transport.extent, ← hz]
    exact raw
  · intro left right
    exact ((agrees_iff left).mp right).2

end Proverb.CoreSpec.Kernel.Protection
