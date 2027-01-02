import Proverb.CoreSpec.ProtectedMove

/-!
A compiler construction for the machine ghost of a fixed record. Use
the underlying codec for the physical image, and attach the logical
parts of *all* the fields, in declaration order. No classifier runs
during assembly. An individual field still uses its original machine
value and the original Corp's stake function.

The physical carrier of a record must be neutral. It can contain tags,
padding information and arbitrary copyable data. Owning things twice,
once in this carrier and once in the fields, would be incorrect.
-/
namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter

/-- Type and payload are retained independently of the stake. Loan
identity includes the logical cell, even at a zero-sized address. -/
inductive Mark where
  | seal (ty : Ty)
  | grant (corp : Nat) (place : Loc) (fraction : KTm)
  | claim (corp : Nat) (index : KTm)
  | loan (scope : KTm) (exclusive : Bool) (place : Loc) (referent : Ty)
  | drop (ty : Ty) (method : String)
  | linear (ty : Ty)
  | thread (owner : Nat)
  | pinned (place : Loc)
  | atomic (place : Loc) (protocol : KTm)
  | foreign (place : Loc) (protocol : KTm)
  | opaque (ty : Ty) (payload : KTm)

structure ComponentGhost (S : Setting) where
  ty : Ty
  part : S.Vs.G
  marks : List Mark

variable {S : Setting} {P : Program}

def ComponentGhost.stake (c : ComponentGhost S) := S.gst c.part

/-- A raw pointer can be copied with its identity, including provenance.
A seal describing that identity alone never licenses copying an attached
claim, a scoped loan or a nominal owner. -/
def ComponentGhost.duplicable (p : ComponentGhost S) : Prop :=
  p.marks = [] ∨ ∃ t, p.ty = .ptr t ∧ p.marks = [.seal (.ptr t)]

/-- A product extension of the actual machine codec. Preserve the
codec's rejection and its handling of padding. A byte fill alone never
supplies the new ghost. -/
def fieldCodec (S : Setting) : Values where
  Ty := S.Vs.Ty
  V := S.Vs.V × List (ComponentGhost S)
  G := S.Vs.G × List (ComponentGhost S)
  tyEq := S.Vs.tyEq
  size := S.Vs.size
  align := S.Vs.align
  hasTy v t := S.Vs.hasTy v.1 t
  encode v := S.Vs.encode v.1
  ghost v := (S.Vs.ghost v.1, v.2)
  decode t bs g := (S.Vs.decode t bs g.1).map (·,g.2)
  copyable g := S.Vs.copyable g.1 ∧ ∀ p ∈ g.2, S.Vs.copyable p.part ∧ p.duplicable
  plain _ := none
  plain_copyable := by intros; contradiction
  align_pos := S.Vs.align_pos
  align_dvd_size := S.Vs.align_dvd_size
  encode_len v t := S.Vs.encode_len v.1 t
  roundtrip v t h := by simp [S.Vs.roundtrip _ _ h]
  decode_ty := by
    intro t bs g v h
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    exact S.Vs.decode_ty _ _ _ _ hu
  decode_ghost := by
    intro t bs g v h
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Prod.ext (S.Vs.decode_ghost _ _ _ _ hu) rfl

/-- The ordinary machine load cannot duplicate an attached duty even
when its stakeholder contributes the unit of the charter. -/
theorem marked_not_copyable {g : S.Vs.G} {parts : List (ComponentGhost S)}
    {p : ComponentGhost S} (member : p ∈ parts) (duty : ¬ p.duplicable) :
    ¬ (fieldCodec S).copyable (g,parts) :=
  fun copy => duty (copy.2 p member).2

theorem pointer_copy {g b : S.Vs.G} (plain : S.Vs.copyable g)
    (payload : S.Vs.copyable b) (t : Ty) :
    (fieldCodec S).copyable (g, [⟨.ptr t,b,[.seal (.ptr t)]⟩]) := by
  refine ⟨plain, ?_⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨payload, Or.inr ⟨t,rfl,rfl⟩⟩

theorem pointer_with_duty {g b : S.Vs.G} (t : Ty) (m : Mark) (more : List Mark) :
    ¬ (fieldCodec S).copyable (g, [⟨.ptr t,b,.seal (.ptr t) :: m :: more⟩]) := by
  apply marked_not_copyable (List.mem_singleton_self _)
  simp [ComponentGhost.duplicable]

abbrev Books (S : Setting) := (c : Nat) → Corp (fieldCodec S) S.F c

def fieldMachine (S : Setting) (C : Books S) : Setting where
  Vs := fieldCodec S
  F := S.F
  C := C
  gst g := join (S.gst g.1) (big g.2 ComponentGhost.stake)
  gst_copy := by
    intro g h
    have free := big_congr g.2 ComponentGhost.stake (fun _ => empty)
      (fun p hp => S.gst_copy _ (h.2 p hp).1)
    rw [free, big_empty, unit, S.gst_copy _ h.1]

/-- The input to assembly is typed, unclassified field data. A field
which Core can copy must already be copyable by the original machine.
The type of a scalar or logical field has no place for extra rights. -/
def Payload : Ty → Type
  | .int .. | .bool | .char | .float .. | .logical .. | .tuple [] _ => Unit
  | _ => List Mark

def extraMarks : (t : Ty) → Payload t → List Mark
  | .int .. | .bool | .char | .float .. | .logical .. | .tuple [] _ => fun _ => []
  | .ptr .. | .static .. | .named .. | .tuple (_ :: _) _ | .array .. | .assoc .. | .param ..
  | .slice .. | .str | .never | .externFn .. | .fnPtr .. | .any .. | .const .. => id

/-- Preserve a nominal occurrence even when the ghost is empty. This
definition is independent of the selector and its lookup of indices. -/
def signals (t : Ty) (p : Payload t) : List Mark :=
  match t with
  | .int .. | .bool | .char | .float .. | .logical .. | .tuple [] _ => []
  | u => .seal u :: extraMarks u p

theorem protected_seal (t : Ty) (p : Payload t) (h : treatment t = .intact) :
    signals t p = .seal t :: extraMarks t p := by
  cases t <;> try rfl
  case tuple ts ps => cases ts <;> first | rfl | simp [treatment] at h
  case logical ty form => cases ty <;> simp [treatment] at h
  all_goals simp [treatment] at h

structure SourceField (P : Program) (S : Setting) (t : Ty) where
  val : S.Vs.V
  extra : Payload t
  copy : isCopy P t = true → S.Vs.copyable (S.Vs.ghost val)

abbrev SourceFields (P : Program) (S : Setting) := Nat → (t : Ty) → SourceField P S t

def fieldAt (C : Books S) (src : SourceFields P S) : SlotValues (fieldMachine S C) Mark :=
  fun i t => ⟨t, ((src i t).val, []), signals t (src i t).extra⟩

def assemble (src : SourceFields P S) (i : Nat) : List Field → List (ComponentGhost S)
  | [] => []
  | (_,t) :: fs =>
    ⟨t, S.Vs.ghost (src i t).val, signals t (src i t).extra⟩ :: assemble src (i+1) fs

theorem assemble_fields (C : Books S) (src : SourceFields P S) (i : Nat) (fs : List Field) :
    big (assemble src i fs) ComponentGhost.stake =
      big (allFields (fieldAt C src) i fs) Occurrence.stakes ∧
    (assemble src i fs).flatMap ComponentGhost.marks =
      (allFields (fieldAt C src) i fs).flatMap Occurrence.duties := by
  induction fs generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons hd fs ih =>
    obtain ⟨n,t⟩ := hd
    have eq : (fieldAt C src i t).stakes = S.gst (S.Vs.ghost (src i t).val) :=
      unit _
    obtain ⟨a,b⟩ := ih (i+1)
    simp only [assemble, allFields, big_cons, eq, a, List.flatMap_cons, b]
    exact ⟨rfl,rfl⟩

theorem fieldAt_wf (C : Books S) (src : SourceFields P S) (i : Nat) (fs : List Field)
    (checked : ∀ f ∈ fs, checkedLeaf P f.2 = true) : WellFormed P (fieldAt C src) i fs := by
  induction fs generalizing i with
  | nil => trivial
  | cons hd fs ih =>
    obtain ⟨n,t⟩ := hd
    refine ⟨rfl,checked (n,t) (by simp),?_,?_,ih _ (fun f hf => checked f (by simp [hf]))⟩
    · intro copy
      exact ⟨(src i t).copy copy, by simp [fieldAt, fieldMachine, fieldCodec]⟩
    · cases t with
      | tuple ts _ => cases ts <;> first | rfl | trivial
      | _ => first | rfl | trivial

/-- Assemble a realization from the declaration, the neutral physical
carrier and typed inputs. Neither a total nor the selection is an input. -/
def translate (C : Books S) (src : SourceFields P S) {ty : Ty} {fs : List Field}
    (fields : fieldsOf P ty = some fs) (checked : ∀ f ∈ fs, checkedLeaf P f.2 = true)
    (raw : S.Vs.V) (neutral : S.Vs.copyable (S.Vs.ghost raw)) :
    Realizes P (fieldMachine S C) Mark ty (raw, assemble src 0 fs) where
  fields := fs
  actual := fields
  read := fieldAt C src
  wf := fieldAt_wf C src 0 fs checked
  total := by
    change join (S.gst (S.Vs.ghost raw)) (big (assemble src 0 fs) ComponentGhost.stake) = _
    rw [S.gst_copy _ neutral, unit_left]
    exact (assemble_fields C src 0 fs).1

theorem emitted_complete (C : Books S) (src : SourceFields P S)
    {ty : Ty} {fs : List Field} {m : Option String} {peer : Ty} {plan : List (Nat × Ty)}
    (fields : fieldsOf P ty = some fs)
    (raw : S.Vs.V) (neutral : S.Vs.copyable (S.Vs.ghost raw))
    (ok : record P m ty peer = some plan) :
    let V := fieldMachine S C
    V.gst (V.Vs.ghost (raw, assemble src 0 fs)) =
      big (issued (fieldAt C src) plan) Occurrence.stakes ∧
    (assemble src 0 fs).flatMap ComponentGhost.marks =
      (issued (fieldAt C src) plan).flatMap Occurrence.duties := by
  obtain ⟨a,b⟩ := (translate C src fields (checked_fields fields ok).1 raw neutral).keeps ok
  exact ⟨a, (assemble_fields C src 0 fs).2.trans b⟩

/-- The owner does not choose which fields to send to the compiler.
A successful query supplies the complete list and its accounting law
for every possible assignment of typed field values. -/
theorem certified_fields (C : Books S) {ty : Ty} {m : Option String} {peer : Ty} {plan : List (Nat × Ty)}
    (ok : record P m ty peer = some plan) :
    ∃ fs, fieldsOf P ty = some fs ∧
      ∀ (src : SourceFields P S) (raw : S.Vs.V), S.Vs.copyable (S.Vs.ghost raw) →
      let V := fieldMachine S C
      V.gst (V.Vs.ghost (raw, assemble src 0 fs)) =
        big (issued (fieldAt C src) plan) Occurrence.stakes ∧
      (assemble src 0 fs).flatMap ComponentGhost.marks =
        (issued (fieldAt C src) plan).flatMap Occurrence.duties := by
  obtain ⟨_,_,_,_,_,_,_,fs,h,_⟩ := record_complete (fun _ _ => ([] : List Mark)) P m ty peer plan ok
  exact ⟨fs,h, fun src raw neutral => emitted_complete C src h raw neutral ok⟩

/-- After an ordinary destruct and before a fresh constructor, compare
the fields without the enclosing nominal obligations. The two lists can
differ in names and erased data, but must select exactly the same ordered
positions and types. A change in an opaque payload cannot be hidden by
stake equality. This lemma gives no permission to destruct a record. -/
theorem rebuild_fields (C : Books S) (src : SourceFields P S)
    {xs ys : List Field} {plan : List (Nat × Ty)}
    (xok : select 0 xs = some plan) (yok : select 0 ys = some plan)
    (xwf : ∀ f ∈ xs, checkedLeaf P f.2 = true)
    (ywf : ∀ f ∈ ys, checkedLeaf P f.2 = true) :
    big (assemble src 0 xs) ComponentGhost.stake =
      big (assemble src 0 ys) ComponentGhost.stake ∧
    (assemble src 0 xs).flatMap ComponentGhost.marks =
      (assemble src 0 ys).flatMap ComponentGhost.marks := by
  rw [(assemble_fields C src 0 xs).1, (assemble_fields C src 0 ys).1,
      (assemble_fields C src 0 xs).2, (assemble_fields C src 0 ys).2]
  obtain ⟨a,b⟩ := accounted (fieldAt C src) 0 xs (fieldAt_wf C src 0 xs xwf) plan xok
  obtain ⟨c,d⟩ := accounted (fieldAt C src) 0 ys (fieldAt_wf C src 0 ys ywf) plan yok
  exact ⟨a.trans c.symm, b.trans d.symm⟩

end Proverb.CoreSpec.Kernel.Protection
