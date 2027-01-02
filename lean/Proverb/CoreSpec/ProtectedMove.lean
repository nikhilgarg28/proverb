import Proverb.CoreSpec.Protection
import Proverb.Machine.Corp

/-!
Connect the ordered Core field plan to machine holdings. A realization
accounts for *all* fields before classification. The only reduction from
a field to the empty holding uses the ordinary machine Copy law. Keeping
an opaque slot preserves the whole typed value and its provenance, even
when it contributes no stake. This lemma concerns a move. It supplies
neither a decoder nor permission to change a cell.
-/
namespace Proverb.CoreSpec.Kernel.Protection
open Proverb.Machine Proverb.Machine.Charter

/-- The only skipped constructors are copyable in Core. Check this on a
normalized field. Projected or abstract types have no such exemption.
`checkedLeaf` tests that they are plain too: `isPlain` is a partial
definition, about which nothing can be proved here. -/
theorem skip_copy (P : Program) (t : Ty) (normal : normTy P t = t)
    (skip : treatment t = .pure ∨ treatment t = .data) :
    isCopy P t = true := by
  unfold isCopy
  rw [isCopyF]
  cases t <;> first
    | simp only [structuralClass, normal]; done
    | simp [treatment] at skip
  case tuple ts ps => cases ts <;> simp_all [structuralClass]

variable {S : Setting} {P : Program}

/-- A field also retains its occurrence identity. The extra payload
can include borrow scopes and thread duties that carry no Corp stake. -/
structure Occurrence (S : Setting) (D : Type) where
  ty : Ty
  value : S.Vs.V
  duties : List D

variable {D : Type}

def Occurrence.stakes (q : Occurrence S D) : Holding S.F :=
  S.gst (S.Vs.ghost q.value)

abbrev SlotValues (S : Setting) (D : Type) := Nat → Ty → Occurrence S D

def allFields (read : SlotValues S D) (i : Nat) : List Field → List (Occurrence S D)
  | [] => []
  | (_,t) :: rest => read i t :: allFields read (i+1) rest

/-- Local translation laws for the actual fields, independent of a
proposed comparison or selected list. A raw scalar or logical value
cannot carry an extra marker. An enclosing marker is a nominal value. -/
def WellFormed (P : Program) (read : SlotValues S D) (i : Nat) : List Field → Prop
  | [] => True
  | (_,t) :: rest =>
    (read i t).ty = t ∧ checkedLeaf P t = true ∧
    (isCopy P t = true → S.Vs.copyable (S.Vs.ghost (read i t).value)) ∧
    (match t with
     | .int .. | .char | .bool | .float .. | .logical .. | .tuple [] _ => (read i t).duties = []
     | _ => True) ∧
    WellFormed P read (i+1) rest

/-- The emitted positions, as values rather than just field indices. -/
def issued (read : SlotValues S D) (plan : List (Nat × Ty)) :=
  plan.map (fun p => read p.1 p.2)

theorem accounted (read : SlotValues S D) (i : Nat) (fs : List Field)
    (ok : WellFormed P read i fs) (plan : List (Nat × Ty)) (h : select i fs = some plan) :
    big (allFields read i fs) Occurrence.stakes = big (issued read plan) Occurrence.stakes ∧
    (allFields read i fs).flatMap Occurrence.duties = (issued read plan).flatMap Occurrence.duties := by
  induction fs generalizing i plan with
  | nil => simp [select] at h; simp [h, allFields, issued]
  | cons hd tail ih =>
    obtain ⟨n,t⟩ := hd
    obtain ⟨_,checked,copy,extras,rest⟩ := ok
    cases e : select (i+1) tail with
    | none => simp [select,e] at h
    | some ps =>
      obtain ⟨stakes,ds⟩ := ih (i+1) rest ps e
      by_cases sk : treatment t = .pure ∨ treatment t = .data
      · have canCopy : isCopy P t = true := by
          rcases sk with e | e <;> simp [checkedLeaf, e] at checked <;> exact checked.1
        have free := S.gst_copy _ (copy canCopy)
        have no : (read i t).duties = [] := by
          cases t with
          | tuple ts _ => cases ts <;> first | exact extras | simp [treatment] at sk
          | _ => first | exact extras | simp [treatment] at sk
        have eq : ps = plan := by
          rcases sk with ht | ht <;> simpa [select,e,ht] using h
        subst plan
        simp only [allFields, big_cons, List.flatMap_cons, no, List.nil_append, ds, stakes]
        unfold Occurrence.stakes at *
        simp only [free, unit_left, and_self]
      · have ht : treatment t = .intact := by
          cases g : treatment t with
          | pure => exact False.elim (sk (.inl g))
          | data => exact False.elim (sk (.inr g))
          | intact => rfl
          | refuse => simp [select,e,g] at h
        have he : (i,t) :: ps = plan := by simpa [select,e,ht] using h
        subst plan
        unfold issued at ds stakes ⊢
        simp only [allFields, List.map_cons, big_cons, List.flatMap_cons, ds, stakes, and_self]

/-- Account against the original machine record. No occurrence list
appears on the input side of the accounting law. -/
structure Realizes (P : Program) (S : Setting) (D : Type) (t : Ty) (v : S.Vs.V) where
  fields : List Field
  actual : fieldsOf P t = some fields
  read : SlotValues S D
  wf : WellFormed P read 0 fields
  total : S.gst (S.Vs.ghost v) = big (allFields read 0 fields) Occurrence.stakes

theorem checked_fields {t : Ty} {m : Option String} {peer : Ty} {plan : List (Nat × Ty)}
    {fs : List Field} (actual : fieldsOf P t = some fs) (ok : record P m t peer = some plan) :
    (∀ f ∈ fs, checkedLeaf P f.2 = true) ∧ select 0 fs = some plan := by
  unfold record at ok
  cases t <;> try contradiction
  case named name args indices ev =>
    cases e : P.structs.find? (·.name == name) with
    | none => simp [e] at ok
    | some d =>
      simp [e, actual, List.all_eq_true] at ok
      exact ⟨fun f hf => ok.2.1 f.1 f.2 hf, ok.2.2⟩

theorem selected_record {t : Ty} {m : Option String} {peer : Ty} {plan : List (Nat × Ty)}
    {fs : List Field} (actual : fieldsOf P t = some fs) (ok : record P m t peer = some plan) :
    select 0 fs = some plan :=
  (checked_fields actual ok).2

theorem Realizes.keeps {t : Ty} {v : S.Vs.V} (r : Realizes P S D t v)
    {m : Option String} {peer : Ty} {plan : List (Nat × Ty)} (ok : record P m t peer = some plan) :
    S.gst (S.Vs.ghost v) = big (issued r.read plan) Occurrence.stakes ∧
    (allFields r.read 0 r.fields).flatMap Occurrence.duties =
      (issued r.read plan).flatMap Occurrence.duties := by
  rw [r.total]
  apply accounted r.read 0 r.fields r.wf
  exact selected_record r.actual ok

/-- Source and destination have different translations. They must
coincide at each issued position. This also keeps the ordering of
non-stake duties and permits arbitrary unrelated holdings in the frame. -/
theorem move {a b : Ty} {x y : S.Vs.V} (src : Realizes P S D a x) (dst : Realizes P S D b y)
    {m : Option String} {firstPeer secondPeer : Ty} {left right : List (Nat × Ty)}
    (ha : record P m a firstPeer = some left) (hb : record P m b secondPeer = some right)
    (same : issued src.read left = issued dst.read right) (mem : Mem S.Vs) (frame : Holding S.F)
    (inv : Inv S ⟨mem, join (S.gst (S.Vs.ghost x)) frame⟩) :
    Inv S ⟨mem, join (S.gst (S.Vs.ghost y)) frame⟩ ∧
    (allFields src.read 0 src.fields).flatMap Occurrence.duties =
      (allFields dst.read 0 dst.fields).flatMap Occurrence.duties := by
  obtain ⟨sa,da⟩ := src.keeps ha
  obtain ⟨sb,db⟩ := dst.keeps hb
  rw [sb, ← same, ← sa, da, db, same]
  exact ⟨inv,rfl⟩

end Proverb.CoreSpec.Kernel.Protection
