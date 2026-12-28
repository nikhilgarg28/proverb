import Reference.Validity.LogicalCarrier
import Reference.Validity.OrderEntry
import Reference.Validity.LogicalScalar

/-! The four levels of the logical hierarchy after RFC 0060. A model
records operations independently of the proofs justifying their use.
All laws quantify over the full carrier. Availability is checked later. -/
namespace Reference.Validity.LogicalLift
open Reference.Validity.Equivalence EquivalenceLibrary ModelOrder OrderRelation

-- spec: gen.std.logical
inductive Level where
  | partialEquiv | equiv | partialOrder | totalOrder

-- spec: gen.std.logical
structure Model where
  ty : Type
  rel : ty → ty → Prop
  le : ty → ty → Prop

-- spec: gen.std.logical
def Laws (m : Model) : Level → Prop
  | .partialEquiv => PartialLaws m.rel
  | .equiv => EquivLaws m.rel
  | .partialOrder => Weak m.rel m.le
  | .totalOrder => Total m.rel m.le

variable {m a b : Model} {g : Level}

-- spec: gen.std.logical
theorem base (h : Laws m g) : PartialLaws m.rel := by
  cases g with
  | partialEquiv => exact h
  | equiv | partialOrder | totalOrder => exact h.toPartialLaws

-- spec: gen.std.logical
theorem parents (m : Model) :
    Laws m .totalOrder ↔ Laws m .equiv ∧ Laws m .partialOrder ∧
      (∀ a b, m.le a b ∨ m.le b a) ∧ Cases m.le :=
  ⟨fun t => ⟨t.toEquivLaws,inherited t,t.total,t.le_decidable⟩,
    fun ⟨_,w,t,d⟩ => extend w t d⟩

-- spec: gen.std.logical
theorem from_total (h : Total m.rel m.le) (g : Level) : Laws m g := by
  cases g with
  | partialEquiv => exact h.toPartialLaws
  | equiv => exact h.toEquivLaws
  | partialOrder => exact inherited h
  | totalOrder => exact h

-- spec: gen.std.logical
def scalar (s : LogicalScalar.Scalar) : Model :=
  ⟨LogicalScalar.carrier s,Eq,LogicalScalar.le s⟩

-- spec: gen.std.logical
theorem primitive (s : LogicalScalar.Scalar) (g : Level) : Laws (scalar s) g :=
  from_total (LogicalScalar.laws s) g

-- spec: gen.std.logical
def sequence (m : Model) : Model :=
  ⟨List m.ty,Elements m.rel,SequenceOrder.le m.le⟩

-- spec: gen.std.logical gen.std.logical.laws
theorem sequence_partial (h : PartialLaws m.rel) : PartialLaws (sequence m).rel := by
  constructor
  · intro xs ys xy
    induction xy with
    | nil => exact .nil
    | cons ab _ ih => exact .cons (h.symm _ _ ab) ih
  · intro xs ys zs xy yz
    induction xy generalizing zs with
    | nil => exact yz
    | cons ab _ ih =>
      cases yz with
      | cons bc tail => exact .cons (h.trans _ _ _ ab bc) (ih _ tail)

-- spec: gen.std.logical
theorem sequence_weak (h : Weak m.rel m.le) :
    Weak (sequence m).rel (sequence m).le :=
  ⟨sequence_partial h.toPartialLaws,SequenceOrder.transitive h,SequenceOrder.tie h⟩

-- spec: gen.std.logical
theorem sequence_laws (h : Laws m g) : Laws (sequence m) g := by
  cases g with
  | partialEquiv => exact sequence_partial h
  | equiv => exact elements_equiv h
  | partialOrder => exact sequence_weak h
  | totalOrder =>
    exact extend (sequence_weak (inherited h)) (SequenceOrder.comparable h)
      (SequenceOrder.cases_le h.le_decidable)

-- spec: gen.std.logical
def either (a b : Model) : Model :=
  ⟨Sum a.ty b.ty,(result ⟨a.ty,a.rel⟩ ⟨b.ty,b.rel⟩).rel,VariantOrder.sumLe a.le b.le⟩

-- spec: gen.std.logical
theorem sum_partial (l : PartialLaws a.rel) (r : PartialLaws b.rel) :
    PartialLaws (either a b).rel := by
  constructor
  · intro x y
    cases x <;> cases y <;> simp [either,result]
    · exact l.symm _ _
    · exact r.symm _ _
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [either,result]
    · exact l.trans _ _ _
    · exact r.trans _ _ _

-- spec: gen.std.logical
theorem sum_laws (l : Laws a g) (r : Laws b g) : Laws (either a b) g := by
  cases g with
  | partialEquiv => exact sum_partial l r
  | equiv =>
    refine ⟨sum_partial l.toPartialLaws r.toPartialLaws,?_⟩
    rintro (x|y)
    · exact l.refl x
    · exact r.refl y
  | partialOrder => exact VariantOrder.sum_weak l r
  | totalOrder => exact VariantOrder.sum_total l r

-- spec: gen.std.logical
def optional (m : Model) : Model :=
  ⟨Option m.ty,(option ⟨m.ty,m.rel⟩).rel,VariantOrder.optionLe m.le⟩

-- spec: gen.std.logical
theorem via (f : a.ty → b.ty) (eq : ∀ x y, a.rel x y ↔ b.rel (f x) (f y))
    (ord : a.le = fun x y => b.le (f x) (f y)) (law : Laws b g) : Laws a g := by
  have h := base law
  have p : PartialLaws a.rel :=
    ⟨fun x y u => (eq ..).mpr (h.symm _ _ ((eq ..).mp u)),
     fun x y z u v => (eq ..).mpr (h.trans _ _ _ ((eq ..).mp u) ((eq ..).mp v))⟩
  cases g with
  | partialEquiv => exact p
  | equiv => exact ⟨p,fun x => (eq ..).mpr (law.refl _)⟩
  | partialOrder => unfold Laws; rw [ord]; exact pull_weak f law eq
  | totalOrder => unfold Laws; rw [ord]; exact TupleOrder.pull f law eq

-- spec: gen.std.logical
theorem option_laws (h : Laws m g) : Laws (optional m) g :=
  let unit : Model := ⟨Unit,fun _ _ => True,fun _ _ => True⟩
  via (b := either unit m) VariantOrder.tag VariantOrder.option_rel rfl
    (sum_laws (from_total VariantOrder.unitOrder g) h)

variable {n : Nat} (fields : Fin n → Model)

-- spec: gen.std.logical gen.std.tuple-impl
def product : Model :=
  ⟨(i : Fin n) → (fields i).ty,fun x y => ∀ i, (fields i).rel (x i) (y i),
    TupleOrder.order (fun i => (fields i).le)⟩

-- spec: gen.std.logical gen.std.tuple-impl
theorem product_laws (law : ∀ i, Laws (fields i) g) : Laws (product fields) g := by
  have part : PartialLaws (product fields).rel :=
    ⟨fun _ _ h i => (base (law i)).symm _ _ (h i),
      fun _ _ _ h k i => (base (law i)).trans _ _ _ (h i) (k i)⟩
  cases g with
  | partialEquiv => exact part
  | equiv => exact ⟨part,fun x i => (law i).refl (x i)⟩
  | partialOrder => exact product_weak (fun i => (fields i).rel) (fun i => (fields i).le) law
  | totalOrder => exact TupleOrder.all (fun i => (fields i).rel) (fun i => (fields i).le) law

end Reference.Validity.LogicalLift
