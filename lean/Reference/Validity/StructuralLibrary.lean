import Reference.Validity.Structural

/-! Ordinary library implementations. Logical scalar models may be
larger than the snapshot type. Tuples compare by position. Array and
slice bounds are part of the snapshot, and a handle address is not. -/
namespace Reference.Validity.StructuralLibrary
open Reference.Validity.Equivalence EquivalenceLibrary Structural

variable {R S M : Type}

-- spec: types.class.structural
def scalar [DecidableEq S] (f : S → M) : View S S M :=
  ⟨id,f,Eq,fun a b => decide (a = b)⟩

-- spec: types.class.structural
theorem injective [DecidableEq S] (f : S → M) (inj : ∀ x y, f x = f y → x = y) :
    Law (scalar f) := by
  refine ⟨⟨(from_coincidence (fun _ _ => Iff.rfl)).toEquivLaws,?_⟩,inj⟩
  intro a b
  simp only [scalar, decide_eq_true_eq, id_eq]
  exact ⟨congrArg f, inj a b⟩

-- spec: types.class.structural
theorem primitive (width : Nat) :
    Law (scalar (fun n : Fin (2^width) => n.val)) ∧
    Law (scalar (fun n : {x : Int // -(2^(width-1) : Int) ≤ x ∧ x < 2^(width-1)} => n.val)) ∧
    Law (scalar (fun c : {n : Nat // n ≤ 0x10ffff ∧ (n < 0xd800 ∨ 0xdfff < n)} => c.val)) ∧
    Law (scalar (id : Bool → Bool)) ∧ Law (scalar (id : Unit → Unit)) :=
  ⟨injective _ (fun _ _ => Fin.ext), injective _ (fun _ _ => Subtype.ext),
   injective _ (fun _ _ => Subtype.ext), injective _ (fun _ _ h => h),
   injective _ (fun _ _ h => h)⟩

variable (v : View R S M)

-- spec: types.class.structural gen.std.equality
def sameList (f : R → R → Bool) : List R → List R → Bool
  | [], [] => true
  | a :: xs, b :: ys => f a b && sameList f xs ys
  | _, _ => false

-- spec: types.class.structural gen.std.equality
theorem components (ok : Agrees v) (xs ys : List R) :
    sameList v.eq xs ys = true ↔
      Elements v.rel ((xs.map v.snap).map v.model) ((ys.map v.snap).map v.model) := by
  induction xs generalizing ys with
  | nil =>
    cases ys
    · exact iff_of_true rfl .nil
    · exact iff_of_false (by simp [sameList]) (fun h => nomatch h)
  | cons x xs ih =>
    cases ys with
    | nil => exact iff_of_false (by simp [sameList]) (fun h => nomatch h)
    | cons y ys =>
      simp only [sameList, Bool.and_eq_true, ok x y, ih, List.map_cons]
      constructor
      · exact fun h => .cons h.1 h.2
      · intro h; cases h with | cons a b => exact ⟨a,b⟩

-- spec: types.class.structural gen.std.equality
theorem length (eq : R → R → Bool) (xs ys : List R)
    (h : sameList eq xs ys = true) : xs.length = ys.length := by
  induction xs generalizing ys <;> cases ys <;> simp_all [sameList]
  grind

-- spec: types.class.structural
theorem lists_identical (law : Law v) (xs ys : List S)
    (h : Elements v.rel (xs.map v.model) (ys.map v.model)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases h; rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      cases h with
      | cons xy rest => rw [law.identical x y xy, ih ys rest]

-- spec: types.class.structural gen.std.equality
def sequence (bound : Nat → Prop) :
    View {xs : List R // bound xs.length} {xs : List S // bound xs.length} (List M) :=
  ⟨fun xs => ⟨xs.val.map v.snap,by simpa using xs.property⟩,
   fun xs => xs.val.map v.model, Elements v.rel,fun xs ys => sameList v.eq xs.val ys.val⟩

-- spec: types.class.structural gen.std.equality
theorem sequence_parent (parent : Parent v) (bound : Nat → Prop) : Parent (sequence v bound) :=
  ⟨elements_equiv parent.relation,fun a b => components v parent.contract a.val b.val⟩

-- spec: types.class.structural
theorem sequence_law (law : Law v) (bound : Nat → Prop) : Law (sequence v bound) :=
  ⟨sequence_parent v law.toParent bound,fun _ _ h => Subtype.ext (lists_identical v law _ _ h)⟩

-- spec: types.class.structural
theorem sequences (law : Law v) (width n : Nat) :
    Law (sequence v (· = n)) ∧ Law (sequence v (· < 2^width)) ∧
    Law (sequence (scalar (fun x : Fin 256 => x.val)) (· < 2^width)) :=
  ⟨sequence_law v law _, sequence_law v law _,
    sequence_law _ (injective _ (fun _ _ => Fin.ext)) _⟩

-- spec: types.class.structural types.static
structure Handle (R : Type) where
  address : Nat
  value : R

-- spec: types.class.structural types.static
def handle : View (Handle R) S M :=
  ⟨fun x => v.snap x.value, v.model,v.rel,fun a b => v.eq a.value b.value⟩

-- spec: types.class.structural types.static
theorem by_value (law : Law v) (a b : Handle R) :
    Law (handle v) ∧ ((handle v).eq a b = true ↔ v.snap a.value = v.snap b.value) :=
  ⟨⟨⟨law.relation, fun x y => law.contract x.value y.value⟩,law.identical⟩,
    comparison v law a.value b.value⟩

-- spec: types.class.structural types.static
theorem address_irrelevant (x : R) (a b : Nat) :
    (handle v).snap ⟨a,x⟩ = (handle v).snap ⟨b,x⟩ ∧
    (handle v).model ((handle v).snap ⟨a,x⟩) = v.model (v.snap x) := ⟨rfl,rfl⟩

/-- Evidence for array, slice and handle implementations comes from
the element type even when the particular value has no elements. -/
-- spec: types.class.structural
def liftEntry {P Q : Prop} (make : P → Q) : Option (PLift P) → Except Unit (PLift Q)
  | none => .error ()
  | some h => .ok ⟨make h.down⟩

-- spec: types.class.structural
theorem lifted {P Q : Prop} (make : P → Q) (entry : Option (PLift P)) (out : PLift Q) :
    liftEntry make entry = .ok out ↔ entry ≠ none := by
  cases entry <;> cases out <;> simp [liftEntry]

-- spec: types.class.structural
def unaryStage {P Q : Prop} (make : P → Q) : Stage (Option (PLift P)) (PLift Q) Unit :=
  Stage.ofDecision (liftEntry make) (fun entry _ => entry ≠ none) (lifted make)

-- spec: types.class.structural
theorem sequence_entry (entry : Option (PLift (Law v))) (bound : Nat → Prop)
    (out : PLift (Law (sequence v bound))) :
    (unaryStage (fun h => sequence_law v h bound)).check entry = .ok out ↔
      entry ≠ none :=
  Stage.accepts ..

-- spec: types.class.structural types.static
theorem handle_entry (entry : Option (PLift (Law v))) (out : PLift (Law (handle v))) :
    (unaryStage (fun h : Law v => show Law (handle v) from
      ⟨⟨h.relation,fun x y => h.contract x.value y.value⟩,h.identical⟩)).check entry =
        .ok out ↔ entry ≠ none :=
  Stage.accepts ..

variable {n : Nat} {X Y Z : Fin n → Type} (parts : ∀ i, View (X i) (Y i) (Z i))

-- spec: types.class.structural gen.std.equality gen.std.tuple-impl
def product : View ((i : Fin n) → X i) ((i : Fin n) → Y i) ((i : Fin n) → Z i) :=
  ⟨fun x i => (parts i).snap (x i), fun y i => (parts i).model (y i),
   fun a b => ∀ i, (parts i).rel (a i) (b i),
   fun a b => (List.finRange n).all (fun i => (parts i).eq (a i) (b i))⟩

-- spec: types.class.structural gen.std.equality gen.std.tuple-impl
theorem fieldwise (ok : ∀ i, Agrees (parts i)) : Agrees (product parts) := by
  intro a b
  simp [product, List.all_eq_true, fun i => ok i (a i) (b i)]

-- spec: types.class.structural gen.std.equality gen.std.tuple-impl
theorem product_parent (law : ∀ i, Parent (parts i)) : Parent (product parts) where
  contract := fieldwise parts (fun i => (law i).contract)
  relation := ⟨⟨fun _ _ h i => (law i).relation.symm _ _ (h i),
    fun _ _ _ h k i => (law i).relation.trans _ _ _ (h i) (k i)⟩,
    fun _ i => (law i).relation.refl _⟩

-- spec: types.class.structural gen.std.tuple-impl
theorem tuple_law (law : ∀ i, Law (parts i)) : Law (product parts) :=
  ⟨product_parent parts (fun i => (law i).toParent),
    fun _ _ h => funext (fun i => (law i).identical _ _ (h i))⟩

/-- Mathematical validity for a larger product cannot install an
implementation where the library has no tuple head. -/
-- spec: types.class.structural gen.std.tuple-impl
def tupleEntry (entries : ∀ i, Option (PLift (Law (parts i)))) :
    Except Unit (PLift (Law (product parts))) :=
  if h : n ≤ 12 ∧ ∀ i, (entries i).isSome = true then
    .ok ⟨tuple_law parts (fun i => ((entries i).get (h.2 i)).down)⟩
  else .error ()

-- spec: types.class.structural gen.std.tuple-impl
theorem tuple_iff (entries : ∀ i, Option (PLift (Law (parts i))))
    (out : PLift (Law (product parts))) :
    tupleEntry parts entries = .ok out ↔ n ≤ 12 ∧ ∀ i, entries i ≠ none := by
  simp only [tupleEntry, Option.isSome_iff_ne_none]
  split
  · rename_i yes; exact iff_of_true (by cases out; rfl) yes
  · simp_all

-- spec: types.class.structural gen.std.tuple-impl
def tupleStage : Stage ((i : Fin n) → Option (PLift (Law (parts i))))
    (PLift (Law (product parts))) Unit :=
  Stage.ofDecision (tupleEntry parts) (fun es _ => n ≤ 12 ∧ ∀ i, es i ≠ none) (tuple_iff parts)

-- spec: types.class.structural gen.std.tuple-impl
theorem too_wide (entries : ∀ i, Option (PLift (Law (parts i)))) (large : 12 < n) :
    tupleEntry parts entries = .error () := by simp [tupleEntry,Nat.not_le_of_lt large]

end Reference.Validity.StructuralLibrary
