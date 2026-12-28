import Reference.Validity.LibraryLink
import Reference.Validity.LogicalUse

/-! Compare the nominal library lookup with the typed selection
judgments. Each already resolved component has its own dictionary ID.
The IDs can repeat, and include components never inspected at runtime. -/
namespace Reference.Validity.TupleLinks
open TupleCatalog LibraryBuild LibraryUse LibraryCode

variable {I X Y R B E : Type} {n : Nat}

-- spec: gen.std.tuple-impl
def query (key : Key) {A : Fin key.components → Type} (dict : Fin key.components → Nat)
    (entries : ∀ i, Option (A i)) : Query :=
  ⟨key,fun i => (entries i).map fun _ => (bound key,dict i)⟩

-- spec: gen.std.tuple-impl
theorem complete (key : Key) {A : Fin key.components → Type} (dict : Fin key.components → Nat)
    (entries : ∀ i, Option (A i)) :
    Meets (query key dict entries) ↔ ∀ i, entries i ≠ none := by
  apply forall_congr'
  intro i
  unfold query
  cases h : entries i <;> simp [h]

-- spec: gen.std.tuple-impl gen.std.equality
def equality : Equality.Grade → Runtime
  | .partialEq => .partialEq
  | .eq => .eq

-- spec: gen.std.tuple-impl gen.std.ordering
def order : OrderRelation.Grade → Runtime
  | .partialOrd => .partialOrd
  | .ord => .ord

-- spec: gen.std.tuple-impl gen.std.logical
def logical : LogicalLift.Level → Relation
  | .partialEquiv => .partialEquiv
  | .equiv => .equiv
  | .partialOrder => .partialOrder
  | .totalOrder => .totalOrder

variable (mode : Mode) (ordinary : Stage (Key × B) (Template I X Y R) E)
    (src : Source B) (lib : Library (Template I X Y R))
    (built : (LibraryBuild.stage ordinary).check src = .ok lib)
    {A D M : Fin n → Type} (parts : ∀ i, Structural.View (A i) (D i) (M i))
    (dict : Fin n → Nat)

include built

-- spec: gen.std.tuple-impl gen.compile
theorem applies (key : Key) {T : Fin key.components → Type} (ids : Fin key.components → Nat)
    (entries : ∀ i, Option (T i)) :
    (∃ out, LibraryLink.link mode (query key ids entries) lib = .ok out) ↔
      Listed key ∧ ∀ i, entries i ≠ none := by
  rw [LibraryLink.conditional _ _ _ ordinary src built,complete]
  rfl

-- spec: gen.std.tuple-impl gen.std.equality
theorem equality_agrees (g : Equality.Grade) (entries : ∀ i, EqualityEntry.Entry (parts i) g) :
    (∃ out, LibraryLink.link mode (query (.tuple n (equality g)) dict entries) lib = .ok out) ↔
      ∃ method, EqualityEntry.select g parts entries = .ok method := by
  rw [applies _ ordinary src lib built]
  simp only [EqualityEntry.selected]
  constructor
  · rintro ⟨within,all⟩
    exact ⟨⟨Equality.tuple_needs parts g (fun i =>
      ((entries i).get (Option.isSome_iff_ne_none.mpr (all i))).down)⟩,within,all⟩
  · exact fun ⟨_,h⟩ => h

-- spec: gen.std.tuple-impl gen.std.ordering
theorem order_agrees (g : OrderRelation.Grade) (entries : OrderEntry.Inputs g parts) :
    (∃ out, LibraryLink.link mode (query (.tuple n (order g)) dict entries) lib = .ok out) ↔
      ∃ method, OrderEntry.select g parts entries = .ok method := by
  rw [applies _ ordinary src lib built]
  simp only [OrderEntry.selected]
  constructor
  · rintro ⟨within,all⟩
    let ms := fun i => (entries i).get (Option.isSome_iff_ne_none.mpr (all i))
    exact ⟨_,within,ms,fun i => (Option.some_get _).symm,rfl⟩
  · rintro ⟨_,h,ms,present,_⟩
    exact ⟨h,fun i => by rw [present]; simp⟩

-- spec: gen.std.tuple-impl gen.std.logical
theorem logical_agrees (g : LogicalLift.Level) (fields : Fin n → LogicalLift.Model)
    (es : ∀ i, LogicalPlan.Plan (fields i) g) (key : Nat) (env : LogicalPlan.Env)
    (seen : env key = true) :
    (∃ out, LibraryLink.link mode (query (.model n (logical g)) dict
      (fun i => if LogicalPlan.visible env (es i).tree then some () else none)) lib = .ok out) ↔
      LogicalPlan.Available env (LogicalEntry.tuple fields es key).tree := by
  rw [applies _ ordinary src lib built,LogicalEntry.tuple_ready]
  simp [Listed,seen,← LogicalPlan.available]

-- spec: gen.std.tuple-impl gen.compile
theorem aggregate (method : Runtime) (shape : Container)
    (d : Fin (Key.aggregate shape method).components → Nat)
    (entries : Fin (Key.aggregate shape method).components → Option Nat) :
    (∃ out, LibraryLink.link mode (query (.aggregate shape method) d entries) lib = .ok out) ↔
      ∀ i, entries i ≠ none := by
  rw [applies _ ordinary src lib built]
  exact and_iff_right trivial

end Reference.Validity.TupleLinks
