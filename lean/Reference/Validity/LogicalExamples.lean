import Reference.Validity.LogicalMembers

/-! Visibility and comparison, including non-discrete and partial
relations. The user-defined key compares one projection. Aggregates
must preserve that relation rather than silently compare every bit. -/
namespace Reference.Validity.LogicalExamples
open LogicalLift LogicalPlan LogicalEntry LogicalComparison

-- spec: gen.std.logical
def scope : Env := fun _ => true

-- spec: gen.std.logical logic.eq.equiv
def key : Model := ⟨Nat × Bool,fun a b => a.1 = b.1,fun a b => a.1 ≤ b.1⟩

-- spec: gen.std.logical logic.eq.equiv
def byKey (g : Level) : Plan key g :=
  unary 1 (supplied 0 (primitive .natural g))
    (via (a := key) Prod.fst (fun _ _ => Iff.rfl) rfl)

-- spec: gen.std.logical
def nested : Plan (sequence (optional key)) .totalOrder :=
  seq 3 (LogicalEntry.option 2 (byKey .totalOrder))

-- spec: gen.std.logical
theorem installed (env : Env) :
    Available env nested.tree ↔ env 3 = true ∧ env 2 = true ∧ env 1 = true ∧ env 0 = true := by
  unfold nested seq LogicalEntry.option byKey
  rw [unary_ready,unary_ready,unary_ready]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h => by cases h with | here seen _ => exact seen,
    fun h => .here h (fun i => Fin.elim0 i)⟩

-- spec: gen.std.logical logic.eq.equiv
theorem distinct :
    let x := [some (7,true)]
    let y := [some (7,false)]
    let use := (LogicalUse.stage nested x y).check
    (∃ t, use (scope,.equiv) = .ok t ∧ holds t) ∧
      (∃ u, use (scope,.same) = .ok u ∧ ¬ holds u) := by
  intro x y use
  refine ⟨⟨_,rfl,?_⟩,⟨_,rfl,?_⟩⟩
  · exact EquivalenceLibrary.Elements.cons rfl .nil
  · change ¬ x = y
    simp [x,y]

-- spec: gen.std.logical
theorem hidden :
    let env : Env := fun k => decide (k ≠ 1)
    (LogicalUse.stage nested [] []).check (env,.equiv) = .error .partialEquiv ∧
    (LogicalUse.stage nested [] []).check (env,.same) = .ok (.identity [] []) :=
  ⟨rfl,rfl⟩

-- spec: gen.std.logical
def apart : Model := ⟨Unit,fun _ _ => False,fun _ _ => False⟩

-- spec: gen.std.logical
theorem apart_laws : Laws apart .partialOrder :=
  ⟨⟨fun _ _ h => h,fun _ _ _ h _ => h⟩,fun _ _ _ h _ => h,
    fun _ _ => ⟨And.left,fun h => ⟨h,h⟩⟩⟩

-- spec: gen.std.logical
theorem partial_sequence :
    Laws (sequence apart) .partialOrder ∧ ¬ Laws (sequence apart) .equiv ∧
    ¬ Laws (sequence apart) .totalOrder := by
  have no : ¬ Laws (sequence apart) .equiv := by
    intro h
    cases h.refl [()] with | cons rel _ => exact rel
  exact ⟨sequence_laws apart_laws,no,fun h => no h.toEquivLaws⟩

-- spec: gen.std.logical
theorem right_required (env : Env) :
    let p := result 4 (byKey .equiv) (missing key .equiv)
    (LogicalUse.stage p (.inl (1,true)) (.inl (1,true))).check (env,.equiv) =
      .error .partialEquiv := by
  intro p
  apply (LogicalUse.absent ..).mpr
  exact .child (n := 2) 1 .missing

-- spec: gen.std.logical
theorem tuple_boundary :
    let fields := fun _ : Fin 13 => key
    let entries := fun _ : Fin 13 => byKey .totalOrder
    Laws (product fields) .totalOrder ∧ lookup (tuple fields entries 5) scope = .error () :=
  ⟨product_laws _ (fun _ => (byKey .totalOrder).establish (.here rfl
    (fun _ => .here rfl (fun i => Fin.elim0 i)))),wide _ _ _ _ (by decide)⟩

end Reference.Validity.LogicalExamples
