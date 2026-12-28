import Reference.Validity.LogicalUse
import Reference.Validity.LawTotalOrder

/-! Interpret the relational laws as signatures of logical proof
members. The carrier and predicates are the same as those selected for
logical expressions. RFC 0060 puts PartialOrder under TotalOrder. -/
namespace Reference.Validity.LogicalMembers
open LogicalLift LogicalPlan LawTotalOrder LawMeaning

variable (m : Model)

-- spec: gen.std.logical gen.std.logical.laws
def partialMembers :=
  Proves typed id (value fun x => value fun y =>
    premise (m.rel x y) (.conclusion (m.rel y x))) ∧
  Proves typed id (trans m.rel)

-- spec: gen.std.logical gen.std.logical.refl
def equivMembers :=
  partialMembers m ∧ Proves typed id (value fun x => .conclusion (m.rel x x))

-- spec: gen.std.logical
def orderMembers :=
  partialMembers m ∧ Proves typed id (trans m.le) ∧
    Proves typed id (value fun x => value fun y =>
      .conclusion (m.le x y ∧ m.le y x ↔ m.rel x y))

-- spec: gen.std.logical gen.trait.laws
def requirements : Level → Prop
  | .partialEquiv => partialMembers m
  | .equiv => equivMembers m
  | .partialOrder => orderMembers m
  | .totalOrder => equivMembers m ∧ orderMembers m ∧ Members m.rel m.le

-- spec: gen.std.logical gen.std.logical.laws gen.trait.laws
theorem partial_iff : partialMembers m ↔ Laws m .partialEquiv := by
  simp only [partialMembers,all_values,implies,transitive]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.symm,h.trans⟩⟩

-- spec: gen.std.logical gen.std.logical.refl gen.trait.laws
theorem equiv_iff : equivMembers m ↔ Laws m .equiv := by
  simp only [equivMembers,partial_iff,all_values]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.toPartialLaws,h.refl⟩⟩

-- spec: gen.std.logical gen.trait.laws
theorem order_iff : orderMembers m ↔ Laws m .partialOrder := by
  simp only [orderMembers,partial_iff,all_values,transitive]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.toPartialLaws,h.transitive,h.tie⟩⟩

-- spec: gen.std.logical gen.trait.laws
theorem characterized (g : Level) : requirements m g ↔ Laws m g := by
  cases g with
  | partialEquiv => exact partial_iff m
  | equiv => exact equiv_iff m
  | partialOrder => exact order_iff m
  | totalOrder =>
    constructor
    · rintro ⟨e,_,laws⟩
      exact (full_order _ _ ((equiv_iff m).mp e)).mp laws
    · intro t
      exact ⟨(equiv_iff m).mpr t.toEquivLaws,(order_iff m).mpr (OrderRelation.inherited t),
        order _ _ t⟩

-- spec: gen.std.logical gen.trait.laws
theorem admitted (g : Level) (p : Plan m g) (env : Env) (e : Entry m g)
    (ok : lookup p env = .ok e) :
    Available env e.tree ∧ requirements m g := by
  obtain ⟨h,same⟩ := (found ..).mp ok
  exact ⟨same.symm ▸ h,(characterized ..).mpr e.laws⟩

-- spec: gen.std.logical
theorem compare_cases (p : Plan m .totalOrder) (env : Env) (e : Entry m .totalOrder)
    (ok : lookup p env = .ok e) (x y : m.ty) :
    m.le x y ∨ ¬ m.le x y :=
  cases_required _ _ (admitted m _ p env e ok).2.2.2 x y

-- spec: gen.std.logical gen.trait.laws
theorem possible :
    (∃ i, LogicalCarrier.Complete m.rel m.le i) ↔ requirements m .totalOrder :=
  (LogicalCarrier.total_possible ..).trans (characterized m .totalOrder).symm

end Reference.Validity.LogicalMembers
