import Reference.Validity.LogicalComparison

/-! Declaration obligations after member resolution. Verify each parent
entry even where one of its properties also follows from the new laws.
The logical carrier is unrestricted by any runtime representation. -/
namespace Reference.Validity.LogicalCarrier
open Reference.Validity.Equivalence EquivalenceLibrary ModelOrder OrderRelation

variable {A : Type} (r p : A → A → Prop)

-- spec: gen.std.logical gen.std.logical.laws gen.std.logical.refl
theorem parents :
    (Declared r .partialEquiv ↔ PartialLaws r) ∧
    (Declared r .equiv ↔ Declared r .partialEquiv ∧ ∀ a, r a a) := by
  refine ⟨declarations ..,?_⟩
  rw [declarations,declarations]
  exact ⟨fun law => ⟨law.toPartialLaws,law.refl⟩,fun h => ⟨h.1,h.2⟩⟩

-- spec: gen.std.logical
structure PartialInput where
  parent : Option (PLift (Declared r .partialEquiv))
  transitive : Body (∀ a b c, p a b → p b c → p a c)
  tie : Body (∀ a b, p a b ∧ p b a ↔ r a b)

-- spec: gen.std.logical
def admit (i : PartialInput r p) : Except Unit (PLift (Weak r p)) :=
  match i.parent,i.transitive,i.tie with
  | some h,.proved trans,.proved tie => .ok ⟨⟨((parents r).1.mp h.down),trans,tie⟩⟩
  | _,_,_ => .error ()

-- spec: gen.std.logical
def Ready (i : PartialInput r p) :=
  i.parent ≠ none ∧ Supplies i.transitive ∧ Supplies i.tie

-- spec: gen.std.logical
theorem admitted (i : PartialInput r p) (w : PLift (Weak r p)) :
    admit r p i = .ok w ↔ Ready r p i := by
  rcases i with ⟨par,t,e⟩
  cases par <;> cases t <;> cases e <;> cases w <;> simp [Ready,admit,body_verdict,Body.diagnostic]

-- spec: gen.std.logical
def partialStage : Stage (PartialInput r p) (PLift (Weak r p)) Unit :=
  Stage.ofDecision (admit r p) (fun i _ => Ready r p i) (admitted r p)

-- spec: gen.std.logical
theorem supplied {P : Prop} {b : Body P} : Supplies b → P
  | .proved term => term

-- spec: gen.std.logical
theorem partial_possible : (∃ i, Ready r p i) ↔ Weak r p := by
  constructor
  · rintro ⟨i,par,t,e⟩
    exact ⟨(parents r).1.mp (i.parent.get (Option.isSome_iff_ne_none.mpr par)).down,
      supplied t,supplied e⟩
  · intro h
    exact ⟨⟨some ⟨(parents r).1.mpr h.toPartialLaws⟩,.proved h.transitive,.proved h.tie⟩,
      by simp [Ready,body_verdict,Body.diagnostic]⟩

-- spec: gen.std.logical
structure TotalInput where
  equiv : Option (PLift (Declared r .equiv))
  order : Option (PLift (Weak r p))
  total : Body (∀ a b, p a b ∨ p b a)
  cases : Body (Cases p)

-- spec: gen.std.logical
def promote (i : TotalInput r p) : Except Unit (PLift (Total r p)) :=
  match i.equiv,i.order,i.total,i.cases with
  | some _,some w,.proved total,.proved dec => .ok ⟨extend w.down total dec⟩
  | _,_,_,_ => .error ()

-- spec: gen.std.logical
def Complete (i : TotalInput r p) :=
  i.equiv ≠ none ∧ i.order ≠ none ∧ Supplies i.total ∧ Supplies i.cases

-- spec: gen.std.logical
theorem promoted (i : TotalInput r p) (w : PLift (Total r p)) :
    promote r p i = .ok w ↔ Complete r p i := by
  rcases i with ⟨par,o,t,e⟩
  cases par <;> cases o <;> cases t <;> cases e <;> cases w <;>
    simp [Complete,promote,body_verdict,Body.diagnostic]

-- spec: gen.std.logical
def totalStage : Stage (TotalInput r p) (PLift (Total r p)) Unit :=
  Stage.ofDecision (promote r p) (fun i _ => Complete r p i) (promoted r p)

-- spec: gen.std.logical gen.std.logical.refl
theorem total_possible : (∃ i, Complete r p i) ↔ Total r p := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨_,o,t,d⟩ := h
    exact extend (i.order.get (Option.isSome_iff_ne_none.mpr o)).down (supplied t) (supplied d)
  · intro h
    exact ⟨⟨some ⟨(declarations ..).mpr h.toEquivLaws⟩,some ⟨inherited h⟩,
      .proved h.total,.proved h.le_decidable⟩,by simp [Complete,body_verdict,Body.diagnostic]⟩

-- spec: gen.std.logical gen.std.logical.refl
theorem pointwise (xs ys : List A) :
    Elements r xs ys ↔ xs.length = ys.length ∧
      ∀ i (hx : i < xs.length) (hy : i < ys.length), r xs[i] ys[i] := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact iff_of_true .nil ⟨rfl,fun _ h => nomatch h⟩
    | cons => exact iff_of_false (fun h => nomatch h) (fun h => nomatch h.1)
  | cons x xs ih =>
    cases ys with
    | nil => exact iff_of_false (fun h => nomatch h) (fun h => nomatch h.1)
    | cons y ys =>
      constructor
      · intro entries
        cases entries with
        | cons first tail =>
          obtain ⟨len,rest⟩ := (ih ys).mp tail
          refine ⟨congrArg Nat.succ len,?_⟩
          intro i hx hy
          cases i with
          | zero => exact first
          | succ i => exact rest i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
      · rintro ⟨len,h⟩
        exact .cons (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
          ((ih ys).mpr ⟨Nat.succ.inj len,fun i hx hy =>
            h (i+1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)⟩)

-- spec: gen.std.logical gen.trait.laws
theorem installed (base : Base r p) (body : Body (Cases p)) (out : PLift (Total r p)) :
    let e := (declarations r .equiv).mpr base.toEquivLaws
    let w : Weak r p := ⟨base.toPartialLaws,base.transitive,base.tie⟩
    promote r p ⟨some ⟨e⟩,some ⟨w⟩,.proved base.total,body⟩ = .ok out ↔
      OrderMember.install base body = .ok out := by
  intro e w
  rw [promoted,OrderMember.installs]
  simp [Complete,body_verdict,Body.diagnostic]

end Reference.Validity.LogicalCarrier
