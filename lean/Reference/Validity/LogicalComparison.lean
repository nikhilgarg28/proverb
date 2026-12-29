import Reference.Validity.OrderRelation

/-! Resolved logical operands. Retain the head of each proposition:
even when two propositions have the same truth value, their uses as
an equation and as an application of a relation remain distinct. -/
namespace Reference.Validity.LogicalComparison
open Reference.Validity.Equivalence OrderRelation

variable {A : Type} {r p : A → A → Prop}

-- spec: logic.eq.equiv gen.std.logical
inductive Evidence (r p : A → A → Prop) where
  | absent
  | equivalence (laws : PartialLaws r)
  | order (laws : Weak r p)

-- spec: logic.eq.equiv gen.std.logical
def Evidence.equality : Evidence r p → Option (PLift (PartialLaws r))
  | .absent => none
  | .equivalence h => some ⟨h⟩
  | .order h => some ⟨h.toPartialLaws⟩

-- spec: logic.eq.equiv gen.std.logical
def Evidence.ordering : Evidence r p → Option (PLift (Weak r p))
  | .order h => some ⟨h⟩
  | _ => none

-- spec: logic.eq.equiv logic.eq
inductive Op where
  | same | distinct | equiv | different | lt | le | gt | ge

-- spec: logic.eq.equiv logic.eq gen.std.logical
inductive Term (A : Type) where
  | identity (x y : A)
  | related (rel : A → A → Prop) (x y : A)
  | before (le : A → A → Prop) (x y : A)
  | neg (t : Term A)
  | both (t u : Term A)
  | iff (l r : Prop)

-- spec: logic.eq.equiv logic.eq gen.std.logical
def holds : Term A → Prop
  | .identity x y => x = y
  | .related r x y => r x y
  | .before p x y => p x y
  | .neg t => ¬ holds t
  | .both t u => holds t ∧ holds u
  | .iff l r => (l ↔ r)

-- spec: logic.eq.equiv gen.std.logical
inductive Missing where
  | partialEquiv | partialOrder

variable (e : Evidence r p) (x y : A)

-- spec: logic.eq.equiv gen.std.logical logic.eq
def resolve (op : Op) : Except Missing (Term A) :=
  match op with
  | .same => .ok (.identity x y)
  | .distinct => .ok (.neg (.identity x y))
  | .equiv | .different =>
    if e.equality.isSome then .ok (match op with
      | .equiv => .related r x y
      | _ => .neg (.related r x y))
    else .error .partialEquiv
  | .lt | .le | .gt | .ge =>
    if e.ordering.isSome then .ok (match op with
      | .lt => .both (.before p x y) (.neg (.related r x y))
      | .gt => .both (.before p y x) (.neg (.related r y x))
      | .le => .before p x y
      | _ => .before p y x)
    else .error .partialOrder

-- spec: logic.eq.equiv gen.std.logical logic.eq
def Valid (op : Op) (out : Term A) : Prop :=
  match op with
  | .same => out = .identity x y
  | .distinct => out = .neg (.identity x y)
  | .equiv => e.equality ≠ none ∧ out = .related r x y
  | .different => e.equality ≠ none ∧ out = .neg (.related r x y)
  | .lt => e.ordering ≠ none ∧ out = .both (.before p x y) (.neg (.related r x y))
  | .le => e.ordering ≠ none ∧ out = .before p x y
  | .gt => e.ordering ≠ none ∧ out = .both (.before p y x) (.neg (.related r y x))
  | .ge => e.ordering ≠ none ∧ out = .before p y x

-- spec: logic.eq.equiv gen.std.logical
def Rejected (op : Op) (fault : Missing) : Prop :=
  (fault = .partialEquiv ∧ (op = .equiv ∨ op = .different) ∧ e.equality = none) ∨
  (fault = .partialOrder ∧ (op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) ∧ e.ordering = none)

-- spec: logic.eq.equiv gen.std.logical logic.eq
theorem resolves (op : Op) (out : Term A) : resolve e x y op = .ok out ↔ Valid e x y op out := by
  cases e <;> cases op <;> simp [resolve,Valid,Evidence.equality,Evidence.ordering,eq_comm]

-- spec: logic.eq.equiv gen.std.logical
theorem rejects (op : Op) (fault : Missing) : resolve e x y op = .error fault ↔ Rejected e op fault := by
  cases e <;> cases op <;> simp [resolve,Rejected,Evidence.equality,Evidence.ordering,eq_comm]

-- spec: logic.eq.equiv logic.eq gen.std.logical
def stage : Stage Op (Term A) Missing :=
  ⟨Valid e x y,Rejected e,resolve e x y,resolves e x y,rejects e x y⟩

-- spec: logic.eq.equiv logic.eq
theorem identity (op : Op) (a b : A) :
    resolve e x y op = .ok (.identity a b) ↔ op = .same ∧ a = x ∧ b = y := by
  rw [resolves]
  cases op <;> simp [Valid]

-- spec: logic.eq.equiv gen.std.logical
theorem meaning (law : Weak r p) :
    let e := Evidence.order law
    ∀ op t, resolve e x y op = .ok t → (holds t ↔ match op with
      | .same => x = y
      | .distinct => x ≠ y
      | .equiv => r x y
      | .different => ¬ r x y
      | .lt => p x y ∧ ¬ r x y
      | .le => p x y
      | .gt => p y x ∧ ¬ r x y
      | .ge => p y x) := by
  intro ev op t ok
  cases op <;> simp [ev,resolve,Evidence.equality,Evidence.ordering] at ok <;> subst t <;>
    simp [holds]
  exact fun _ => not_congr ⟨law.symm y x,law.symm x y⟩

-- spec: logic.eq.equiv gen.std.logical
theorem selected (h : PartialLaws r) :
    resolve (.equivalence (p := p) h) x y .equiv = .ok (.related r x y) ∧
    resolve (.equivalence (p := p) h) x y .different = .ok (.neg (.related r x y)) ∧
    (holds (.related r x y) ↔ r x y) ∧
    (holds (.neg (.related r x y)) ↔ ¬ r x y) :=
  ⟨rfl,rfl,Iff.rfl,Iff.rfl⟩

-- spec: logic.eq.equiv logic.eq logic.eq.replace
def asEquation : Term A → Except Unit (A × A)
  | .identity a b => .ok (a,b)
  | _ => .error ()

-- spec: logic.eq.equiv logic.eq logic.eq.replace
theorem equations (t : Term A) (ab : A × A) :
    asEquation t = .ok ab ↔ t = .identity ab.1 ab.2 := by
  cases ab
  cases t <;> simp [asEquation]

-- spec: logic.eq.equiv logic.eq logic.eq.replace
def equationStage (A : Type) : Stage (Term A) (A × A) Unit :=
  Stage.ofDecision asEquation (fun t ab => t = .identity ab.1 ab.2) equations

-- spec: logic.eq.equiv logic.eq logic.eq.replace
theorem replacement (op : Op) (ab : A × A) :
    ((stage e x y).thenDo (equationStage A)).check op = .ok ab ↔
      op = .same ∧ ab = (x,y) := by
  rw [Stage.accepts]
  change (∃ t, Valid e x y op t ∧ t = .identity ab.1 ab.2) ↔ _
  simp [← resolves,identity,Prod.ext_iff]

-- spec: logic.eq.equiv logic.eq logic.eq.replace
theorem transport {t : Term A} {a b : A} (eq : asEquation t = .ok (a,b))
    (fact : holds t) (predicate : A → Prop) (ha : predicate a) : predicate b := by
  rw [(equations ..).mp eq] at fact
  exact (show a = b from fact) ▸ ha

-- spec: logic.eq.equiv gen.std.exact-equiv
theorem boundary (law : EquivLaws r) :
    (∀ a b, r a b → ∀ q : A → Prop, q a → q b) ↔ ExactLaws r := by
  refine ⟨fun subst => ⟨law,fun a b h => subst a b h (a = ·) rfl⟩,?_⟩
  intro h a b rel q yes
  exact replace_in_fact h q rel yes

-- spec: logic.eq logic.eq.equiv
theorem fixed :
    resolve e x y .same = .ok (.identity x y) ∧ (holds (.identity x y) ↔ x = y) :=
  ⟨rfl,Iff.rfl⟩

-- spec: logic.eq logic.eq.replace
theorem biconditional (l r : Prop) :
    asEquation (A := A) (.iff l r) = .error () ∧
    (holds (A := A) (.iff l r) ↔ (l → r) ∧ (r → l)) :=
  ⟨rfl,⟨fun h => ⟨Iff.mp h,Iff.mpr h⟩,fun h => Iff.intro h.1 h.2⟩⟩

-- spec: logic.eq logic.eq.replace
theorem transport_type {t : Term A} {a b : A} (eq : asEquation t = .ok (a,b))
    (fact : holds t) (family : A → Sort u) (value : family a) :
    ∃ out : family b, HEq value out := by
  rw [(equations ..).mp eq] at fact
  have same : a = b := fact
  cases same
  exact ⟨value,HEq.rfl⟩

end Reference.Validity.LogicalComparison
