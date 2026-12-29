import Reference.Validity.LogicalEntry

/-! The selected entry supplies its parent operations. Identity works
even when no entry is in scope. The accepted term is independent of the
path through the hierarchy. -/
namespace Reference.Validity.LogicalUse
open LogicalLift LogicalPlan LogicalComparison

variable {m : Model} {g : Level}

-- spec: gen.std.logical logic.eq.equiv
def evidence : {g : Level} → Except Unit (Entry m g) → Evidence m.rel m.le
  | _, .error _ => .absent
  | .partialEquiv, .ok e => .equivalence e.laws
  | .equiv, .ok e => .equivalence e.laws.toPartialLaws
  | .partialOrder, .ok e => .order e.laws
  | .totalOrder, .ok e => .order (OrderRelation.inherited e.laws)

variable (p : Plan m g) (x y : m.ty)

-- spec: gen.std.logical logic.eq.equiv
def stage : Stage (Env × Op) (Term m.ty) Missing where
  check q := resolve (evidence (lookup p q.1)) x y q.2
  valid q := Valid (evidence (lookup p q.1)) x y q.2
  rejects q := Rejected (evidence (lookup p q.1)) q.2
  accepts _ _ := resolves ..
  errors _ _ := rejects ..

-- spec: gen.std.logical logic.eq.equiv
def canonical (m : Model) (x y : m.ty) : Op → Term m.ty
  | .same => .identity x y
  | .distinct => .neg (.identity x y)
  | .equiv => .related m.rel x y
  | .different => .neg (.related m.rel x y)
  | .lt => .both (.before m.le x y) (.neg (.related m.rel x y))
  | .le => .before m.le x y
  | .gt => .both (.before m.le y x) (.neg (.related m.rel y x))
  | .ge => .before m.le y x

variable (env : Env)

-- spec: gen.std.logical logic.eq.equiv
theorem exact_term (op : Op) (t : Term m.ty)
    (yes : (stage p x y).check (env,op) = .ok t) : t = canonical m x y op := by
  rw [Stage.accepts] at yes
  change Valid _ _ _ _ _ at yes
  cases op <;> simp only [Valid,canonical] at * <;> first | exact yes | exact yes.2

-- spec: gen.std.logical logic.eq.equiv
theorem coherent {g' : Level} (q : Plan m g') (other : Env) (op : Op) (t u : Term m.ty)
    (a : (stage p x y).check (env,op) = .ok t)
    (b : (stage q x y).check (other,op) = .ok u) : t = u :=
  (exact_term p x y env op t a).trans (exact_term q x y other op u b).symm

-- spec: gen.std.logical logic.eq.equiv
theorem equality (t : Term m.ty) :
    (stage p x y).check (env,.equiv) = .ok t ↔
      Available env p.tree ∧ t = .related m.rel x y := by
  rw [Stage.accepts,← available]
  change Valid (evidence (lookup p env)) x y .equiv t ↔ _
  unfold lookup
  split
  · rename_i yes
    cases g <;> simp [yes,Valid,evidence,Evidence.equality,eq_comm]
  · rename_i no
    cases g <;> simp [no,Valid,evidence,Evidence.equality]

-- spec: gen.std.logical logic.eq.equiv
theorem absent :
    (stage p x y).check (env,.equiv) = .error .partialEquiv ↔ Blocked env p.tree := by
  rw [Stage.errors,← denied env p ()]
  change Rejected (evidence (lookup p env)) .equiv .partialEquiv ↔ _
  cases lookup p env with
  | error e => cases e; cases g <;> simp [Rejected,evidence,Evidence.equality]
  | ok e => cases g <;> simp [Rejected,evidence,Evidence.equality]

-- spec: gen.std.logical logic.eq.equiv
theorem identity : (stage p x y).check (env,.same) = .ok (.identity x y) := rfl

-- spec: gen.std.logical logic.eq.equiv
theorem before (t : Term m.ty) :
    (stage p x y).check (env,.le) = .ok t ↔
      (g = .partialOrder ∨ g = .totalOrder) ∧ Available env p.tree ∧ t = .before m.le x y := by
  rw [Stage.accepts,← available]
  change Valid (evidence (lookup p env)) x y .le t ↔ _
  unfold lookup
  split
  · rename_i yes
    cases g <;> simp [yes,Valid,evidence,Evidence.ordering,eq_comm]
  · rename_i no
    cases g <;> simp [no,Valid,evidence,Evidence.ordering]

-- spec: gen.std.logical logic.eq.equiv
theorem seq (k : Nat) (xs ys : List m.ty) :
    (∃ t, (stage (LogicalEntry.seq k p) xs ys).check (env,.equiv) = .ok t ∧ holds t) ↔
      (env k = true ∧ Available env p.tree) ∧ xs.length = ys.length ∧
      ∀ i (hx : i < xs.length) (hy : i < ys.length), m.rel xs[i] ys[i] := by
  rw [← LogicalCarrier.pointwise]
  constructor
  · rintro ⟨t,ok,h⟩
    obtain ⟨seen,rfl⟩ := (equality ..).mp ok
    exact ⟨(LogicalEntry.unary_ready ..).mp seen,h⟩
  · rintro ⟨seen,h⟩
    exact ⟨_,(equality ..).mpr ⟨(LogicalEntry.unary_ready ..).mpr seen,rfl⟩,h⟩

-- spec: gen.std.logical gen.std.tuple-impl logic.eq.equiv
theorem wide {n : Nat} (fields : Fin n → Model) (parts : ∀ i, Plan (fields i) g)
    (key : Nat) (a b : (product fields).ty) (h : 12 < n) :
    let check := (stage (LogicalEntry.tuple fields parts key) a b).check
    check (env,.equiv) = .error .partialEquiv ∧ check (env,.same) = .ok (.identity a b) :=
  ⟨(absent ..).mpr ((denied ..).mp (LogicalEntry.wide fields parts env key h)),rfl⟩

end Reference.Validity.LogicalUse
