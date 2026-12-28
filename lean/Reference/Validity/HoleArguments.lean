import Reference.Validity.HoleEquation

/-! Last-resort congruence for two well-formed application spines.
Each row is an aligned argument position. Resolution supplies exactly
the earlier positions on which its type depends. Refuse the whole
step if a dependency changed, even if that row looks identical. -/
namespace Reference.Validity.HoleArguments
open EquationPattern EquationValue

-- spec: logic.eq.use logic.hole.goal
structure Row where
  key : Nat
  depends : List Nat
  left : Expr
  right : Expr

-- spec: logic.eq.use logic.hole.goal
def Independent (changed : List Nat) (r : Row) := ∀ i ∈ r.depends, i ∉ changed

-- spec: logic.eq.use logic.hole.goal
inductive Required : List Nat → List Row → List Expr → Prop where
  | done : Required changed [] []
  | equal : Independent changed r → r.left = r.right → Required changed rs qs →
      Required changed (r :: rs) qs
  | different : Independent changed r → r.left ≠ r.right → Required (r.key :: changed) rs qs →
      Required changed (r :: rs) (same r.left r.right :: qs)

-- spec: logic.eq.use logic.hole.goal
def scan (changed : List Nat) : List Row → Option (List Expr)
  | [] => some []
  | r :: rs =>
    if r.depends.any (fun i => changed.any (fun k => decide (k = i))) then none
    else if r.left = r.right then scan changed rs
    else (scan (r.key :: changed) rs).map (same r.left r.right :: ·)

-- spec: logic.eq.use logic.hole.goal
theorem aligned (changed : List Nat) (rs : List Row) (qs : List Expr) :
    scan changed rs = some qs ↔ Required changed rs qs := by
  have ready (xs : List Nat) (r : Row) :
      (r.depends.any fun i => xs.any (fun k => decide (k = i))) ≠ true ↔ Independent xs r := by
    constructor
    · intro h i mem dep
      exact h (List.any_eq_true.mpr ⟨i,mem,List.any_eq_true.mpr ⟨i,dep,decide_eq_true rfl⟩⟩)
    · intro h clash
      obtain ⟨i,mem,test⟩ := List.any_eq_true.mp clash
      obtain ⟨j,dep,eq⟩ := List.any_eq_true.mp test
      exact h i mem ((of_decide_eq_true eq : j = i) ▸ dep)
  constructor
  · induction rs generalizing changed qs with
    | nil => intro h; cases Option.some.inj h; exact .done
    | cons r rs ih =>
      rw [scan]
      split
      · intro h; contradiction
      · next free =>
        split
        · next eq => exact fun h => .equal ((ready ..).mp free) eq (ih _ _ h)
        · next ne =>
          intro h
          obtain ⟨tail,yes,rfl⟩ := Option.map_eq_some_iff.mp h
          exact .different ((ready ..).mp free) ne (ih _ _ yes)
  · intro h
    induction h with
    | done => rfl
    | equal free eq _ ih =>
      rw [scan,ite_eq_right ((ready ..).mpr free),ite_eq_left eq,ih]
    | different free ne _ ih =>
      rw [scan,ite_eq_right ((ready ..).mpr free),ite_eq_right ne,ih]; rfl

-- spec: logic.eq.use logic.hole.goal
structure Request where
  earlierSuccess : Bool
  lhs : Expr
  rhs : Expr
  args : List Row

-- spec: logic.eq.use logic.hole.goal
def offer (r : Request) : Option (List Expr) :=
  if r.earlierSuccess || decide (r.lhs ≠ r.rhs) then none else scan [] r.args

-- spec: logic.eq.use logic.hole.goal
def Plan (r : Request) (qs : List Expr) :=
  r.earlierSuccess = false ∧ r.lhs = r.rhs ∧ Required [] r.args qs

-- spec: logic.eq.use logic.hole.goal
theorem offered (r : Request) (qs : List Expr) : offer r = some qs ↔ Plan r qs := by
  rw [offer,Plan,← aligned]
  by_cases eq : r.lhs = r.rhs <;> cases r.earlierSuccess <;> simp [eq]

-- spec: logic.eq.use logic.hole.goal
theorem skipped (r : Request) : offer r = none ↔ ¬ ∃ qs, Plan r qs := by
  simp only [← offered]
  cases offer r <;> simp

-- spec: logic.eq.use logic.hole.goal
def stage : Stage Request (Option (List Expr)) Empty :=
  ⟨fun r out => match out with
      | none => ¬ ∃ qs, Plan r qs
      | some qs => Plan r qs,
    fun _ _ => False,fun r => .ok (offer r),
    by intro r out; cases out <;> simp [skipped,offered],fun _ e => nomatch e⟩

-- spec: logic.eq.use logic.hole.goal
def spine (side : Row → Expr) (f : Expr) (rs : List Row) :=
  rs.foldl (fun e r => Expr.app e (side r)) f

-- spec: logic.eq.use logic.hole.goal
theorem lifted (m : ProofUse.Model) (changed : List Nat) (rs : List Row) (qs : List Expr)
    (plan : Required changed rs qs) (f g : Expr) (heads : m.equal f g)
    (proofs : ∀ q ∈ qs, m.holds q) :
    m.equal (spine Row.left f rs) (spine Row.right g rs) := by
  induction plan generalizing f g with
  | done => exact heads
  | equal _ eq _ ih =>
    exact ih _ _ (m.laws.app heads (by rw [eq]; exact m.laws.refl _)) proofs
  | different _ _ _ ih =>
    exact ih _ _ (m.laws.app heads ((m.identity ..).mp (proofs _ (.head _))))
      (fun q mem => proofs _ (.tail _ mem))

-- spec: logic.eq.use logic.hole.goal
theorem sound (m : ProofUse.Model) (r : Request) (qs : List Expr)
    (yes : offer r = some qs) (proofs : ∀ q ∈ qs, m.holds q) :
    m.holds (same (spine Row.left r.lhs r.args) (spine Row.right r.rhs r.args)) := by
  obtain ⟨_,eq,h⟩ := (offered ..).mp yes
  exact (m.identity ..).mpr (lifted _ _ _ _ h _ _ (by rw [eq]; exact m.laws.refl _) proofs)

end Reference.Validity.HoleArguments
