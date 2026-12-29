import Reference.Validity.HoleEquation

/-! A single additional reading of the facts and goal, leaving
the originals available. Free variables and captured place models
have distinct resolved local keys. Bound identifiers in a closed
subterm are not free variables. Only constructor values may contain
other free variables. -/
namespace Reference.Validity.HoleValue
open EquationPattern EquationValue ProofBoundary

-- spec: logic.eq.use logic.hole.goal
inductive Constructor : Expr → Prop where
  | base : Constructor (.leaf (.ctor k))
  | arg : Constructor e → Constructor (.app e x)

-- spec: logic.eq.use logic.hole.goal
def constructorHead : Expr → Bool
  | .leaf (.ctor _) => true
  | .app e _ => constructorHead e
  | _ => false

-- spec: logic.eq.use logic.hole.goal
theorem constructor_iff (x : Expr) : constructorHead x = true ↔ Constructor x := by
  constructor
  · induction x with
    | leaf a => cases a <;> first | exact fun _ => .base | exact fun h => by contradiction
    | app f _ ih => exact fun h => .arg (ih h)
  · intro h
    induction h with
    | base => rfl
    | arg _ ih => exact ih

-- spec: logic.eq.use logic.hole.goal
def template (i : Nat) : Expr → Pattern 1
  | .leaf a => if a = .localId i then .slot 0 else .leaf a
  | .app f x => .app (template i f) (template i x)

-- spec: logic.eq.use logic.hole.goal
def put (i : Nat) (v e : Expr) := atValue (template i e) v

-- spec: logic.eq.use logic.hole.goal
theorem occurrences (i : Nat) (v : Expr) (a : Atom) (f x : Expr) :
    put i v (.leaf (.localId i)) = v ∧
    (a ≠ .localId i → put i v (.leaf a) = .leaf a) ∧
    put i v (.app f x) = .app (put i v f) (put i v x) := by
  simp [put,template,atValue,fill]
  intro ne
  rw [ite_eq_right ne]; rfl

-- spec: logic.eq.use logic.hole.goal
theorem original (i : Nat) (e : Expr) : put i (.leaf (.localId i)) e = e := by
  induction e with
  | leaf a =>
    by_cases eq : a = .localId i
    · subst a; exact (occurrences i _ (.localId i) (.leaf (.localId i)) (.leaf (.localId i))).1
    · exact (occurrences i _ a (.leaf a) (.leaf a)).2.1 eq
  | app f x l r => rw [(occurrences i _ (.localId i) f x).2.2,l,r]

-- spec: logic.eq.use logic.hole.goal
structure Request where
  bound : Nat → Bool
  index : Nat
  value : Expr
  goal : Expr
  facts : List Expr

-- spec: logic.eq.use logic.hole.goal
def CanRead (r : Request) :=
  r.bound r.index = false ∧ HoleEquation.Edge r.facts (.leaf (.localId r.index)) r.value ∧
    (Closed r.bound r.value ∨ Constructor r.value)

-- spec: logic.eq.use logic.hole.goal
def allowed (r : Request) :=
  !r.bound r.index &&
    decide ((Expr.leaf (.localId r.index),r.value) ∈ r.facts.flatMap HoleEquation.edges) &&
    (fits r.bound r.value || constructorHead r.value)

-- spec: logic.eq.use logic.hole.goal
theorem eligible (r : Request) : allowed r = true ↔ CanRead r := by
  simp only [CanRead,allowed,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    Bool.or_eq_true,closed,HoleEquation.direct,constructor_iff,and_assoc]

-- spec: logic.eq.use logic.hole.goal
def alternate (r : Request) : Option (Expr × List Expr) :=
  if allowed r then some (put r.index r.value r.goal,r.facts.map (put r.index r.value)) else none

-- spec: logic.eq.use logic.hole.goal
def Reads (r : Request) (out : Expr × List Expr) :=
  CanRead r ∧ out.1 = put r.index r.value r.goal ∧ out.2 = r.facts.map (put r.index r.value)

-- spec: logic.eq.use logic.hole.goal
theorem read (r : Request) (out : Expr × List Expr) :
    alternate r = some out ↔ Reads r out := by
  rcases out with ⟨g,fs⟩
  rw [alternate,Reads,← eligible]
  cases allowed r <;> simp [eq_comm]

-- spec: logic.eq.use logic.hole.goal
theorem skipped (r : Request) : alternate r = none ↔ ¬ CanRead r := by
  simp [alternate,← eligible]

-- spec: logic.eq.use logic.hole.goal
def stage : Stage Request (Option (Expr × List Expr)) Empty :=
  ⟨fun r out => match out with
    | some v => Reads r v
    | none => ¬ CanRead r,
    fun _ _ => False,fun r => .ok (alternate r),
    by intro r out; cases out <;> simp [read,skipped],fun _ e => nomatch e⟩

-- spec: logic.eq.use logic.hole.goal
theorem preserves (m : ProofUse.Model) (r : Request) (ok : CanRead r)
    (facts : ∀ q ∈ r.facts, m.holds q) (e : Expr) :
    m.equal e (put r.index r.value e) := by
  have eq : m.equal (.leaf (.localId r.index)) r.value := by
    rcases ok.2.1 with l|h
    · exact (m.identity ..).mp (facts _ l)
    · exact m.laws.sym ((m.identity ..).mp (facts _ h))
  have h := EquationValue.substitute _ m.laws _ _ eq (template r.index e)
  change m.equal (put r.index (.leaf (.localId r.index)) e) _ at h
  rw [original] at h
  exact h

-- spec: logic.eq.use logic.hole.goal
theorem sound (m : ProofUse.Model) (r : Request) (g : Expr) (fs : List Expr)
    (ok : alternate r = some (g,fs)) (facts : ∀ q ∈ r.facts, m.holds q) :
    (∀ q ∈ fs, m.holds q) ∧ (m.holds g ↔ m.holds r.goal) := by
  obtain ⟨yes,goal,ctx⟩ := (read ..).mp ok
  dsimp only at goal ctx
  subst g fs
  have eq := preserves m r yes facts
  constructor
  · intro q mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact m.respects _ _ (eq x) (facts _ h)
  · exact ⟨m.respects _ _ (m.laws.sym (eq _)),m.respects _ _ (eq _)⟩

end Reference.Validity.HoleValue
