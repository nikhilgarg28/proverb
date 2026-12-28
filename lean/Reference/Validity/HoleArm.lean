import Reference.Validity.ScopeReduction
import Reference.Validity.HoleEquation

/-! Read a match in a fact at a known constructor. The known
alternative and fields come from the current explicit arm or a
constructor equality. A single direct sameness may connect that
value to the subject of the fact. No search through all arms. -/
namespace Reference.Validity.HoleArm
open EquationPattern EquationValue

-- spec: logic.eq.use logic.hole.fact
structure Known (n : Nat) where
  value : Expr
  tag : Nat
  fields : Args n

-- spec: logic.eq.use logic.hole.fact
structure Fact (n : Nat) where
  subject : Expr
  branches : Nat → Pattern n

variable {n : Nat}

-- spec: logic.eq.use logic.hole.fact
structure Input (n : Nat) where
  current : Option (Known n)
  fact : Option (Fact n)
  equations : List Expr

-- spec: logic.eq.use logic.hole.fact
def readArm (i : Input n) : Option Expr :=
  match i.current,i.fact with
  | some c,some f =>
    if c.value = f.subject ∨ (c.value,f.subject) ∈ i.equations.flatMap HoleEquation.edges
      then ScopeReduction.reduce (.arm f.branches c.tag c.fields)
      else none
  | _,_ => none

-- spec: logic.eq.use logic.hole.fact
def Available (i : Input n) (out : Expr) :=
  ∃ c f, i.current = some c ∧ i.fact = some f ∧
    (c.value = f.subject ∨ HoleEquation.Edge i.equations c.value f.subject) ∧
    out = fill c.fields (f.branches c.tag)

-- spec: logic.eq.use logic.hole.fact
theorem available (i : Input n) (e : Expr) : readArm i = some e ↔ Available i e := by
  constructor
  · rw [readArm]
    cases h : i.current <;> cases k : i.fact <;> try exact fun eq => by contradiction
    dsimp only
    split
    · next ok =>
      intro eq
      rw [HoleEquation.direct] at ok
      exact ⟨_,_,h,k,ok,(Option.some.inj eq).symm⟩
    · intro eq; contradiction
  · rintro ⟨c,f,h,k,yes,rfl⟩
    rw [readArm,h,k]
    dsimp only
    rw [← HoleEquation.direct] at yes
    rw [ite_eq_left yes]
    rfl

-- spec: logic.eq.use logic.hole.fact
theorem missing (i : Input n) : readArm i = none ↔ ¬ ∃ e, Available i e := by
  simp only [← available]
  cases readArm i <;> simp

-- spec: logic.eq.use logic.hole.fact
def stage (n : Nat) : Stage (Input n) (Option Expr) Empty :=
  ⟨fun i out => match out with
    | none => ¬ ∃ e, Available i e
    | some e => Available i e,
    fun _ _ => False,fun i => .ok (readArm i),
    by intro i out; cases out <;> simp [available,missing],fun _ e => nomatch e⟩

-- spec: logic.eq.use logic.hole.fact
theorem no_chain (c : Known n) (f : Fact n) (fs : List Expr)
    (distinct : c.value ≠ f.subject) (no : ¬ HoleEquation.Edge fs c.value f.subject) :
    readArm ⟨some c,some f,fs⟩ = none := by
  apply (missing ..).mpr
  rintro ⟨_,u,g,h,k,edge,_⟩
  cases h
  cases k
  exact edge.elim distinct no

-- spec: logic.eq.use logic.hole.fact
theorem replace :
    let original := Expr.leaf (.localId 1)
    let returned := Expr.leaf (.localId 2)
    let noneArm : Known 0 := ⟨returned,0,fun x => nomatch x⟩
    let matchesSome : Fact 0 := ⟨original,fun k => .leaf (.ctor (if k = 0 then 0 else 1))⟩
    let link := [same original returned]
    readArm ⟨some noneArm,some matchesSome,link⟩ = some (.leaf (.ctor 0)) ∧
    readArm ⟨some noneArm,none,link⟩ = none ∧
    readArm ⟨some noneArm,some matchesSome,[]⟩ = none ∧
    readArm ⟨none,some matchesSome,link⟩ = none := ⟨rfl,rfl,rfl,rfl⟩

-- spec: logic.eq.use logic.hole.fact
def made (tag : Nat) (fields : Args n) : Expr :=
  (List.ofFn fields).foldl Expr.app (.leaf (.ctor tag))

-- Constructor knowledge and the match proposition are inputs from
-- the enclosing branch and fact judgments, respectively.
-- spec: logic.eq.use logic.hole.fact
def Evidence (m : ProofUse.Model) (c : Option (Known n)) (f : Option (Fact n)) :=
  (∀ k, c = some k → m.equal k.value (made k.tag k.fields)) ∧
  (∀ p, f = some p → ∀ tag fields, m.equal p.subject (made tag fields) →
    m.holds (fill fields (p.branches tag)))

-- spec: logic.eq.use logic.hole.fact
theorem sound (m : ProofUse.Model) (i : Input n) (q : Expr)
    (yes : readArm i = some q) (input : Evidence m i.current i.fact)
    (facts : ∀ a ∈ i.equations, m.holds a) : m.holds q := by
  obtain ⟨c,f,h,k,edge,rfl⟩ := (available ..).mp yes
  apply input.2 f k
  have field := input.1 c h
  rcases edge with sameSubject | direct
  · rw [← sameSubject]
    exact field
  · have eq := HoleEquation.sound m i.equations c.value f.subject
      ((HoleEquation.known ..).mpr (.inl direct)) facts
    exact m.laws.trans (m.laws.sym ((m.identity ..).mp eq)) field

end Reference.Validity.HoleArm
