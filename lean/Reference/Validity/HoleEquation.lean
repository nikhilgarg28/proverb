import Reference.Validity.ProofUse

/-! One ordinary equality step of a hole, on facts after evaluation.
Look only at the given list in both orientations. A successful
two-edge path is an answer, never a new edge for this search. -/
namespace Reference.Validity.HoleEquation
open EquationPattern EquationValue

-- spec: logic.unfold.scope logic.eq.use logic.hole.fact
def Edge (facts : List Expr) (a b : Expr) :=
  same a b ∈ facts ∨ same b a ∈ facts

-- spec: logic.unfold.scope logic.eq.use logic.hole.fact
def edges : Expr → List (Expr × Expr)
  | .app (.app (.leaf (.form 2)) x) y => [(x,y),(y,x)]
  | _ => []

-- spec: logic.unfold.scope logic.eq.use logic.hole.fact
theorem oriented (q x y : Expr) : (x,y) ∈ edges q ↔ q = same x y ∨ q = same y x := by
  unfold edges
  split
  · simp [same,eq_comm,and_comm,or_comm]
  · next no =>
    simp only [List.not_mem_nil,false_iff,not_or]
    exact ⟨fun h => no x y h,fun h => no y x h⟩

-- spec: logic.unfold.scope logic.eq.use logic.hole.fact
theorem direct (facts : List Expr) (x y : Expr) :
    (x,y) ∈ facts.flatMap edges ↔ Edge facts x y := by
  simp only [List.mem_flatMap,oriented,and_or_left,exists_or,Edge]
  simp

-- spec: logic.unfold.scope logic.eq.use logic.hole.fact
def Known (facts : List Expr) (x y : Expr) :=
  Edge facts x y ∨ ∃ z, Edge facts x z ∧ Edge facts z y

-- spec: logic.unfold.scope logic.eq.use logic.hole.fact
def prove (facts : List Expr) (x y : Expr) : Bool :=
  let es := facts.flatMap edges
  decide ((x,y) ∈ es) || es.any (fun e => decide (x = e.1) && decide ((e.2,y) ∈ es))

-- spec: logic.unfold.scope logic.eq.use logic.hole.fact
theorem known (facts : List Expr) (x y : Expr) : prove facts x y = true ↔ Known facts x y := by
  simp only [prove,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,direct,Known]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨a,b⟩,mem,rfl,h⟩
    exact ⟨b,(direct ..).mp mem,h⟩
  · rintro ⟨b,l,r⟩
    exact ⟨(x,b),(direct ..).mpr l,rfl,r⟩

-- spec: logic.unfold.scope logic.eq.use logic.hole.fact
theorem reversed (facts : List Expr) (x y : Expr) : prove facts x y = prove facts y x := by
  have flip {a b : Expr} (h : Edge facts a b) : Edge facts b a := Or.symm h
  apply Bool.eq_iff_iff.mpr
  rw [known,known]
  constructor <;> rintro (one|⟨mid,l,r⟩)
  all_goals first | exact .inl (flip one) | exact .inr ⟨mid,flip r,flip l⟩

-- spec: logic.unfold.scope logic.eq.use logic.hole.fact
theorem sound (m : ProofUse.Model) (facts : List Expr) (x y : Expr)
    (yes : prove facts x y = true) (valid : ∀ q ∈ facts, m.holds q) :
    m.holds (same x y) := by
  have one {a b : Expr} (e : Edge facts a b) : m.equal a b := by
    rcases e with f|r
    · exact (m.identity ..).mp (valid _ f)
    · exact m.laws.sym ((m.identity ..).mp (valid _ r))
  apply (m.identity ..).mpr
  rcases (known ..).mp yes with h|⟨_,l,r⟩
  · exact one h
  · exact m.laws.trans (one l) (one r)

-- spec: logic.unfold.scope logic.eq.use logic.hole.fact
def stage (facts : List Expr) : Stage (Expr × Expr) Bool Empty :=
  ⟨fun p b => (b = true ↔ Known facts p.1 p.2),fun _ _ => False,
    fun p => .ok (prove facts p.1 p.2),by
      intro p b
      rw [Except.ok.injEq,← known,Bool.eq_iff_iff]
      exact Iff.comm,
    fun _ e => nomatch e⟩

end Reference.Validity.HoleEquation
