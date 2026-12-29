import Reference.Validity.ScopeReduction

/-! What the opening rule sends to the ordinary procedures.
A comparison or arithmetic step receives no opening function.
Compute evaluates just the proposition. Facts available to the
other steps are ordinary statements. U1 is an additional form
of goal evidence, independent of the ordinary procedures. -/
namespace Reference.Validity.ScopeSearch
open EquationPattern SignatureTree ProofUse WrittenCheck WrittenEquality
open PublishedOpening (Fragment expand)
open WrittenConversion (Mode)

-- spec: logic.unfold.scope logic.hole.principle
inductive Method where
  | hole
  | compute
  | linear

-- spec: logic.unfold.scope logic.hole.principle
structure Query where
  goal : Expr
  facts : List Expr

-- spec: logic.unfold.scope logic.hole.principle
def visible : Method → List Expr → List Expr
  | .compute,_ => []
  | .hole,fs | .linear,fs => fs

-- spec: logic.unfold.scope
def prepare (s : State) (method : Method) (q : Source) : Except Nat Query :=
  (read s.frame q).map fun t => ⟨(expand t).1,visible method s.facts⟩

-- spec: logic.unfold.scope
def Prepared (s : State) (method : Method) (q : Source) (out : Query) :=
  (∃ t, Approved s.frame q t ∧ out.goal = (expand t).1) ∧
  match method with
  | .compute => out.facts = []
  | .linear | .hole => out.facts = s.facts

-- spec: logic.unfold.scope
theorem prepared (s : State) (method : Method) (q : Source) (out : Query) :
    prepare s method q = .ok out ↔ Prepared s method q out := by
  rcases out with ⟨g,fs⟩
  simp only [prepare,Prepared,Approved,WrittenCheck.read,← checked]
  cases check (contextAt s.frame q) (term q) <;> cases method <;> simp [Except.map,visible,eq_comm]

-- spec: logic.unfold.scope
theorem denied (s : State) (method : Method) (q : Source) (loc : Nat) :
    prepare s method q = .error loc ↔ Invalid (contextAt s.frame q) (term q) loc := by
  rw [prepare,WrittenCheck.read,← SignatureTree.denied]
  cases check (contextAt s.frame q) (term q) <;> simp [Except.map]

-- spec: logic.unfold.scope
def stage (s : State) (method : Method) : Stage Source Query Nat :=
  ⟨Prepared s method,fun q => Invalid (contextAt s.frame q) (term q),
    prepare s method,prepared s method,denied s method⟩

-- spec: logic.unfold.scope
theorem unmarked (s : State) (method : Method) (q : Source) (out : Query)
    (ok : prepare s method q = .ok out) (clean : sites (term q) = []) :
    out.goal = strip (term q) := by
  obtain ⟨⟨t,h,eq⟩,_⟩ := (prepared ..).mp ok
  rw [eq,ordinary _ clean ((checked ..).mpr h)]

-- spec: logic.unfold.scope
theorem later (s u : State) (ts : List ProofBlock.Term) (steps : Sequence s ts u)
    (method : Method) (q : Source) :
    ∃ qs, qs.length = ts.length ∧ prepare u method q =
      (prepare s method q).map (fun v => {v with facts := visible method qs ++ v.facts}) := by
  obtain ⟨same,qs,len,fs⟩ := stack _ _ _ steps
  refine ⟨qs,len,?_⟩
  rw [prepare,prepare,same,fs]
  cases read s.frame q <;> cases method <;> rfl

-- spec: logic.unfold.scope logic.hole.principle
theorem compute (s u : State) (ts : List ProofBlock.Term) (steps : Sequence s ts u)
    (q : Source) : prepare u .compute q = prepare s .compute q := by
  rw [prepare,prepare,(stack _ _ _ steps).1]
  rfl

-- spec: logic.unfold.scope logic.hole.principle
theorem identical {A : Type} (solver : Query → A) (s : State) (method : Method) (q : Source)
    (t : Fragment) (ok : Approved s.frame q t) :
    (prepare s method q).map solver =
      (prepare s method (.body (.plain (expand t).1))).map solver := by
  rw [prepare,WrittenCheck.read,(checked ..).mpr ok]
  rfl

-- spec: logic.unfold.scope logic.hole.principle
theorem reflexivity (s : State) (p : Pair) (mode : Mode) (q : Expr) :
    ProofBlock.run s.frame mode s.facts (.equation p) = .ok q ↔
      ∃ l r e, Approved s.frame p.actual l ∧ Approved s.frame p.expected r ∧
        Same p e ∧ q = EquationValue.same (expand l).1 (expand r).1 := by
  rw [ProofBlock.accepted]
  constructor
  · intro ok
    cases ok with
    | @equation m _ _ valid =>
      exact ⟨_,_,_,valid.1,valid.2.1,valid.2.2,rfl⟩
  · rintro ⟨l,r,e,h,k,yes,rfl⟩
    exact .equation (m := ⟨l,r,e⟩) ⟨h,k,yes⟩

end Reference.Validity.ScopeSearch
