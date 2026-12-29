import Reference.Validity.JoinFactLoop

/-! The false test contributes the negation of the entire condition. Token zero is the resolved negation operator. Right-hand-side deductions are outside the join. The else history may invalidate this fact before the merge. -/
namespace Reference.Validity.JoinFactWhile
open JoinFactFresh JoinFactPath JoinFactMerge JoinFactLoop VersionPath

-- spec: logic.facts.exits logic.facts.loop-exit
def negated (p : Fact) : Fact := .app (.rigid 0) p

-- spec: logic.facts.exits logic.facts.loop-exit
def falseEdge (p : Fact) (body : List Action) : Edge :=
  ⟨.condition,body ++ [.learn .condition (negated p)]⟩

-- spec: logic.facts.exits logic.facts.loop-exit
theorem starts_else (p : Fact) (i : Top) :
    Has i (falseEdge p []).events (negated p) :=
  (step ..).mpr (.inl .condition)

-- spec: logic.facts.exits logic.facts.loop-exit
theorem intact (p : Fact) (i : Top) (body : List Action)
    (h : Stable (footprint body) (negated p)) :
    Has i (falseEdge p body).events (negated p) :=
  .inr ⟨body,_,[],rfl,.condition,h⟩

-- spec: logic.facts.exits logic.facts.loop-exit
theorem changed (p : Fact) (i : Top) (w : Place) (read : w ∈ VersionRead.refs p)
    (body : List Action) : ¬ Has i (falseEdge p (.write w :: body)).events (negated p) :=
  lost i w (by simpa [negated,VersionRead.refs] using read) ⟨rfl,.inl ⟨[],List.append_nil _⟩⟩ _

-- spec: logic.facts.exits logic.facts.loop-exit
theorem only_whole (p other : Fact) (i : Top) (diff : other ≠ negated p) :
    Has i (falseEdge p []).events other ↔ Known i other := by
  change Has i [.learn .condition (negated p)] other ↔ _
  rw [← queried,query]
  simp [supplies,Ne.symm diff,untouched,writes,query,known]

-- spec: logic.facts.exits logic.facts.loop-exit
theorem additional (i : Top) (p : Fact) (scope : Scope) (xs : List Edge) :
    collect i scope (falseEdge p [] :: xs) (negated p) = true ↔
      Visible scope (negated p) ∧ ∀ e ∈ xs, Arrives e.exit → Has i e.events (negated p) := by
  rw [collected]
  constructor
  · exact fun h => ⟨h.1,fun e m => h.2 e (.tail _ m)⟩
  · rintro ⟨h,other⟩
    refine ⟨h,?_⟩
    intro e m
    rcases List.mem_cons.mp m with rfl|present
    · exact fun _ => starts_else ..
    · exact other _ present

-- spec: logic.facts.exits
def lookup (c : Context) (p : Fact) (xs : List Edge) : Except Unit Unit :=
  match merge (top c xs) c.scope xs with
  | none => .error ()
  | some t => if t p then .ok () else .error ()

-- spec: logic.facts.exits
theorem found (c : Context) (p : Fact) (xs : List Edge) (u : Unit) :
    lookup c p xs = .ok u ↔ Live xs ∧ Common (top c xs) c.scope xs p := by
  cases u
  unfold lookup merge
  have live : xs.any (fun e => reaches e.exit) = true ↔ Live xs := by
    simp only [List.any_eq_true,arrives,Live]
  rw [← live]
  cases xs.any (fun e => reaches e.exit)
  · simp
  · simp only [ite_true,true_and]
    rw [guard_success,and_iff_left rfl,collected]

-- spec: logic.facts.exits
def stage (c : Context) (p : Fact) :=
  Stage.ofDecision (lookup c p) (fun xs _ => Live xs ∧ Common (top c xs) c.scope xs p)
    (found c p)

/-- A successful lookup is precisely a membership in the actual live table
produced by the loop stage. This also rules out vacuous facts at dead joins. -/
-- spec: logic.facts.exits elab.join
theorem through (c : Context) (p : Fact) (xs : List Edge) :
    (stage c p).check xs = .ok () ↔
      ∃ t, (JoinFactLoop.stage c).check xs = .ok (some t) ∧ t p = true := by
  rw [(stage c p).accepts]
  change (Live xs ∧ Common (top c xs) c.scope xs p) ↔ _
  constructor
  · rintro ⟨live,common⟩
    exact ⟨_, (after ..).mpr ⟨live,collected _ _ _⟩,(collected ..).mpr common⟩
  · rintro ⟨t,h,mem⟩
    obtain ⟨live,all⟩ := (after ..).mp h
    exact ⟨live,(all p).mp mem⟩

-- spec: logic.facts.exits logic.facts.loop-exit elab.join
theorem every_exit (c : Context) (p : Fact) (body : List Action) (xs : List Edge) :
    (stage c (negated p)).check (falseEdge p body :: xs) = .ok () ↔
      Visible c.scope (negated p) ∧
      Has (top c xs) (falseEdge p body).events (negated p) ∧
      ∀ e ∈ xs, Arrives e.exit → Has (top c xs) e.events (negated p) := by
  rw [(stage c _).accepts]
  have live : Live (falseEdge p body :: xs) := ⟨_,.head _,.condition⟩
  change (Live (falseEdge p body :: xs) ∧
    Common (top c xs) c.scope (falseEdge p body :: xs) (negated p)) ↔ _
  rw [and_iff_right live]
  simp only [Common,List.forall_mem_cons]
  exact and_congr Iff.rfl (and_congr ⟨fun h => h .condition,fun h _ => h⟩ Iff.rfl)

end Reference.Validity.JoinFactWhile
