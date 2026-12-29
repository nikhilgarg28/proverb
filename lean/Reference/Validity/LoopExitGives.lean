import Reference.Validity.LoopExitGoal

/-! An unnamed proof entry for a loop. At each arriving exit prove it
with that exit's facts before intersecting. There is no obligation at
a transfer to some other target. A loop with no exits has no use site. -/
namespace Reference.Validity.LoopExitGives
open LoopExitGuard LoopExitGoal JoinFactFresh JoinFactMerge JoinFactPath JoinFactLoop

-- spec: logic.facts.loop-exit ops.loop.gives
structure Site where
  edge : Edge
  facts : List Signed

variable (q : Guard)

-- spec: logic.facts.loop-exit ops.loop.gives
def Justified (xs : List Site) :=
  ∀ s ∈ xs, Arrives s.edge.exit → Goal s.facts q

-- spec: logic.facts.loop-exit ops.loop.gives
def passes (xs : List Site) :=
  xs.all fun s => if reaches s.edge.exit then search s.facts q else true

-- spec: logic.facts.loop-exit ops.loop.gives
theorem checked (xs : List Site) : passes q xs = true ↔ Justified q xs := by
  simp only [passes,List.all_eq_true,Justified]
  refine forall_congr' fun s => forall_congr' fun _ => ?_
  rw [← arrives,← searched]
  cases reaches s.edge.exit <;> simp

-- spec: logic.facts.loop-exit ops.loop.gives
def issue (s : Site) : Edge :=
  if reaches s.edge.exit then
    ⟨s.edge.exit,.learn .promised (tree q) :: s.edge.events⟩
  else s.edge

-- spec: logic.facts.loop-exit ops.loop.gives
theorem target (s : Site) : (issue q s).exit = s.edge.exit := by
  unfold issue; split <;> rfl

-- spec: logic.facts.loop-exit ops.loop.gives
def run (xs : List Site) : Except Unit (List Edge) :=
  if passes q xs then .ok (xs.map (issue q)) else .error ()

-- spec: logic.facts.loop-exit ops.loop.gives
inductive Issued : List Site → List Edge → Prop where
  | empty : Issued [] []
  | here : Arrives s.edge.exit → Issued xs ys →
      Issued (s::xs) (⟨s.edge.exit,.learn .promised (tree q) :: s.edge.events⟩::ys)
  | away : (¬ Arrives s.edge.exit) → Issued xs ys → Issued (s::xs) (s.edge::ys)

-- spec: logic.facts.loop-exit ops.loop.gives
theorem issued (xs : List Site) (ys : List Edge) :
    xs.map (issue q) = ys ↔ Issued q xs ys := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .empty
    | cons s xs ih =>
      rw [List.map_cons,issue]
      split
      · exact .here ((arrives ..).mp ‹_›) ih
      · rename_i miss
        exact .away (fun h => miss ((arrives ..).mpr h)) ih
  · intro h
    induction h with
    | empty => rfl
    | here a _ ih => rw [List.map_cons,issue,ite_eq_left ((arrives _).mpr a),ih]
    | away n _ ih =>
      rw [List.map_cons,issue,ite_eq_right (fun h => n ((arrives ..).mp h)),ih]

-- spec: logic.facts.loop-exit ops.loop.gives
def Valid (xs : List Site) (ys : List Edge) :=
  Justified q xs ∧ Issued q xs ys

-- spec: logic.facts.loop-exit ops.loop.gives
theorem ran (xs : List Site) (ys : List Edge) : run q xs = .ok ys ↔ Valid q xs ys := by
  rw [run,guard_success,checked,Except.ok.injEq,issued,Valid]

-- spec: logic.facts.loop-exit ops.loop.gives
def stage := Stage.ofDecision (run q) (Valid q) (ran q)

-- spec: logic.facts.loop-exit ops.loop.gives logic.facts.exits
theorem export_at (i : Top) (s : Site) (a : Arrives (issue q s).exit) :
    Has i (issue q s).events (tree q) := by
  rw [target] at a
  rw [issue,ite_eq_left ((arrives _).mpr a)]
  exact (step ..).mpr (.inl .promised)

-- spec: logic.facts.loop-exit ops.loop.gives logic.facts.exits
theorem common (c : Context) (xs : List Site) (ys : List Edge)
    (h : run q xs = .ok ys) (v : Visible c.scope (tree q)) :
    (JoinFactWhile.stage c (tree q)).check ys = .ok () ↔
      ∃ s ∈ xs, Arrives s.edge.exit := by
  obtain rfl := (issued ..).mpr ((ran ..).mp h).2
  rw [(JoinFactWhile.stage ..).accepts]
  change (Live _ ∧ Common _ _ _ _) ↔ _
  have all : Common (top c (xs.map (issue q))) c.scope (xs.map (issue q)) (tree q) := by
    refine ⟨v,?_⟩
    intro e m a
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
    exact export_at q _ s a
  rw [and_iff_left all]
  constructor
  · rintro ⟨e,m,a⟩
    obtain ⟨s,z,rfl⟩ := List.mem_map.mp m
    rw [target] at a
    exact ⟨s,z,a⟩
  · rintro ⟨s,m,a⟩
    exact ⟨_,List.mem_map_of_mem m,by rw [target]; exact a⟩

-- spec: logic.facts.loop-exit ops.loop.gives logic.hole.fact
theorem every (xs : List Site) (ys : List Edge) (h : run q xs = .ok ys)
    (s : Site) (m : s ∈ xs) (a : Arrives s.edge.exit)
    (ρ : Fact → Bool) (facts : ∀ t ∈ s.facts, Holds ρ t) : value ρ q = true :=
  LoopExitGoal.sound ρ facts (((ran ..).mp h).1 s m a)

-- spec: logic.facts.loop-exit ops.loop.gives
theorem failing (xs : List Site) (s : Site) (m : s ∈ xs) (a : Arrives s.edge.exit)
    (bad : ¬ Goal s.facts q) : run q xs = .error () := by
  have no := Bool.eq_false_iff.mpr (fun h => bad (((checked q xs).mp h) s m a))
  simp [run,no]

end Reference.Validity.LoopExitGives
