import Reference.Validity.WrittenRoute

/-! A nested loop can take any finite number of back edges before it
exits. For one fact it suffices to retain a single dirty lap. Such a lap
cannot create a way out of a loop that has no terminating path. -/
namespace Reference.Validity.WrittenRepeat
open WrittenRoute

variable (l : Nat)

-- spec: elab.loop.writes
def finish (r : Route) : Route :=
  if r.exit = .leave l then ⟨.next,r.clean⟩ else r

-- spec: elab.loop.writes
inductive ThroughLoop (P : Paths) : Paths where
  | last : P r → r.exit ≠ .again l → ThroughLoop P (finish l r)
  | more : P ⟨.again l,b⟩ → ThroughLoop P r → ThroughLoop P (combine b r)

-- spec: elab.loop.writes
def ends (rs : List Route) : List Route :=
  (rs.filter fun r => decide (r.exit ≠ .again l)).map (finish l)

-- spec: elab.loop.writes
theorem end_mem (rs : List Route) (r : Route) :
    r ∈ ends l rs ↔ ∃ u ∈ rs, u.exit ≠ .again l ∧ finish l u = r := by
  simp only [ends,List.mem_map,List.mem_filter,decide_eq_true_eq,and_assoc]

-- spec: elab.loop.writes
def cycles (rs : List Route) : List Route :=
  ends l rs ++ if (⟨.again l,false⟩ : Route) ∈ rs then (ends l rs).map (combine false) else []

-- spec: elab.loop.writes
theorem cycle_mem (rs : List Route) (r : Route) :
    r ∈ cycles l rs ↔ r ∈ ends l rs ∨
      (⟨.again l,false⟩ ∈ rs ∧ ∃ u ∈ ends l rs, combine false u = r) := by
  rw [cycles,List.mem_append]
  split <;> simp_all

-- spec: elab.loop.writes
theorem unbounded (h : Exact rs P) : Exact (cycles l rs) (ThroughLoop l P) := by
  have last : ∀ u ∈ ends l rs, ThroughLoop l P u := by
    intro u m
    obtain ⟨v,j,k,rfl⟩ := (end_mem ..).mp m
    exact .last ((h _).mp j) k
  intro r
  rw [cycle_mem]
  constructor
  · rintro (m | ⟨m,u,j,rfl⟩)
    · exact last _ m
    · exact .more ((h _).mp m) (last _ j)
  · intro ok
    induction ok with
    | last path e => exact Or.inl ((end_mem ..).mpr ⟨_,(h _).mpr path,e,rfl⟩)
    | @more b r back _ ih =>
      cases b
      · refine Or.inr ⟨(h _).mpr back,?_⟩
        rcases ih with m | ⟨_,u,m,rfl⟩
        · exact ⟨_,m,rfl⟩
        · exact ⟨u,m,rfl⟩
      · rw [show combine true r = r by simp [combine]]; exact ih

end Reference.Validity.WrittenRepeat
