import Reference.Validity.WrittenLoop

/-! Losing a fact is a successful result of elaboration. The use site
can still prove its goal by other means. A point with no arrivals is
separate from a reachable point preserving every entering fact. -/
namespace Reference.Validity.WrittenStatus
open WrittenRoute WrittenBlock WrittenVisits WrittenExit WrittenLoop JoinFactFresh

-- spec: elab.loop.writes
inductive Status where
  | unreachable | lost | known
  deriving DecidableEq

-- spec: elab.loop.writes
def Live (P : Paths) := ∃ b, P ⟨.next,b⟩

-- spec: elab.loop.writes
def Result (P : Paths) : Status → Prop
  | .unreachable => ¬Live P
  | .lost => ∃ b, P ⟨.next,b⟩ ∧ b ≠ true
  | .known => Live P ∧ Preserved P

-- spec: elab.loop.writes
def status (xs : List Route) : Status :=
  if (⟨.next,false⟩ : Route) ∈ xs then .lost
  else if (⟨.next,true⟩ : Route) ∈ xs then .known else .unreachable

-- spec: elab.loop.writes
theorem decided (h : Exact xs P) (s : Status) : status xs = s ↔ Result P s := by
  cases s <;>
    simp only [Result,Live,Preserved,Bool.exists_bool,Bool.forall_bool,← h _,status] <;>
    split <;> simp_all <;> split <;> simp_all

-- spec: elab.loop.writes
structure Query where
  loop : Loop
  fact : Fact
  source : Origin
  point : Point

-- spec: elab.loop.writes
def Valid (q : Query) := Result (Arrive q.loop q.fact q.source q.point)

-- spec: elab.loop.writes
def assess (q : Query) := status (routes q.loop q.fact q.source q.point)

-- spec: elab.loop.writes
theorem assessed (q : Query) (s : Status) : assess q = s ↔ Valid q s :=
  decided (exact_routes q.loop q.fact q.source q.point) s

-- spec: elab.loop.writes
def stage : Stage Query Status Unit :=
  Stage.ofDecision (fun q => Except.ok (ε := Unit) (assess q)) Valid (fun q s => by
    rw [Except.ok.injEq,assessed])

variable (i : Loop) (p : Fact)

-- spec: elab.loop.writes
theorem header : assess ⟨i,p,.entered,.top⟩ = .known ↔ EveryBack i.label (Runs p (pass i)) := by
  rw [assessed]
  exact (and_iff_right (show Live (Visit i.label (Runs p (pass i))) from ⟨_,.first⟩)).trans
    (all_visits ..)

-- spec: elab.loop.writes
theorem body (live : Live (Runs p (test i.form))) :
    assess ⟨i,p,.entered,.body⟩ = .known ↔
      EveryBack i.label (Runs p (pass i)) ∧ Preserved (Runs p (test i.form)) := by
  rw [assessed]
  obtain ⟨b,h⟩ := live
  have reach : Live (Here i p .body) := ⟨true && b,Then.next Visit.first h⟩
  exact (and_iff_right reach).trans (arrival _ _ _ ⟨b,h⟩)

-- spec: elab.loop.writes
theorem atFalse (live : Live (Runs p (toElse i.form))) :
    assess ⟨i,p,.entered,.atFalse⟩ = .known ↔
      EveryBack i.label (Runs p (pass i)) ∧ Preserved (Runs p (toElse i.form)) := by
  rw [assessed]
  obtain ⟨b,h⟩ := live
  have reach : Live (Here i p .atFalse) := ⟨true && b,Then.next Visit.first h⟩
  exact (and_iff_right reach).trans (arrival _ _ _ ⟨b,h⟩)

-- spec: elab.loop.writes
theorem exit (live : ∃ r, Runs p (pass i) r ∧ Leaves i.label r.exit) :
    assess ⟨i,p,.entered,.after⟩ = .known ↔
      EveryBack i.label (Runs p (pass i)) ∧ AllEnds i.label (Runs p (pass i)) := by
  rw [assessed]
  have reach : Live (Here i p .after) := by
    obtain ⟨r,h,e⟩ := live
    exact ⟨_,arrived _ h e⟩
  exact (and_iff_right reach).trans (WrittenExit.after _ _ live)

end Reference.Validity.WrittenStatus
