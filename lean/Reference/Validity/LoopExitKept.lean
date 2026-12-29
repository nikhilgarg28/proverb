import Reference.Validity.JoinFactExamples

/-! A typed proof value remembers the versions it actually proves.
For a binding assigned by the loop, the initial value and every edge back
must meet the same declared template, each in its own version context.
A retained value at a break is not an induction premise. -/
namespace Reference.Validity.LoopExitKept
open VersionPath VersionRead JoinFactFresh JoinFactLoop JoinFactMerge

-- spec: logic.kept.loop logic.kept
structure Supply where
  start : Versions
  writes : List Place
  proof : Statement

variable (p : Fact)

-- spec: logic.kept.loop logic.kept
def Current (s : Supply) := s.proof = read (run s.start s.writes) p

-- spec: logic.kept.loop logic.kept
def fits (s : Supply) := decide (s.proof = read (run s.start s.writes) p)

-- spec: logic.kept.loop logic.kept
theorem fits_iff (s : Supply) : fits p s = true ↔ Current p s := by
  simp [fits,Current]

-- spec: logic.kept logic.version
theorem reuse (v : Versions) (ws : List Place) :
    fits p ⟨v,ws,read v p⟩ = true ↔ Stable ws p := by
  rw [fits_iff,Current,← stable,JoinFactFresh.versions,eq_comm]

-- spec: logic.kept logic.version
theorem refreshed (s : Supply) : fits p {s with proof := read (run s.start s.writes) p} = true :=
  (fits_iff ..).mpr rfl

-- spec: logic.kept.loop logic.kept
structure Route where
  edge : Edge
  start : Versions
  proof : Statement

-- spec: logic.kept.loop logic.kept
def Route.supply (r : Route) : Supply :=
  ⟨r.start,(JoinFactPath.footprint r.edge.events).reverse,r.proof⟩

-- spec: logic.kept.loop logic.kept
structure Input where
  entry : Supply
  paths : List Route

-- spec: logic.kept.loop logic.kept
def Invariant (i : Input) :=
  Current p i.entry ∧ ∀ r ∈ i.paths, r.edge.exit = .back → Current p r.supply

-- spec: logic.kept.loop logic.kept
def validate (i : Input) := fits p i.entry && i.paths.all fun r =>
  match r.edge.exit with
  | .back => fits p r.supply
  | _ => true

-- spec: logic.kept.loop logic.kept
theorem validated (i : Input) : validate p i = true ↔ Invariant p i := by
  simp only [validate,Bool.and_eq_true,fits_iff,List.all_eq_true,Invariant]
  refine and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun _ => ?_)
  cases r.edge.exit <;> simp [fits_iff]

-- spec: logic.kept.loop logic.kept logic.facts.exits
def install (c : Context) (i : Input) : Except Unit Top :=
  if validate p i then
    .ok (top {c with kept := p :: c.kept} (i.paths.map Route.edge))
  else .error ()

-- spec: logic.kept.loop logic.kept logic.facts.exits
def Ready (c : Context) (i : Input) (t : Top) :=
  Invariant p i ∧ t.before = c.before ∧ t.backEdges = backEdges (i.paths.map Route.edge) ∧
    t.kept = p :: c.kept

-- spec: logic.kept.loop logic.kept logic.facts.exits
theorem installed (c : Context) (i : Input) (t : Top) :
    install p c i = .ok t ↔ Ready p c i t := by
  cases t
  rw [install,guard_success,validated,Except.ok.injEq]
  simp only [top,Top.mk.injEq,Ready,eq_comm]

-- spec: logic.kept.loop logic.kept
def stage (c : Context) := Stage.ofDecision (install p c) (Ready p c) (installed p c)

-- spec: logic.kept.loop logic.kept logic.facts.exits
theorem assume_at_top (c : Context) (i : Input) (t : Top)
    (h : install p c i = .ok t) : available t p = true := by
  apply (known ..).mpr
  exact .inl (by rw [((installed ..).mp h).2.2.2]; exact .head _)

-- spec: logic.kept.loop logic.kept
theorem all_edges (c : Context) (i : Input) (t : Top) (h : install p c i = .ok t) :
    Current p i.entry ∧ ∀ r ∈ i.paths, r.edge.exit = .back → Current p r.supply :=
  ((installed ..).mp h).1

-- spec: logic.kept.loop logic.kept
theorem order (i : Input) (ys : List Route) (same : ∀ r, r ∈ i.paths ↔ r ∈ ys) :
    validate p i = validate p {i with paths := ys} := by
  apply Bool.eq_iff_iff.mpr
  simp only [validated,Invariant,same]

end Reference.Validity.LoopExitKept
