import Reference.Validity.StmtCheck

/-! A running expression with the ordinary typed expression judgment as input. The facts are versioned at the point of evaluation. A cleanup receives the post-evaluation state and may change current versions. The original facts remain about their original versions. -/
namespace Reference.Validity.StmtRun
open StmtGate StmtUse CleanupRun
variable {V S F : Type}

-- spec: ops.statement.value
structure Result (V S F : Type) where
  path : Path V S
  gives : List F

-- spec: ops.statement.value
structure After (V S F : Type) where
  out : Output V S
  facts : List F

variable (c : Calls V S) (ty : Written) (p : Site)
  (evaluate : Stage S (Result V S F) Unit)

-- spec: ops.statement.value ops.statement.result values.drop.call
def Accept (s : S) (o : After V S F) :=
  (p = .runningSemi → Allowed ty) ∧ ∃ x, evaluate.valid s x ∧
    StmtUse.Valid c (position p) x.path o.out ∧ o.facts = x.gives

-- spec: ops.statement.value ops.statement.result values.drop.call
def run (s : S) : Except Unit (After V S F) := do
  let pos ← (StmtGate.stage ty).check p
  let x ← evaluate.check s
  let out ← (StmtUse.stage c pos).check x.path
  return ⟨out,x.gives⟩

-- spec: ops.statement.value ops.statement.result values.drop.call
theorem ran (s : S) (o : After V S F) :
    run c ty p evaluate s = .ok o ↔ Accept c ty p evaluate s o := by
  simp only [run,bind_ok,Stage.accepts]
  constructor
  · rintro ⟨pos,⟨g,rfl⟩,x,e,y,h,eq⟩
    cases eq
    exact ⟨g,x,e,h,rfl⟩
  · cases o
    rintro ⟨g,x,e,h,rfl⟩
    exact ⟨_,⟨g,rfl⟩,x,e,_,h,rfl⟩

-- spec: ops.statement.value ops.statement.result values.drop.call
def stage := Stage.ofDecision (run c ty p evaluate) (Accept c ty p evaluate) (ran c ty p evaluate)

-- spec: ops.statement.value
theorem facts (eval : evaluate.valid s x)
    (ok : (stage c ty p evaluate).check s = .ok o) : o.facts = x.gives := by
  obtain ⟨_,_,e,_,eq⟩ := (Stage.accepts ..).mp ok
  exact eq.trans (congrArg Result.gives (evaluate.unique e eval))

-- spec: ops.statement.value values.drop.call
theorem ignored {d : ScopeEnd.Duty} (eval : evaluate.valid s ⟨⟨.normal (.data v d),u⟩,fs⟩)
    (o : After V S F) :
    (stage c ty .ignore evaluate).check s = .ok o ↔
      o.facts = fs ∧ ∃ t, FieldCleanup.Plan (.whole d v) o.out.cleanup ∧
      Run c o.out.cleanup u t ∧ o.out.path = ⟨.normal .unit,t⟩ := by
  rw [Stage.accepts,← StmtUse.discarded,Stage.accepts]
  constructor
  · rintro ⟨_,x,e,h,g⟩
    cases evaluate.unique e eval
    exact ⟨g,h⟩
  · rintro ⟨g,h⟩
    exact ⟨(fun eq => by cases eq),_,eval,h,g⟩

-- spec: ops.statement.value ops.statement.result values.drop.discharges
theorem linear (discard : position p = .semi)
    (eval : evaluate.valid s ⟨⟨.normal (.data v .linear),u⟩,fs⟩) :
    (stage c ty p evaluate).check s = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,x,e,h,_⟩
  cases evaluate.unique e eval
  rw [discard] at h
  exact (StmtUse.stage c .semi).exclusive h
    (((StmtUse.stage c .semi).errors ..).mp (StmtUse.linear ..))

-- spec: ops.statement.value
theorem no_skip (error : evaluate.rejects s ()) :
    (stage c ty p evaluate).check s = .error () := by
  rw [Stage.errors]
  exact fun ⟨_,_,_,e,_⟩ => evaluate.exclusive e error

/-- A variable matched by the wildcard has no value operand to discard.
Its place and all outstanding duties remain in the state. -/
-- spec: ops.statement.value
def variableRead (V S F : Type) : Stage S (Result V S F) Unit :=
  Stage.ofDecision (fun s => Except.ok (ε := Unit) ⟨⟨.normal .unit,s⟩,[]⟩)
    (fun s x => x = ⟨⟨.normal .unit,s⟩,[]⟩)
    (by intro s x; rw [Except.ok.injEq,eq_comm])

-- spec: ops.statement.value
theorem leaves_variable (s : S) :
    (stage c ty .ignore (variableRead V S F)).check s =
      .ok ⟨⟨⟨.normal .unit,s⟩,[]⟩,[]⟩ :=
  (Stage.accepts ..).mpr ⟨(fun eq => by cases eq),_,rfl,.unit,rfl⟩

end Reference.Validity.StmtRun
