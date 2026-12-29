import Reference.Validity.StmtPaths
import Reference.Validity.StmtGate

/-! Run the written-type gate once for the whole expression, then check all typed continuations with the ordinary cleanup judgment. A generic type remains generic at this boundary even if every known caller chooses unit. -/
namespace Reference.Validity.StmtCheck
open StmtUse StmtGate CleanupRun

-- spec: ops.statement.value ops.statement.result
structure Input (V S : Type) where
  written : Written
  paths : List (Path V S)

variable {V S : Type} (c : Calls V S) (p : Site)

-- spec: ops.statement.value ops.statement.result
def Valid (x : Input V S) (ys : List (Output V S)) :=
  (p = .runningSemi → Allowed x.written) ∧
    Each (StmtUse.Valid c (position p)) x.paths ys

-- spec: ops.statement.value ops.statement.result
def check (x : Input V S) : Except Unit (List (Output V S)) := do
  let pos ← (StmtGate.stage x.written).check p
  (StmtPaths.stage c pos).check x.paths

-- spec: ops.statement.value ops.statement.result
theorem checked (x : Input V S) (ys : List (Output V S)) :
    check c p x = .ok ys ↔ Valid c p x ys := by
  rw [check,bind_ok]
  constructor
  · rintro ⟨pos,g,h⟩
    obtain ⟨a,rfl⟩ := ((StmtGate.stage _).accepts ..).mp g
    exact ⟨a,(Stage.accepts ..).mp h⟩
  · rintro ⟨g,h⟩
    exact ⟨_,((StmtGate.stage _).accepts ..).mpr ⟨g,rfl⟩,((StmtPaths.stage _ _).accepts ..).mpr h⟩

-- spec: ops.statement.value ops.statement.result
def stage := Stage.ofDecision (check c p) (Valid c p) (checked c p)

-- spec: ops.statement.value ops.statement.result
theorem every (x : Input V S) :
    (∃ ys, (stage c p).check x = .ok ys) ↔
    (p = .runningSemi → Allowed x.written) ∧
    ∀ a ∈ x.paths, ∃ b, StmtUse.Valid c (position p) a b := by
  rw [← StmtPaths.total]
  simp only [Stage.accepts]
  exact ⟨fun ⟨ys,g,h⟩ => ⟨g,ys,h⟩,fun ⟨g,ys,h⟩ => ⟨ys,g,h⟩⟩

-- spec: ops.statement.value ops.statement.result
theorem wrong_type (bad : ¬ Allowed t) (xs : List (Path V S)) :
    (stage c .runningSemi).check ⟨t,xs⟩ = .error () := by
  rw [Stage.errors]
  exact fun ⟨_,h,_⟩ => bad (h rfl)

-- spec: ops.statement.value ops.statement.result
theorem intentional (x : Input V S) (ys : List (Output V S)) :
    (stage c .ignore).check x = .ok ys ↔ (StmtPaths.stage c .semi).check x.paths = .ok ys := by
  rw [Stage.accepts,Stage.accepts]
  exact ⟨And.right,fun h => ⟨(fun eq => by cases eq),h⟩⟩

-- spec: ops.statement.value ops.statement.result
theorem same_cleanup (t : Written) (ok : Allowed t) (paths : List (Path V S)) :
    (stage c .runningSemi).check ⟨t,paths⟩ = (stage c .ignore).check ⟨t,paths⟩ := by
  have pass : (StmtGate.stage t).check .runningSemi = .ok .semi :=
    (Stage.accepts ..).mpr ⟨fun _ => ok,rfl⟩
  change (check c _ _).mapError _ = (check c _ _).mapError _
  unfold check
  simp only [pass,StmtGate.intentional]

-- spec: ops.statement.value ops.statement.result values.drop.discharges
theorem linear (discard : position p = .semi) (x : Input V S)
    (m : Path.mk (.normal (.data v .linear)) s ∈ x.paths) :
    (stage c p).check x = .error () := by
  rw [Stage.errors]
  rintro ⟨_,_,h⟩
  rw [discard] at h
  exact (StmtPaths.stage c .semi).exclusive h
    (((StmtPaths.stage c .semi).errors ..).mp (StmtPaths.linear c m))

-- spec: ops.statement.value ops.statement.result
theorem proof (v : V) (s : S) :
    (stage c .runningSemi).check ⟨.proof,[⟨.normal (.data v .plain),s⟩]⟩ =
      .ok [⟨⟨.normal .unit,s⟩,[.plain v]⟩] :=
  ((stage c .runningSemi).accepts ..).mpr
    ⟨fun _ => .proof,.cons (.release .trivial (.plain .nil)) .nil⟩

-- spec: ops.statement.result
theorem bare (x : Input V S) :
    (∃ ys, (stage c .bare).check x = .ok ys) ↔ ∀ a ∈ x.paths, StmtPaths.UnitWhenNormal a := by
  rw [← StmtPaths.bare c,every,StmtPaths.total]
  exact ⟨And.right,fun h => ⟨(fun eq => by cases eq),h⟩⟩

-- spec: ops.statement.result
theorem tail (x : Input V S) :
    (stage c .tail).check x = .ok (x.paths.map fun a => ⟨a,[]⟩) :=
  ((stage c .tail).accepts ..).mpr
    ⟨(fun eq => by cases eq),((StmtPaths.stage c .tail).accepts ..).mp (StmtPaths.tail ..)⟩

end Reference.Validity.StmtCheck
