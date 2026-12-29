import Reference.Validity.ElideRun
import Reference.Validity.ScopeEnd

/-! Only run the deletion pass on the result of the ordinary typing, ownership and borrowing checks. Instantiate that interface with the Core end rule to expose the cases where a hold or an outstanding linear obligation survives at a zero-payload site. -/
namespace Reference.Validity.ElidePipeline
open ElideBody ElideGraph ElideCode

-- spec: fn.erase erase.phantom
structure Input where
  ds : Program
  ops : List Source

variable (p : Policy)

-- spec: fn.erase erase.phantom
def Lowered (i : Input) (o : List Target) :=
  Valid p i.ds i.ds ∧ ProgramOf i.ds i.ops o

-- spec: fn.erase erase.phantom
def lower (i : Input) : Except Unit (List Target) := do
  let ds ← check p i.ds
  .ok (compile ds i.ops)

-- spec: fn.erase erase.phantom
theorem lowered (i : Input) (o : List Target) : lower p i = .ok o ↔ Lowered p i o := by
  rw [lower,bind_ok]
  simp only [checked,Except.ok.injEq,compiled]
  constructor
  · rintro ⟨_,h,m⟩
    cases h.1
    exact ⟨h,m⟩
  · rintro ⟨h,m⟩; exact ⟨_,h,m⟩

-- spec: fn.erase erase.phantom
def stage := Stage.ofDecision (lower p) (Lowered p) (lowered p)

variable {I E : Type} (pre : Stage I Input E)

-- spec: fn.erase erase.phantom
def pipeline := pre.thenDo (stage p)

-- spec: fn.erase erase.phantom
theorem composed (x : I) (o : List Target) :
    (pipeline p pre).check x = .ok o ↔
      ∃ i, pre.valid x i ∧ Valid p i.ds i.ds ∧ ProgramOf i.ds i.ops o :=
  (pipeline p pre).accepts ..

-- spec: fn.erase erase.phantom
theorem prior (bad : pre.rejects x e) :
    (pipeline p pre).check x = .error (.inl e) :=
  ((pipeline p pre).errors ..).mpr bad

-- spec: fn.erase erase.phantom
theorem effects (step : Target → S → Except F S) (ok : pre.valid x i)
    (h : (pipeline p pre).check x = .ok o) (s : S) (t : Except F S) :
    ElideRun.run step o s = t ↔ ElideRun.Runs p i.ds step i.ops s t := by
  obtain ⟨j,hj,hg,hc⟩ := (composed ..).mp h
  cases pre.unique ok hj
  exact ElideRun.preserved p _ step ((accepts ..).mpr hg)
    (((ElideCode.stage _).accepts ..).mpr hc) s t

variable (V : Type) (n : Nat) (i : Input)

-- spec: fn.erase erase.phantom core.check.end
def finish (g : ScopeEnd.Frame V) : Except Unit Input :=
  (ScopeEnd.finish n g).map fun _ => i

-- spec: fn.erase erase.phantom core.check.end
def Ended (g : ScopeEnd.Frame V) (j : Input) :=
  ScopeEnd.Ends n g (ScopeEnd.remove g n) ∧ i = j

-- spec: fn.erase erase.phantom core.check.end
theorem finished (g : ScopeEnd.Frame V) (j : Input) :
    finish V n i g = .ok j ↔ Ended V n i g j := by
  cases h : ScopeEnd.finish n g with
  | error e =>
    have bad : ¬ ScopeEnd.Ends n g (ScopeEnd.remove g n) := by
      rw [← ScopeEnd.finished,h]; intro a; cases a
    simp [finish,Ended,h,Except.map,bad]
  | ok a =>
    have end_ := (ScopeEnd.finished ..).mp h
    cases end_.2.2
    simp [finish,Ended,h,Except.map,end_]

-- spec: fn.erase erase.phantom core.check.end
def owner := Stage.ofDecision (finish V n i) (Ended V n i) (finished V n i)

-- spec: fn.erase erase.phantom core.check.end
def endStage := pipeline p (owner V n i)

-- spec: fn.erase erase.phantom core.check.end
theorem held (g : ScopeEnd.Frame V) (h : ScopeEnd.Hold) (m : h ∈ g.holds) :
    (endStage p V h.root i).check g = .error (.inl ()) := by
  apply prior
  rintro ⟨_,⟨_,free,_⟩,_⟩
  exact free h m rfl

-- spec: fn.erase erase.phantom core.check.end core.ghost.linear
theorem outstanding (g : ScopeEnd.Frame V) (mem : g.locals n = some (.whole .linear v)) :
    (endStage p V n i).check g = .error (.inl ()) := by
  apply prior
  rintro ⟨_,⟨⟨a,m,clean⟩,_⟩,_⟩
  rw [mem] at m
  cases m
  cases clean

-- spec: fn.erase erase.phantom core.check.end core.ghost.linear
theorem consumed (g : ScopeEnd.Frame V) (mem : g.locals n = some .moved)
    (clear : ∀ h ∈ g.holds, h.root ≠ n) (ok : Valid p i.ds i.ds) :
    (endStage p V n i).check g = .ok (compile i.ds i.ops) := by
  exact (composed ..).mpr ⟨i,⟨⟨⟨_,mem,.moved⟩,clear,rfl⟩,rfl⟩,ok,(compiled ..).mp rfl⟩

end Reference.Validity.ElidePipeline
