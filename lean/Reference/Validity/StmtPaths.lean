import Reference.Validity.StmtUse

/-! Branch checking visits every written alternative. A normal result supplies the continuation or exits the block. A non-arriving edge imposes no unit constraint. Append preserves the path order, allowing independent checks of both sides of a branch. -/
namespace Reference.Validity.StmtPaths
open StmtUse CleanupRun

variable {V S : Type} (c : Calls V S) (p : Position)

-- spec: ops.statement.result
def check (xs : List (Path V S)) := xs.mapM (StmtUse.check c p)

-- spec: ops.statement.result
theorem checked (xs : List (Path V S)) (ys : List (Output V S)) :
    check c p xs = .ok ys ↔ Each (Valid c p) xs ys :=
  traverse _ _ _ (fun _ _ _ => StmtUse.checked ..) _

-- spec: ops.statement.result
def stage := Stage.ofDecision (check c p) (Each (Valid c p)) (checked c p)

-- spec: ops.statement.result
theorem split (xs ys : List (Path V S)) (zs : List (Output V S)) :
    (stage c p).check (xs ++ ys) = .ok zs ↔
      ∃ us vs, Each (Valid c p) xs us ∧ Each (Valid c p) ys vs ∧ zs = us ++ vs := by
  rw [Stage.accepts]
  change Each (Valid c p) _ _ ↔ _
  induction xs generalizing zs with
  | nil =>
    constructor
    · exact fun h => ⟨[],_,.nil,h,rfl⟩
    · rintro ⟨_,_,a,b,rfl⟩; cases a; exact b
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | cons first rest =>
        obtain ⟨_,_,l,r,rfl⟩ := (ih _).mp rest
        exact ⟨_::_,_,.cons first l,r,rfl⟩
    · rintro ⟨_,_,l,r,rfl⟩
      cases l with
      | cons first rest => exact .cons first ((ih _).mpr ⟨_,_,rest,r,rfl⟩)

-- spec: ops.statement.result
theorem each (ok : (stage c p).check xs = .ok ys) (m : x ∈ xs) :
    ∃ y ∈ ys, Valid c p x y := by
  have all : Each (Valid c p) xs ys := ((stage c p).accepts ..).mp ok
  clear ok
  induction all with
  | nil => cases m
  | cons one _ ih =>
    rcases List.mem_cons.mp m with rfl|mem
    · exact ⟨_,.head _,one⟩
    · obtain ⟨y,n,h⟩ := ih mem
      exact ⟨y,.tail _ n,h⟩

-- spec: ops.statement.result
theorem total (xs : List (Path V S)) :
    (∃ ys, (stage c p).check xs = .ok ys) ↔
      ∀ x ∈ xs, ∃ y, Valid c p x y := by
  constructor
  · rintro ⟨_,ok⟩ x m
    obtain ⟨y,_,h⟩ := each c p ok m
    exact ⟨y,h⟩
  · intro all
    induction xs with
    | nil => exact ⟨[],((stage c p).accepts ..).mpr .nil⟩
    | cons x xs ih =>
      obtain ⟨y,h⟩ := all _ (.head _)
      obtain ⟨ys,ok⟩ := ih (fun z m => all z (.tail _ m))
      exact ⟨y::ys,((stage c p).accepts ..).mpr (.cons h (((stage c p).accepts ..).mp ok))⟩

-- spec: ops.statement.result
def UnitWhenNormal (x : Path V S) := ∀ v, x.result = .normal v → v = .unit

-- spec: ops.statement.result
theorem bare (xs : List (Path V S)) :
    (∃ ys, (stage c .bare).check xs = .ok ys) ↔ ∀ x ∈ xs, UnitWhenNormal x := by
  rw [total]
  constructor
  · intro h x m
    obtain ⟨y,ok⟩ := h x m
    cases ok <;> intro v eq <;> cases eq; rfl
  · rintro h ⟨n|v,s⟩ m
    · exact ⟨_,.exits⟩
    · cases h _ m v rfl
      exact ⟨_,.bare⟩

-- spec: ops.statement.result
theorem tail (xs : List (Path V S)) :
    (stage c .tail).check xs = .ok (xs.map fun x => ⟨x,[]⟩) := by
  rw [Stage.accepts]
  change Each (Valid c .tail) _ _
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rcases x with ⟨_|_,_⟩
    · exact .cons .exits ih
    · exact .cons .tail ih

-- spec: ops.statement.result values.drop.discharges
theorem linear (mem : Path.mk (.normal (.data v .linear)) s ∈ xs) :
    (stage c .semi).check xs = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok⟩
  obtain ⟨_,_,h⟩ := each c .semi (((stage c .semi).accepts ..).mpr ok) mem
  exact ((StmtUse.stage c .semi).exclusive h)
    (((StmtUse.stage c .semi).errors ..).mp (StmtUse.linear ..))

-- spec: ops.statement.result values.drop.call
theorem missing (bad : (c.written v).rejects s ()) (m : Path.mk (.normal (.data v .own)) s ∈ xs) :
    (stage c .semi).check xs = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok⟩
  obtain ⟨_,_,h⟩ := each c .semi (((stage c .semi).accepts ..).mpr ok) m
  cases h with
  | release plan run =>
    cases plan
    cases run with
    | own call _ => exact (c.written v).exclusive call bad

end Reference.Validity.StmtPaths
