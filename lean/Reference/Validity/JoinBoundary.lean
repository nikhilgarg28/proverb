import Reference.Validity.JoinHead

/-! A boundary keeps the symbolic context separate from the actual
substitutions at the jumps. The continuation cannot inspect one path's
terms, or demand the same witness term at different jumps. -/
namespace Reference.Validity.JoinBoundary
open JoinFrame JoinJump JoinHead JoinArguments

variable {S : Type} (check : Checker S) (layout : Layout) (frame : Frame) (sig : Signature)

-- spec: core.check.join core.check.loop
structure Result (S : Type) where
  context : Context
  actual : List (List Term × S)

-- spec: core.check.join core.check.loop
def accept (js : List (Jump S)) : Except Unit (Result S) := do
  let ctx ← form layout sig
  let actual ← js.mapM (jump check frame sig)
  return ⟨ctx,actual⟩

-- spec: core.check.join core.check.loop
def Valid (js : List (Jump S)) (r : Result S) :=
  Forms layout sig r.context ∧ Each (Admits check frame sig) js r.actual

-- spec: core.check.join core.check.loop
theorem accepted (js : List (Jump S)) (r : Result S) :
    accept check layout frame sig js = .ok r ↔ Valid check layout frame sig js r := by
  have all := traverse _ _ js (fun j _ => admitted check frame sig j)
  simp only [accept,bind_ok,formed,all,pure,Except.pure,Except.ok.injEq,Valid]
  constructor
  · rintro ⟨_,a,_,b,rfl⟩; exact ⟨a,b⟩
  · rintro ⟨a,b⟩; exact ⟨_,a,_,b,rfl⟩

-- spec: core.check.join core.check.loop
def stage : Stage (List (Jump S)) (Result S) Unit :=
  Stage.ofDecision (accept check layout frame sig) (Valid check layout frame sig)
    (accepted check layout frame sig)

-- spec: core.check.join core.check.loop
theorem witnesses (js : List (Jump S)) :
    (∃ r, Valid check layout frame sig js r) ↔
      (∃ ctx, Forms layout sig ctx) ∧ ∀ j ∈ js, ∃ out, Admits check frame sig j out := by
  constructor
  · rintro ⟨r,a,b⟩
    refine ⟨⟨_,a⟩,?_⟩
    clear a
    generalize r.actual = rows at b
    induction b with
    | nil => simp
    | cons step _ ih => exact List.forall_mem_cons.mpr ⟨⟨_,step⟩,ih⟩
  · rintro ⟨⟨ctx,forms⟩,all⟩
    suffices ∃ rows, Each (Admits check frame sig) js rows by
      obtain ⟨rows,e⟩ := this
      exact ⟨⟨ctx,rows⟩,forms,e⟩
    induction js with
    | nil => exact ⟨[],.nil⟩
    | cons j js ih =>
      obtain ⟨⟨out,h⟩,t⟩ := List.forall_mem_cons.mp all
      obtain ⟨rs,g⟩ := ih t
      exact ⟨out::rs,.cons h g⟩

-- spec: core.check.join core.check.loop
theorem per_jump (h : Valid check layout frame sig js r) {i : Nat} (m : js[i]? = some j) :
    ∃ out, r.actual[i]? = some out ∧ Admits check frame sig j out := by
  obtain ⟨_,b⟩ := h
  generalize r.actual = rows at *
  induction b generalizing i with
  | nil => simp at m
  | cons step _ ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at m
      cases m; exact ⟨_,rfl,step⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at m ⊢
      exact ih m

-- spec: core.check.join core.check.loop
theorem uniform (a : Valid check layout frame sig xs x) (b : Valid check layout frame sig ys y) :
    x.context = y.context :=
  (JoinHead.stage layout).unique a.1 b.1

-- spec: core.check.join core.check.loop
theorem reorder (m : ∀ j, j ∈ xs ↔ j ∈ ys) :
    (∃ r, Valid check layout frame sig xs r) ↔ (∃ r, Valid check layout frame sig ys r) := by
  simp only [witnesses,m]

-- spec: core.check.join core.check.loop
theorem excluded (m : j ∈ js) (bad : jump check frame sig j = .error ()) :
    accept check layout frame sig js = .error () := by
  cases h : accept check layout frame sig js with
  | error => rfl
  | ok r =>
    obtain ⟨_,ok⟩ := ((witnesses ..).mp ⟨r,(accepted ..).mp h⟩).2 j m
    rw [← admitted,bad] at ok
    cases ok

end Reference.Validity.JoinBoundary
