import Reference.Validity.StmtExamples

/-! Typed results at the end of a statement sequence. On a normal path the remaining position can be a continuation, a required data result, or a required unit result. Control transfers do not provide a continuation. Every path below has passed the expression and cleanup judgments. -/
namespace Reference.Validity.StmtFinish
open StmtUse StmtGate

-- spec: ops.statement.result
inductive Expect where
  | unit | value | next

variable {V S : Type}

-- spec: ops.statement.result
def arrives (x : Output V S) : Bool :=
  match x.path.result with
  | .normal _ => true
  | .exits _ => false

-- spec: ops.statement.result
def fits (e : Expect) (x : Output V S) : Bool :=
  match e, x.path.result with
  | _, .exits _ | .next, _ | .unit,.normal .unit | .value,.normal (.data ..) => true
  | _,_ => false

-- spec: ops.statement.result
def Fits (e : Expect) (x : Output V S) :=
  (∀ v, x.path.result = .normal v → e = .unit → v = .unit) ∧
  (x.path.result = .normal .unit → e ≠ .value)

-- spec: ops.statement.result
theorem fit (e : Expect) (x : Output V S) : fits e x = true ↔ Fits e x := by
  rcases x with ⟨⟨_|(_|_),_⟩,_⟩ <;> cases e <;> simp [Fits,fits]

-- spec: ops.statement.result ops.reachable
def Valid (e : Expect) (xs ys : List (Output V S)) :=
  (∀ x ∈ xs, Fits e x) ∧
    (e = .next → ∃ x ∈ xs, arrives x = true) ∧ ys = xs

-- spec: ops.statement.result ops.reachable
def finish (e : Expect) (xs : List (Output V S)) : Except Unit (List (Output V S)) :=
  if xs.all (fits e) && (match e with | .next => xs.any arrives | _ => true)
  then .ok xs else .error ()

-- spec: ops.statement.result ops.reachable
theorem finished (e : Expect) (xs ys : List (Output V S)) :
    finish e xs = .ok ys ↔ Valid e xs ys := by
  unfold finish
  rw [guard_success,Except.ok.injEq,eq_comm (a := xs) (b := ys)]
  cases e <;> simp [Valid,List.all_eq_true,List.any_eq_true,fit,and_assoc]

-- spec: ops.statement.result ops.reachable
def stage (V S : Type) (e : Expect) :=
  Stage.ofDecision (finish (V := V) (S := S) e) (Valid e) (finished e)

-- spec: ops.statement.result ops.reachable
def block (c : CleanupRun.Calls V S) (p : Site) (e : Expect) :=
  (StmtCheck.stage c p).thenDo (stage V S e)

-- spec: ops.statement.result ops.reachable
theorem unreachable (xs : List (Output V S)) :
    (stage V S .next).check xs = .error () ↔ ∀ x ∈ xs, arrives x = false := by
  rw [Stage.errors]
  constructor
  · intro h x m
    cases a : arrives x with
    | false => rfl
    | true =>
      exact False.elim (h ⟨xs,(fun y _ => ⟨(fun _ _ eq => by cases eq),
        fun _ eq => by cases eq⟩),(fun _ => ⟨x,m,a⟩),rfl⟩)
  · rintro all ⟨_,_,h,_⟩
    obtain ⟨x,m,t⟩ := h rfl
    rw [all x m] at t
    cases t

-- spec: ops.statement.result
theorem semicolon (c : CleanupRun.Calls V S) (p : Site) (discard : position p = .semi)
    (x : StmtCheck.Input V S) (normal : Path.mk (.normal v) s ∈ x.paths)
    (out : (StmtCheck.stage c p).check x = .ok ys) :
    (block c p .value).check x = .error (.inr ()) := by
  have ok : StmtCheck.Valid c p x ys := (Stage.accepts ..).mp out
  have path := ok.2
  rw [discard] at path
  obtain ⟨y,m,h⟩ := StmtPaths.each c .semi
    (((StmtPaths.stage c .semi).accepts ..).mpr path) normal
  rw [Stage.errors]
  refine ⟨ys,ok,?_⟩
  rintro ⟨_,all,_⟩
  have bad := (all _ m).2
  cases h <;> exact bad rfl rfl

open StmtExamples (calls value)

-- spec: ops.statement.result
theorem proof_end :
    (block calls .logicSemi .value).check ⟨.proof,[value 1]⟩ = .error (.inr ()) :=
  semicolon calls .logicSemi rfl _ (.head _) ((StmtCheck.stage ..).accepts _ _ |>.mpr
    ⟨(fun eq => by cases eq),.cons (.release .trivial (.plain .nil)) .nil⟩)

-- spec: ops.statement.result
theorem data_end :
    (block calls .logicSemi .value).check ⟨.other,[value 1]⟩ = .error (.inr ()) :=
  semicolon calls .logicSemi rfl _ (.head _) ((StmtCheck.stage ..).accepts _ _ |>.mpr
    ⟨(fun eq => by cases eq),.cons (.release .trivial (.plain .nil)) .nil⟩)

-- spec: ops.statement.result
theorem no_result :
    (block calls .bare .value).check ⟨.unit,[⟨.normal .unit,0⟩]⟩ = .error (.inr ()) ∧
    (block calls .bare .value).check ⟨.unit,[⟨.exits 1,0⟩,⟨.normal .unit,0⟩]⟩ =
      .error (.inr ()) := ⟨rfl,rfl⟩

-- spec: ops.statement.result ops.reachable
theorem exits :
    (block calls .bare .next).check ⟨.never,[⟨.exits 1,0⟩,⟨.exits 2,0⟩]⟩ =
      .error (.inr ()) ∧
    (block calls .bare .value).check ⟨.never,[⟨.exits 1,0⟩,⟨.exits 2,0⟩]⟩ =
      .ok [⟨⟨.exits 1,0⟩,[]⟩,⟨⟨.exits 2,0⟩,[]⟩] := ⟨rfl,rfl⟩

end Reference.Validity.StmtFinish
