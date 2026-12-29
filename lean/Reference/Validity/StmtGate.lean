import Reference.Validity.StmtUse
import Reference.Validity.TupleClass

/-! Written result type before monomorphization. Tuple fields retain their separate declared classes. The ordinary cleanup and linearity test follows this syntax decision even for an intentional discard. -/
namespace Reference.Validity.StmtGate
open StmtUse TupleReads

-- spec: ops.statement.value
inductive Written where
  | unit | never | proof
  | tuple (parts : List Field)
  | param (id : Nat)
  | permission
  | other

-- spec: ops.statement.value
inductive Allowed : Written → Prop where
  | unit : Allowed .unit
  | never : Allowed .never
  | proof : Allowed .proof
  | tuple : (∀ x ∈ xs, x.kind = .proof) → Allowed (.tuple xs)

-- spec: ops.statement.value
def proofPart (x : Field) : Bool :=
  match x.kind with
  | .proof => true
  | _ => false

-- spec: ops.statement.value
theorem proof_part (x : Field) : proofPart x = true ↔ x.kind = .proof := by
  unfold proofPart
  cases x.kind <;> simp

-- spec: ops.statement.value
def allowed : Written → Bool
  | .unit | .never | .proof => true
  | .tuple xs => xs.all proofPart
  | _ => false

-- spec: ops.statement.value
theorem classified (ty : Written) : allowed ty = true ↔ Allowed ty := by
  constructor
  · cases ty <;> intro h
    case tuple =>
      apply Allowed.tuple
      exact fun _ m => (proof_part _).mp ((List.all_eq_true.mp h) _ m)
    all_goals first | constructor | cases h
  · intro h
    cases h with
    | tuple ok => exact List.all_eq_true.mpr fun _ m => (proof_part _).mpr (ok _ m)
    | _ => rfl

-- spec: ops.statement.value types.class.copy.param
theorem proofs_copy (copy : Field → Bool) (ok : Allowed (.tuple xs)) :
    TupleClass.Copyable copy xs := by
  cases ok with
  | tuple all =>
    rw [← TupleClass.copy,List.all_eq_true]
    exact fun x h => (TupleClass.proof copy [] [] (all x h)).1

-- spec: ops.statement.value ops.statement.result
inductive Site where
  | bare | tail | runningSemi | logicSemi | ignore

-- spec: ops.statement.value ops.statement.result
def position : Site → Position
  | .bare => .bare
  | .tail => .tail
  | .runningSemi | .logicSemi | .ignore => .semi

-- spec: ops.statement.value ops.statement.result
def Valid (p : Site) (t : Written) (q : Position) :=
  (p = .runningSemi → Allowed t) ∧ q = position p

-- spec: ops.statement.value ops.statement.result
def read (t : Written) : Site → Except Unit Position
  | .runningSemi => if allowed t then .ok .semi else .error ()
  | .bare => .ok .bare
  | .tail => .ok .tail
  | .logicSemi | .ignore => .ok .semi

-- spec: ops.statement.value ops.statement.result
theorem read_iff (t : Written) (p : Site) (q : Position) :
    read t p = .ok q ↔ Valid p t q := by
  cases p with
  | runningSemi =>
    rw [read,guard_success,classified]
    simp [Valid,position,eq_comm]
  | _ => simp [read,Valid,position,eq_comm]

-- spec: ops.statement.value ops.statement.result
def stage (t : Written) := Stage.ofDecision (read t) (fun p => Valid p t) (read_iff t)

-- spec: ops.statement.value
theorem generic (n : Nat) : (stage (.param n)).check .runningSemi = .error () := rfl

-- spec: ops.statement.value
theorem mixed (h : x ∈ xs) (bad : x.kind ≠ .proof) :
    (stage (.tuple xs)).check .runningSemi = .error () := by
  rw [Stage.errors]
  rintro ⟨_,ok,_⟩
  cases ok rfl with
  | tuple all => exact bad (all x h)

-- spec: ops.statement.value
theorem intentional (t : Written) : (stage t).check .ignore = .ok .semi := rfl

end Reference.Validity.StmtGate
