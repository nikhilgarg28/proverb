import Reference.Validity.StmtCheck
import Reference.Validity.ElideCases
import Reference.Validity.GrantShare
import Reference.Validity.TupleClass

/-! Compare a shared proof-producing call with two such calls, the first followed by a semicolon. The caller already holds the share and the proof. Its permission never moves. This projects only the changed part of the two charter relay examples. -/
namespace Reference.Validity.StmtRelay
open StmtUse GrantShare ElideBody ElideCases

-- spec: ops.statement.result ops.statement.value types.class.copy.param
theorem proof (c : CleanupRun.Calls V S) (v : V) (s : S) (f : TupleReads.Field)
    (kind : f.kind = .proof) (copy : TupleReads.Field → Bool)
    (other : TupleReads.Field → ScopeEnd.Duty) :
    TupleClass.canCopy copy f = true ∧
      (StmtUse.stage c .semi).check ⟨.normal (.data v (TupleClass.duty other f)),s⟩ =
        .ok ⟨⟨.normal .unit,s⟩,[.plain v]⟩ := by
  refine ⟨(TupleClass.proof copy [] [] kind).1,?_⟩
  rw [TupleClass.duty,kind]
  exact ((StmtUse.stage c .semi).accepts ..).mpr (.release .trivial (.plain .nil))

-- spec: ops.statement.result ops.statement.value fn.erase
def header : ElideSlots.Header :=
  ⟨[val 0 .logical,val 1 .logical,⟨2,.shared,.marked 7⟩,val 3 .proof],
    [],[val 4 .proof],[]⟩

-- spec: ops.statement.result ops.statement.value fn.erase perm.deed
def relay (extra : Bool) : Program :=
  let args := header.params.take 3
  let readProof := Action.call .direct 1
  let calls := [readProof,.call .direct 2,.pureOp,.call .direct 3,readProof,readProof]
  [⟨1,true,header,.code [.pureOp]⟩,
   ⟨2,true,⟨args,[],[val 4 .logical],[]⟩,.code [.pureOp]⟩,
   ⟨3,true,⟨args ++ [val 3 .logical,val 4 .proof],[],[],[]⟩,.code []⟩,
   ⟨4,true,header,.code (if extra then readProof::calls else calls)⟩]

-- spec: ops.statement.result ops.statement.value fn.erase perm.deed
theorem erased (extra : Bool) :
    (ElideGraph.stage noneTrusted).check (relay extra) = .ok (relay extra) ∧
    ElideCode.emit (relay extra) (.invoke 0 1 header) = none := by
  cases extra <;> exact ⟨rfl,rfl⟩

variable {R : Type} (ctx : Context R) (pos : GrantShare.Slot)
    (calls : CleanupRun.Calls Nat (Context R)) (witness : Nat)

-- spec: ops.statement.result ops.statement.value perm.deed
def twice : Except Unit (Share R) := do
  let _ ← (GrantShare.stage ctx).check pos
  let p ← (StmtGate.stage .proof).check .runningSemi
  let next ← (StmtUse.stage calls p).check ⟨.normal (.data witness .plain),ctx⟩
  (GrantShare.stage next.path.state).check pos

-- spec: ops.statement.result ops.statement.value perm.deed
theorem same : twice ctx pos calls witness = (GrantShare.stage ctx).check pos := by
  have free : (StmtUse.stage calls .semi).check ⟨.normal (.data witness .plain),ctx⟩ =
      .ok ⟨⟨.normal .unit,ctx⟩,[.plain witness]⟩ :=
    ((StmtUse.stage calls .semi).accepts ..).mpr (.release .trivial (.plain .nil))
  have allowed : (StmtGate.stage .proof).check .runningSemi = .ok .semi := rfl
  unfold twice
  cases h : (GrantShare.stage ctx).check pos with
  | error => rfl
  | ok x =>
    simp only [Bind.bind,Except.bind,allowed,free]
    exact h

-- spec: ops.statement.result ops.statement.value perm.deed
theorem preserved (s : Share R) :
    twice ctx pos calls witness = .ok s ↔ Owns ctx pos s := by
  rw [same]
  exact (GrantShare.stage ctx).accepts ..

-- spec: ops.statement.result ops.statement.value fn.erase perm.deed
theorem extra (s : Share R) (h : Owns ctx pos s) :
    twice ctx pos calls witness = .ok s ∧
    (ElideGraph.stage noneTrusted).check (relay true) = .ok (relay true) ∧
    ElideCode.emit (relay true) (.invoke 0 1 header) = none :=
  ⟨(preserved ..).mpr h,erased true⟩

end Reference.Validity.StmtRelay
