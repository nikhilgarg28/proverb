import Reference.Validity.CoreDrop

/-! Resolve every nonplain site to a Core primitive. A value includes
its static type and dictionary context. A supplied site may denote a
supplied concrete implementation or the class dictionary at a parameter. -/
namespace Reference.Validity.DropAgreement
open CoreDrop DropStatus CleanupRun FieldCleanup

-- spec: core.ctx.drop values.drop.call
inductive Provider where
  | concrete (contract : Contract)
  | unmarked (key : Nat)
  | marked (key : Nat) (contract : Contract)

-- spec: core.ctx.drop values.drop.call
def source : Provider → Source
  | .concrete c => .concrete .derived (some c)
  | .unmarked k => .unmarked k
  | .marked k c => .marked k (some c)

-- spec: core.ctx.drop values.drop.call
def route : Provider → Route
  | .concrete c => .supplied c
  | .unmarked k => .dictionary k empty
  | .marked k c => .dictionary k c

-- spec: core.ctx.drop values.drop.call
theorem dispatched (p : Provider) : Selects (source p) (route p) ∧
    kind (route p) = .supplied := by
  cases p <;> exact ⟨(selected ..).mp rfl,rfl⟩

variable {V S : Type} (invoke : Invoke V S) (own : V → Contract) (inst : V → Provider)

-- spec: core.ctx.drop values.drop.call
def calls : Calls V S :=
  ⟨fun v => invoke (.written (own v)) v,fun v => invoke (route (inst v)) v⟩

-- spec: core.ctx.drop values.drop.call values.drop.fields
inductive Sequence : List (Site V) → S → S → Prop where
  | done : Sequence [] s s
  | erase : Sequence xs s t → Sequence (.plain v :: xs) s t
  | written :
      execute invoke s (.concrete .written (some (own v))) (.whole .own v) =
        .ok ⟨.written (own v),v,.moved,u⟩ →
      Sequence xs u t → Sequence (.own v :: xs) s t
  | supplied :
      execute invoke s (source (inst v)) (.whole .supplied v) =
        .ok ⟨route (inst v),v,.moved,u⟩ →
      Sequence xs u t → Sequence (.supplied v :: xs) s t

-- spec: core.ctx.drop values.drop.call values.drop.fields
theorem same (xs : List (Site V)) (s t : S) :
    Run (calls invoke own inst) xs s t ↔ Sequence invoke own inst xs s t := by
  constructor
  · intro h
    induction h with
    | nil => exact .done
    | plain _ tail => exact .erase tail
    | own h _ tail => exact .written ((executed ..).mpr ⟨.written,rfl,rfl,h⟩) tail
    | @supplied v _ _ _ _ h _ tail =>
      have step := dispatched (inst v)
      refine .supplied ((executed ..).mpr ⟨step.1,?_,rfl,h⟩) tail
      exact congrArg (fun d => ScopeEnd.Tree.whole d v) step.2.symm
  · intro h
    induction h with
    | done => exact .nil
    | erase _ tail => exact .plain tail
    | written h _ tail => exact .own ((executed ..).mp h).2.2.2 tail
    | supplied h _ tail => exact .supplied ((executed ..).mp h).2.2.2 tail

-- spec: core.ctx.drop values.drop.fields values.drop.fields-out values.drop.call
theorem checked (s : S) (self : DropFields.Receiver V) (out : List (Site V) × S) :
    DropFields.finish (calls invoke own inst) s self = .ok out ↔
    DropFields.Ordered self out.1 ∧ Sequence invoke own inst out.1 s out.2 := by
  rw [DropFields.finished,same]

-- spec: core.ctx.drop values.drop.fields values.drop.call
theorem deterministic {xs : List (Site V)}
    (left : Sequence invoke own inst xs s t) (right : Sequence invoke own inst xs s u) :
    t = u := by
  have a := (stepped ..).mpr ((same ..).mpr left)
  have b := (stepped ..).mpr ((same ..).mpr right)
  exact Except.ok.inj (a.symm.trans b)

end Reference.Validity.DropAgreement
