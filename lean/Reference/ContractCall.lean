import Reference.FinishLogic

/-! Proof slots at a resolved monomorphic call. The caller supplies a
checked declaration environment and the same Flow used by the stages.
Proofs refer to immutable terms in Flow.logic, never to mutable slots. -/
namespace Reference.Shared.Contract
open Proverb.CoreSpec

inductive Stop where
  | rejected (rule : String)
  | gap (rule : String)
  | unspecified (question : String)
  deriving Repr, DecidableEq

abbrev Outcome := Except Stop

/-- No list, a complete positional list, or a partial list by label.
Names here have already been resolved. Anonymous slots have internal
names and cannot be selected by source labels. -/
inductive Slots (α : Type) where
  | omitted
  | positional (xs : List α)
  | named (xs : List (String × α))

-- spec: fn.contract.explicit fn.contract.explicit.named
def align {α} (names : List String) (slots : Slots α) : Outcome (List (Option α)) := do
  match slots with
  | .omitted => return names.map fun _ => none
  | .positional xs =>
    unless xs.length == names.length do throw (.rejected "fn.contract.explicit")
    return xs.map some
  | .named xs =>
    unless (xs.map Prod.fst).Nodup && xs.all (fun e => names.contains e.1) do
      throw (.rejected "fn.contract.explicit.named")
    return names.map (xs.lookup ·)

inductive Proof (T : Type) where
  | written (term : T)
  | hole

variable {T L : Type} [DecidableEq T]

/-- Missing support is distinct from exhausted search. A counterexample
decides the goal. A missing arithmetic backend does not. -/
-- spec: logic.hole logic.hole.fact
def discharge (O : Oracle T L) (s : Search T L) (flow : Flow T L)
    (goal : L) (proof : Proof T) : Outcome T := do
  let ctx := flow.logic
  unless O.proofType ctx goal do throw (.gap "fn.contract.entries")
  match proof with
  | .written term =>
    unless O.hasType ctx term goal do throw (.rejected "fn.contract.discharge")
    return term
  | .hole =>
    let some term := s.fact ctx goal <|> s.compute goal <|> s.linear ctx goal
      | if s.counter s.world ctx goal then throw (.rejected "logic.hole")
        else throw (.gap "logic.hole.linear")
    unless O.hasType ctx term goal do throw (.gap "invalid proof candidate")
    return term

structure CheckedCall (T L : Type) where
  code : RVal T L
  result : T
  after : Flow T L
  gen : Gen T L

private def checked {α} : Chk α → Outcome α
  | .ok a => .ok a
  | .error e => .error (.rejected e.rule)

/-- Use Core's argument walk to capture the actual versions. Resolve
evidence in order, then replay the emitted call from the original state
and name supply. Only this replay can introduce a result or postcondition.
The caller chooses a fresh site id for anonymous result proofs. -/
-- spec: fn.contract.discharge fn.contract.scope
def call [DecidableEq L] (K : Logic T L) (D : Decls T L) (O : Oracle T L) (s : Search T L)
    (before : Flow T L) (gen : Gen T L) (site fnName : String) (actual : List (Operand T L))
    (supplied : Slots (Proof T)) (binds : Slots String) : Outcome (CheckedCall T L) := do
  let some sig := D.sig (.fn fnName) [] | throw (.rejected "core.check.call")
  let .owned dest := sig.ret | throw (.gap "fn.contract.release")
  unless sig.typeParams.isEmpty && sig.generic.isEmpty && sig.results == 0 &&
      sig.params.all (fun p => p.2.1 == .val) do throw (.gap "fn.contract.modes")
  let slots ← align (sig.needs.map (·.name)) supplied
  let outputs ← align (sig.gives.map Prod.fst) binds
  let names := outputs.zipIdx.map fun (name,i) => name.getD s!"$post.{site}.{i}"
  let args := actual.map Arg.val
  let (flow,inst,_,_,_) ← checked ((Proverb.CoreSpec.args K D O before args sig.params {}).run' gen)
  let mut σ := inst
  let mut terms := #[]
  for (q,slot) in sig.needs.zip slots do
    let t ← discharge O s flow (K.subst σ q.ty) (slot.getD .hole)
    terms := terms.push (LArg.term t)
    σ := σ.bind q.name t
  let code := RVal.call {callee := .fn fnName} args terms.toList names []
  let ((_,result,after),next) ← checked ((rval K D O before dest code).run gen)
  for name in names do
    let some ty := after.logic.lookup name | throw (.gap "missing call result")
    unless O.proofType after.logic ty do throw (.gap "fn.contract.entries")
  return ⟨code,result,after,next⟩

end Reference.Shared.Contract
