import Reference.OwnedInput

/-! Inject faults after lowering, outside the Core check. -/
namespace Reference.Owned.Mutations
open Proverb.CoreSpec Shared.Sample

inductive Bug where
  | movedField | missingBranch | reversed
  deriving Repr, BEq

abbrev Code := Stmt Term SortOf

-- Keep the temporary declarations and continuation structure emitted by
-- lowering. For the reversal only exchange the two cleanup operands.
def plant (bug : Bug) : Nat → Code → Option Code
  | 0, _ => none
  | n+1, b => do
    match b with
    | .var x t (.assign p (.call f [.val (.move q)] ls bs ps) (.endE y k)) =>
      let .fn g := f.callee | none
      if !g.startsWith "$drop." then
        return .var x t (.assign p (.call f [.val (.move q)] ls bs ps) (.endE y (← plant bug n k)))
      let wrap := fun a next => Stmt.var x t (.assign p (.call f [.val (.move a)] ls bs ps) (.endE y next))
      match bug with
      | .missingBranch => return k
      | .movedField =>
        let .field root "b" := q | none
        return wrap (.field root "a") k
      | .reversed =>
        let .var u ty (.assign d (.call h [.val (.move r)] l z a) (.endE e rest)) := k | none
        return wrap r (.var u ty (.assign d (.call h [.val (.move q)] l z a) (.endE e rest)))
    | .case o h [("true",xs,left),("false",ys,right)] =>
      return .case o h [("true",xs,← plant bug n left),("false",ys,right)]
    | .join j l ps k s => return .join j l ps k (← plant bug n s)
    | .unpack p k => return .unpack p (← plant bug n k)
    | .var x t k => return .var x t (← plant bug n k)
    | .assign p r k => return .assign p r (← plant bug n k)
    | .endE x k => return .endE x (← plant bug n k)
    | _ => none

end Reference.Owned.Mutations

namespace Reference.Owned.Mutations
open Proverb.CoreSpec Shared.Sample

def tags (events : List Event) : List Nat :=
  events.filterMap fun
    | .drop i .. => some i.serial
    | _ => none

/-- Replay the changed body with the same caller. The machine receives
the mutation even when the executable Core checker would reject it. -/
def exercise (bug : Bug) (p : Kernel.Program) (x : Shared.Input) (caller : Owned.Body) :
    Except String String := do
  let K := logicFor x.world
  let .accept original := (Shared.program K search x).result | throw "original lowering"
  let some changed := plant bug 100 original | throw "mutation did not apply"
  let changedBody ← Input.body 1000 changed
  let q := {p with bodies := ("f",changedBody)::p.bodies.filter (·.1 != "f")}
  let initial : Machine := {pc := .exec caller}
  let .ok (.returned _ good) := run p initial 1000 | throw "original execution"
  let altered ← (run q initial 1000).mapError (·.form)
  let observed ← match bug,altered with
    | .movedField,.stuck ⟨_,.dropMoved⟩ => pure "DropMoved"
    | .missingBranch,.stuck ⟨_,.missingDrop _⟩ => pure "MissingDrop"
    | .reversed,.returned _ bad => do
      unless (tags good).length == 2 && tags good != tags bad && tags bad == (tags good).reverse do
        throw "expected exactly two drops in reverse order"
      pure "reversed trace"
    | _,.stuck f => throw s!"wrong fault {repr f}"
    | _,_ => throw "mutation missed"
  let verdict := match checkFn K (Shared.declarations K x.world) (oracle x.world)
      (x.header.sig K) changed with
    | .ok _ => "accepted"
    | .error err => toString err
  return s!"{repr bug}: {observed}, checker: {verdict}"

end Reference.Owned.Mutations
