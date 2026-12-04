import Proverb.TypedPostconditionLitmus

open Proverb Proverb.TypedPostcondition

private def require (name : String) (test : Bool) : IO Unit :=
  unless test do throw (IO.userError name)

/-- Explicit capture uses the same current place model as an implicit read.
    These source point controls exercise the model independently of the parser. -/
def main : IO Unit := do
  let declaration := TypedPostconditionLitmus.identity
  let f := {declaration with body := some (blk [
    .var "value" (.int 32),
    .assign (.loc "value") (.use (.move (.loc "n"))),
    .assign (.loc "value") (.use (.nat 42)),
    .ret (.move (.loc "value")) []])}
  let .ok plan := obligationPlan [f] f declaration.typedPostcondition.get!
    | throw (IO.userError "missing capture plan")
  let after (path : StatementPath) := plan.plan.points.find? fun (b, _) =>
    b.path == path && b.phase == .after
  let some (_, unassigned) := after [.seqLeft] | throw (IO.userError "missing declaration point")
  let some (_, moved) := after [.seqRight,.seqLeft] | throw (IO.userError "missing move point")
  let some (_, updated) := after [.seqRight,.seqRight,.seqLeft] | throw (IO.userError "missing write point")
  require "an uninitialized place has no explicit model" (!(unassigned.capture "value").isOk)
  require "a moved place cannot be captured again" (!(moved.capture "n").isOk)
  require "capturing the new owner observes the original input" ((moved.capture "value").toOption == some (.bound 0))
  require "a capture after a write observes the new value" ((updated.capture "value").toOption == some (.nat "42"))
  require "writing the place cannot change a saved value or its entry model"
    ((moved.capture "value").toOption == updated.entryInputs.lookup "n")
  IO.println "explicit model captures: selected values, moves, uninitialized places and versioned writes passed"
