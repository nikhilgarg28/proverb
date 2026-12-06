import Proverb.TypedPostconditionLitmus

open Proverb Proverb.TypedPostcondition

private def require (name : String) (test : Bool) : IO Unit :=
  unless test do throw (IO.userError name)

private def recordEdits : IO Unit := do
  let p : Program := {structs := [{name := "Pair",fields := [("flag",.bool),("n",.int 32)]}]}
  let ty := Ty.named "Pair"
  let m ← IO.ofExcept (RuntimeModel.type p [] ty)
  let post : Proverb.TypedPostcondition := {
    condition := .lam m (.lam m (.lam (.constant "PUnit" [1]) (.constant "True" [])))
    proof := .constant "True.intro" [] }
  let takeFlag := Stmt.assign (.loc "old") (.use (.move (.field "x" "flag")))
  let writeFlag := Stmt.assign (.field "x" "flag") (.use (.bool true))
  let edits := [Stmt.unpack "x",.var "old" .bool,takeFlag,writeFlag,.pack "x"]
  let planFor (ss : List Stmt) :=
    let f : FnDecl := {
      name := "enable"
      params := [{name := "x",mode := .mut,ty}]
      ret := .unit
      body := some (blk (ss ++ [.ret .unit []]))
      typedPostcondition := some post }
    obligationPlan [f] f post (program := p) (control := true)
  let result ← IO.ofExcept (planFor edits)
  let point (i : Nat) : IO PointState := do
    let path := List.replicate i PathStep.seqRight ++ [.seqLeft]
    let some (_,s) := result.plan.points.find? (fun (b,_) => b.path == path && b.phase == .after)
      | throw (IO.userError "missing record edit point")
    return s
  for i in [0,2,3] do
    require "an unpacked record is unavailable even after the last field is filled"
      (!((← point i).capture "x").isOk)
  let (shape,ds) ← IO.ofExcept (RuntimeModel.structModel p [] ty)
  let old ← IO.ofExcept (RuntimeModel.project ds (RuntimeModel.marker shape.origin).1 (.bound 0) 0)
  require "moving the field observes its old value" (((← point 2).capture "old").toOption == some old)
  let packed ← point 4
  require "pack establishes a fresh whole model and preserves the entry value"
    ((packed.capture "x").isOk && (packed.capture "x").toOption != packed.entryInputs.lookup "x"
      && packed.entryInputs.lookup "x" == some (.bound 0))
  for invalid in [[takeFlag,takeFlag,writeFlag],[takeFlag],
                  [.assign (.loc "old") (.use (.copy (.loc "x")))]] do
    require "invalid record edit produced a proof plan"
      (!(planFor ([.unpack "x",.var "old" .bool] ++ invalid ++ [.pack "x"])).isOk)

/-- Explicit capture uses the same current place model as an implicit read.
    These source point controls exercise the model independently of the parser. -/
def main : IO Unit := do
  recordEdits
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
