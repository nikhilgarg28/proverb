import Proverb.EnumLoopLitmus
import Proverb.ProofLoopSource

open Proverb
private def require (message : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError message)
private def get {α} : Except String α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError e)

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  for test in EnumLoopLitmus.tests do
    let checked := checkProgram test.prog (some env)
    require s!"{test.name}: {repr checked}" (checked.isOk == test.accept)
    if test.accept then
      let f := test.prog.fns.head!
      let post := f.typedPostcondition.get!
      let report ← get (ProofLoopTrace.derive f post test.prog.fns [] [] test.prog)
      let (_,plain) ← get (ProofLoop.obligation f post test.prog.fns [] [] test.prog)
      require "enum trace erases to the actual loop goal" (plain == report.report.goal)
      require "the match entry itself is represented before its payload scope"
        (report.report.points.any (fun point => point.boundary == {path := [.loopBody],phase := .before} &&
          !point.telescope.any (fun binder => match binder.origin with
            | .ordinary (.enumGuard ..) => true
            | _ => false)))
      require "terminal enum arms create a loop cutpoint without invented jumps"
        (report.report.loops.length == 1 && report.report.jumps.isEmpty)
      for point in report.report.points do
        let domains := point.telescope.map (·.domain)
        require "every enum loop goal has the exact payload scope" (ProofKernel.check env {
          term := domains.foldr ProofKernel.Term.lam point.goal
          type := domains.foldr ProofKernel.Term.pi (.sort 0)}).isOk
        for (name,value) in point.state.locals do
          if let some value := value then
            let some ty := point.state.types.lookup name | throw (IO.userError "missing local type")
            let model ← get (RuntimeModel.type test.prog point.state.models ty)
            require "each enum loop local has its actual model" (ProofKernel.check env {
              term := domains.foldr ProofKernel.Term.lam value
              type := domains.foldr ProofKernel.Term.pi model}).isOk
  require "generated enum-loop certificates disagree" (EnumLoopLitmus.generatedChecks env 1000)
  let state : ProofLoop.State := {types := [("x",.named "Choice")],locals := [],resultType := .unit}
  let matched := Stmt.caseE (.move (.loc "x")) (.cons "One" ["payload"]
    (blk [.assign (.loc "x") (.enum "Choice" "One" [.move (.loc "payload")]),.end_ "payload",.cont "L"]) .nil)
  require "only entry places, not arm payloads, are carried around a backedge"
    ((ProofLoop.carriedPlaces state matched).toOption == some [("x",.named "Choice")])
  IO.println "enum loops: 54 fixtures, 1000 generated, exact traces and payload effects passed"
