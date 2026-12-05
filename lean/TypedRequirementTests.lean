import Proverb.TypedPostcondition

open Proverb
private abbrev T := ProofKernel.Term
private def c (s : String) : T := .constant s []
private def n : T := c "Nat"
private def seven : T := .nat "7"
private def eq7 (x : T) : T := [n,x,seven].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def pre : T := .lam n (eq7 (.bound 0))
private def reader : FnDecl := {
  name := "read", params := [{name := "x",mode := .val,ty := .int 32}], ret := .int 32,
  body := some (.ret (.copy (.loc "x")) []),
  typedPostcondition := some {
    condition := .lam n (.lam n (eq7 (.bound 0)))
    proof := .lam n (.lam (eq7 (.bound 0)) (.bound 0))} }
private def caller (argument : Nat) : FnDecl :=
  let remaining := ProofKernel.Term.pi n (.pi (eq7 (.bound 0)) (eq7 (.bound 1)))
  let first := [n,seven].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
  let rest := ProofKernel.Term.lam n (.lam (eq7 (.bound 0)) (.bound 0))
  {name := "main", ret := .int 32,
   body := some (.seq (.var "r" (.int 32)) (.seq
     (.assign (.loc "r") (.call "read" [.val (.nat argument)] [] []))
     (.ret (.copy (.loc "r")) []))),
   typedPostcondition := some {
     condition := pre
     proof := [eq7 seven,remaining,first,rest].foldl ProofKernel.Term.app (c "And.intro")}}
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let run := fun fs rs => TypedPostcondition.checkOrdinaryRequirements env {fns := fs} rs
  let req := [("read",pre)]
  let good := run [reader,caller 7] req
  unless good.isOk do throw (IO.userError s!"a valid call and entry proof failed: {repr good}")
  let overwritten := {reader with body := some (.seq
    (.assign (.loc "x") (.use (.nat 8))) (.ret (.copy (.loc "x")) []))}
  for (message,result) in [
    ("unmet call obligation",run [reader,caller 8] req),
    ("overwriting a parameter cannot retarget its entry fact",run [overwritten] req),
    ("body lacks its entry assumption",run [reader] []),
    ("unused malformed requirement",run [reader] [("read",n)]),
    ("unknown declaration",run [reader] [("absent",pre)]),
    ("duplicate declaration",run [reader] (req ++ req)),
    ("unchecked caller",run [reader,{caller 8 with typedPostcondition := none}] req)] do
    if result.isOk then throw (IO.userError s!"unexpected acceptance: {message}")
  IO.println "typed requirements: checked direct call, entry assumption, and seven rejection cases"
