import Proverb.GenericLitmus
open Proverb Proverb.Litmus

-- The existing core distinguishes Discard from plain and from Copy. Source
-- replacement must freeze its RHS, release the old value with class evidence,
-- and initialize the moved-out place. Older facts retain their old values.
private def replacement (discard copy : Bool) (oldGuarantee omitDrop : Bool := false)
    (repetitions : Nat := 1) : Program := {
  genericFns := [{parameters := [{name := "T",discard,copy}],definition := {
    name := "replace", params := [
      {name := "x",mode := .val,ty := .param "T"},
      {name := "y",mode := .val,ty := .param "T"}],
    ret := .param "T",
    givesP := [eq (tv "result") (tv (if oldGuarantee then "x" else "y"))],
    body := some (blk (
      [.var "next" (.param "T"), .assign (.loc "next") (.use (mv "y"))] ++
      (if omitDrop then [] else [.drop (.loc "x")]) ++
      [.end_ "x", .var "x" (.param "T"), .assign (.loc "x") (.use (mv "next"))] ++
      (List.range (repetitions-1)).flatMap (fun i =>
        let n := s!"saved{i}"
        [.var n (.param "T"),.assign (.loc n) (.use (cp "x")),
         .drop (.loc "x"),.end_ "x",.var "x" (.param "T"),
         .assign (.loc "x") (.use (mv n)),.end_ n]) ++
      [.end_ "next", .ret (mv "x") []]))}}]
  fns := [{name := "main",body := some retU}] }

private def selfAssignment (freeze : Bool) : Program := {
  genericFns := [{parameters := [{name := "T",copy := true}],definition := {
    name := "self_assign",params := [{name := "x",mode := .val,ty := .param "T"}],
    ret := .param "T",givesP := [eq (tv "result") (tv "x")],
    body := some (blk (
      [.var "next" (.param "T")] ++
      (if freeze then [.assign (.loc "next") (.use (cp "x"))] else []) ++
      [.drop (.loc "x")] ++
      (if freeze then [] else [.assign (.loc "next") (.use (cp "x"))]) ++
      [.assign (.loc "x") (.use (mv "next")),.end_ "next",.ret (mv "x") []]))}}]
  fns := [{name := "main",body := some retU}] }

private def borrowedReplacement (selfCopy : Bool) : Program := {
  genericFns := [{parameters := [{name := "T",copy := selfCopy}],definition := {
    name := "replace_borrowed",params := [
      {name := "x",mode := .mut,ty := .param "T"}] ++
      (if selfCopy then [] else [{name := "y",mode := .val,ty := .param "T"}]),
    body := some (blk (
      [.var "next" (.param "T"),
       .assign (.loc "next") (.use (if selfCopy then cp "x" else mv "y")),
       .var "old" (.param "T"),.assign (.loc "old") (.use (mv "x")),
       .drop (.loc "old"),.end_ "old",
       .assign (.loc "x") (.use (mv "next")),.end_ "next",retU]))}}]
  fns := [{name := "main",body := some retU}] }

def main : IO Unit := do
  for selfCopy in [false,true] do
    unless (checkProgram (borrowedReplacement selfCopy)).isOk do
      throw (IO.userError "a mutable parameter must be restored after replacement")
  for discard in [false,true] do
    for copy in [false,true] do
      let checked := checkProgram (replacement discard copy)
      unless checked.isOk == discard do
        throw (IO.userError s!"replacement Copy={copy}, Discard={discard}: {repr checked}")
  if (checkProgram (replacement true true false true)).isOk then
    throw (IO.userError "Discard was confused with plain: explicit drop is required")
  if (checkProgram (replacement true true true)).isOk then
    throw (IO.userError "replacement reused the overwritten value's equality")
  unless (checkProgram (selfAssignment true)).isOk do
    throw (IO.userError "freezing the RHS must support self assignment")
  if (checkProgram (selfAssignment false)).isOk then
    throw (IO.userError "RHS read survived destruction of its source")
  for count in List.range 16 do
    let checked := checkProgram (replacement true true false false (count+1))
    unless checked.isOk do
      throw (IO.userError s!"replacement chain {count+1}: {repr checked}")
    if (checkProgram (replacement true true true false (count+1))).isOk then
      throw (IO.userError "a replacement chain recovered the stale entry value")
  IO.println "Generic replacement: Discard/Copy, RHS order, 16 chains and stale-value controls"
