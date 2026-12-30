import Proverb.ProofKernel
open Proverb.ProofKernel

private def c (name : String) : Term := .constant name []
private def cu (name : String) (levels : List Univ) : Term := .constant name levels
private def apps (f : Term) (xs : List Term) : Term := xs.foldl Term.app f
private def eq (t x y : Term) : Term := apps (cu "Eq" [1]) [t,x,y]
private def refl (t x : Term) : Term := apps (cu "Eq.refl" [1]) [t,x]

-- An inferred logical value has one result type, with both branches checked.
private def select (swap : Bool := false) : Term :=
  .lam (.sort 1) (.lam (c "Bool") (.lam (.bound 1) (.lam (.bound 2)
    (apps (cu "Bool.rec" [1]) [
      .lam (c "Bool") (.bound 4),
      if swap then .bound 1 else .bound 0,
      if swap then .bound 0 else .bound 1,
      .bound 2]))))
private def selectType : Term :=
  .pi (.sort 1) (.pi (c "Bool") (.pi (.bound 1) (.pi (.bound 2) (.bound 3))))

-- A dependent branch receives only the equation for its actual Boolean tag.
-- The returned proposition is fixed in the outer context, so the local premise
-- is discharged before the chosen expression leaves that context.
private def cases (wrongFalse : Bool := false) : Term := Id.run do
  let bool := c "Bool"
  let trueEq := eq bool (.bound 0) (c "Bool.true")
  let falseEq := eq bool (.bound 0) (c "Bool.false")
  let arm (tag : Bool) := .lam (if tag then trueEq else falseEq)
    (apps (c (if tag || wrongFalse then "Or.inl" else "Or.inr"))
      [eq bool (.bound 1) (c "Bool.true"),eq bool (.bound 1) (c "Bool.false"),.bound 0])
  let motive := .lam bool (.pi (eq bool (.bound 1) (.bound 0))
    (apps (c "Or") [eq bool (.bound 2) (c "Bool.true"),eq bool (.bound 2) (c "Bool.false")]))
  return .lam bool (apps (cu "Bool.rec" [0]) [motive,arm false,arm true,.bound 0,refl bool (.bound 0)])
private def casesType : Term := .pi (c "Bool")
  (apps (c "Or") [eq (c "Bool") (.bound 0) (c "Bool.true"),eq (c "Bool") (.bound 0) (c "Bool.false")])

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let tests : List (String × Request × Bool) := [
    ("generic logical value", {term := select,type := selectType},true),
    ("each tag proves its own case", {term := cases,type := casesType},true),
    ("false branch cannot use the true equation", {term := cases true,type := casesType},false),
    ("case evidence cannot become an outer true fact", {
      term := cases,type := .pi (c "Bool") (eq (c "Bool") (.bound 0) (c "Bool.true"))},false)]
  for (label,request,expected) in tests do
    let result := check env request
    unless result.isOk == expected do throw (IO.userError s!"{label}: {repr result}")
  for tag in [false,true] do
    let chosen := if tag then Term.nat "42" else Term.nat "7"
    for swapped in [false,true] do
      let value := apps (select swapped) [c "Nat",c (if tag then "Bool.true" else "Bool.false"),.nat "42",.nat "7"]
      let result := check env {term := refl (c "Nat") chosen,type := eq (c "Nat") value chosen}
      unless result.isOk == !swapped do throw (IO.userError "selected logical branch changed")
  IO.println "Logical Boolean values and scoped branch evidence checked"
