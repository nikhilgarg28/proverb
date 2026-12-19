import Proverb.ProofKernel
open Proverb

/-! The kernel's per-inductive closure facts (RFC 0085 `logic.store`): which
facts it adds for a type, and that a missing fact can't be named. -/

private def c (n : String) : ProofKernel.Term := .constant n []
private def apps (f : ProofKernel.Term) (xs : List ProofKernel.Term) := xs.foldl .app f
private def ty : ProofKernel.Term := .sort 1

/-- `T` with one parameter `A : Type` and one constructor with the given
field type (under `A`, bound 0). -/
private def oneField (name : String) (field : ProofKernel.Term) : ProofKernel.Inductive :=
  { name, params := 1, type := .pi ty ty,
    ctors := [{ name := name ++ ".mk", type := .pi ty (.pi field (apps (c name) [.bound 1])) }] }

/-- A request whose term is the fact `fact` at `Nat` and whose type is `type`. -/
private def request (i : ProofKernel.Inductive) (term type : ProofKernel.Term) : ProofKernel.Request :=
  { inductives := [i], term, type }

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let mut failed := 0
  let expect (what : String) (r : ProofKernel.Request) (ok : Bool) : IO Bool := do
    let got := (ProofKernel.check env r).isOk
    if got == ok then return true
    IO.println s!"FAIL {what}: expected {if ok then "accepted" else "rejected"}"
    return false
  let plainAt (t : String) := apps (c s!"Plain[{t}]") [c "Nat", c "Plain.nat"]
  let storeAt (t : String) := apps (c s!"Store[{t}]") [c "Nat", apps (c "Plain.store") [c "Nat", c "Plain.nat"]]
  let plainOf (t : String) := apps (c "Plain") [apps (c t) [c "Nat"]]
  let storeOf (t : String) := apps (c "Store") [apps (c t) [c "Nat"]]
  -- a box of A: plain and storable
  let box := oneField "Box" (.bound 0)
  -- a cell of Val: storable, not plain
  let cell := oneField "Cell" (c "Val")
  -- a predicate over Val: neither
  let pred := oneField "Pred" (.pi (c "Val") (.sort 0))
  -- a set of A: plain under Plain A, storable only with Plain A
  let set := oneField "Set" (.pi (.bound 0) (.sort 0))
  -- a list of A, recursive
  let list : ProofKernel.Inductive := { name := "L", params := 1, type := .pi ty ty, ctors := [
    { name := "L.nil", type := .pi ty (apps (c "L") [.bound 0]) },
    { name := "L.cons", type := .pi ty (.pi (.bound 0) (.pi (apps (c "L") [.bound 1]) (apps (c "L") [.bound 2]))) }] }
  let clash : ProofKernel.Request :=
    { inductives := [box, { box with name := "Plain[Box]", ctors := [] }]
      term := plainAt "Box", type := plainOf "Box" }
  let setStoreAt := apps (c "Store[Set]") [c "Nat", c "Plain.nat"]
  let cases : List (String × ProofKernel.Request × Bool) := [
    ("a box of a plain type is plain", request box (plainAt "Box") (plainOf "Box"), true),
    ("a box of a storable type is storable", request box (storeAt "Box") (storeOf "Box"), true),
    ("a cell of Val is storable", request cell (apps (c "Store[Cell]") [c "Nat", apps (c "Plain.store") [c "Nat", c "Plain.nat"]]) (storeOf "Cell"), true),
    ("a cell of Val is not plain", request cell (apps (c "Plain[Cell]") [c "Nat", c "Plain.nat"]) (plainOf "Cell"), false),
    ("a predicate over Val is not storable", request pred (apps (c "Store[Pred]") [c "Nat", apps (c "Plain.store") [c "Nat", c "Plain.nat"]]) (storeOf "Pred"), false),
    ("a set of A is plain when A is", request set (plainAt "Set") (plainOf "Set"), true),
    ("a set of A is storable when A is plain", request set setStoreAt (storeOf "Set"), true),
    ("a list of a plain type is plain", request list (plainAt "L") (plainOf "L"), true),
    ("a list of a storable type is storable", request list (storeAt "L") (storeOf "L"), true),
    ("a fact name can't be declared", clash, false)]
  for (what, r, ok) in cases do
    unless ← expect what r ok do failed := failed + 1
  IO.println s!"{cases.length - failed} of {cases.length} closure fact cases behave as specified"
  if failed > 0 then throw (IO.userError "closure fact cases failed")
