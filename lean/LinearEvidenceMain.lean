import Reference.LinearEvidence

open Lean Reference.Shared Reference.Shared.LinearEvidence

-- An incomplete witness producer, outside the model. Include machine
-- endpoints so that an overflowing addition needs only a small search.
def search (p : LinearEvidence.Problem) : Option (List Nat) := Id.run do
  let vals := List.range 10 ++ [254,255,4294967294,4294967295]
  if p.atoms.length > 3 then return none
  let mut candidates := [[]]
  for _ in p.atoms do
    candidates := candidates.flatMap fun xs => vals.map (· :: xs)
  return candidates.find? (counterexample p)

-- The producer supplies a proof tree, never the premises of its branches.
def readEvidence : Nat → Json → Except String Evidence
  | 0, _ => throw "excessive proof depth"
  | _, .null => pure .missing
  | fuel+1, j => do
    if let .ok key := j.getObjValAs? String "split" then
      return .split key (← readEvidence fuel (← j.getObjVal? "left"))
        (← readEvidence fuel (← j.getObjVal? "right"))
    return .leaf (← fromJson? j)

def validNumerals : Evidence → Bool
  | .missing => false
  | .split _ a b => validNumerals a && validNumerals b
  | .leaf c => ((do
      let s ← c.statement.toNat?
      let k ← c.steps.toNat?
      pure (Lin.ok s k)) : Option Bool).getD false

def checkOne (ks : Array String) (ts : Array Bool) (input : Json) : Except String Json := do
  let f ← JsonInput.isolatedFile ks ts input
  let p ← obligation f
  let tree ← readEvidence 5 (← input.getObjVal? "certificate")
  let lengths ← input.getObjValAs? (List (String × Nat)) "lengths"
  let original := p.restrict
  let witness := search original
  let rewritten := if p.lengths.isEmpty then none else search p.atLengths.restrict
  let outcome := decideEvidence p ⟨tree,lengths⟩ witness rewritten
  return Json.mkObj [("verdict",toJson outcome), ("validNumerals",toJson (validNumerals tree)),
    ("atoms",toJson original.atoms), ("witness",toJson witness), ("atSize",toJson rewritten),
    ("facts",toJson ((original.facts ++ original.unequal).map Prod.fst)),
    ("goal",toJson (reprStr p.goal))]

def evaluate (doc : Json) : Except String Json := do
  let ks ← doc.getObjValAs? (Array String) "kinds"
  let ts ← doc.getObjValAs? (Array Bool) "tokens"
  let cases ← doc.getObjValAs? (Array Json) "cases"
  let rows ← cases.mapM fun j => do
    let name ← j.getObjValAs? String "name"
    match checkOne ks ts j with
    | .ok row => pure (name,row)
    | .error why => pure (name,Json.mkObj [("verdict",toJson "gap"),("reason",toJson why)])
  return Json.mkObj rows.toList

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "expected input and output")
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile input))
  IO.FS.writeFile output (← IO.ofExcept (evaluate j)).compress
