namespace Reference.Shared.Contract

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
  deriving Repr, BEq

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

structure Arguments where
  needs : Slots (Option String) := .omitted
  gives : Slots String := .omitted
  deriving BEq, Repr

end Reference.Shared.Contract
