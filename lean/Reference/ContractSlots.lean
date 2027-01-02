namespace Reference.Shared.Contract

/-- No list, a complete positional list, or a partial list by label.
Names here have already been resolved. Anonymous slots have internal
names and cannot be selected by source labels. -/
inductive Slots (α : Type) where
  | omitted
  | positional (xs : List α)
  | named (xs : List (String × α))
  deriving Repr, BEq

def Slots.map (f : α → β) : Slots α → Slots β
  | .omitted => .omitted
  | .positional xs => .positional (xs.map f)
  | .named xs => .named (xs.map fun (label,x) => (label,f x))

def Slots.values : Slots α → List α
  | .omitted => []
  | .positional xs => xs
  | .named xs => xs.map Prod.snd

def Slots.rename (slots : Slots (Option String)) (name : String → String) :=
  slots.map (Option.map name)

theorem Slots.rename_id (slots : Slots (Option String)) : slots.rename id = slots := by
  cases slots <;> simp [rename,map]

-- spec: fn.contract.explicit fn.contract.explicit.named
def align {α} (names : List String) (slots : Slots α) : Except String (List (Option α)) := do
  match slots with
  | .omitted => return names.map fun _ => none
  | .positional xs =>
    unless xs.length == names.length do throw "fn.contract.explicit"
    return xs.map some
  | .named xs =>
    unless (xs.map Prod.fst).Nodup && xs.all (fun e => names.contains e.1) do
      throw "fn.contract.explicit.named"
    return names.map (xs.lookup ·)

structure Arguments where
  needs : Slots (Option String) := .omitted
  gives : Slots String := .omitted
  -- Only a call in the value position of a branch may pass entries
  -- through a join. Preserve written order even for a reversed guard.
  tail : Option (Nat × Slots String) := none
  deriving BEq, Repr

end Reference.Shared.Contract
