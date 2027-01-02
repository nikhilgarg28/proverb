import Proverb.Syntax

namespace Reference.ContractLookup

open Proverb

structure Candidate (α : Type) where
  name : String
  ty : α
  placeMode : Mode
  mutable : Bool
  unnamed : Bool

/-- Primitive share candidates are listed from newest to oldest. Their types
have already been fixed by the signature. Core checks the resulting arguments. -/
def select [BEq α] (scope : List (Candidate α)) (taken : List (String × Mode))
    (mode : Mode) (ty : α) : Option String :=
  let allows c := match mode with
    | .val => c.placeMode == .val
    | .shr => true
    | .mut => c.placeMode == .mut || (c.placeMode == .val && c.mutable)
  let available c := c.ty == ty && allows c &&
    !(taken.any fun (name, useMode) =>
      name == c.name && (mode != .shr || useMode != .shr))
  let eligible := scope.filter available
  ((eligible.find? (·.unnamed)).orElse fun _ => eligible.head?).map (·.name)

def discharge [BEq α] (scope : List (Candidate α)) (taken : List (String × Mode)) :
    List (Mode × α) → Option (List String)
  | [] => some []
  | (mode, ty) :: rest => do
    let name ← select scope taken mode ty
    let later ← discharge scope ((name, mode) :: taken) rest
    pure (name :: later)

/-- Partial explicit binding uses the names in the selected declaration. -/
def labels (declaration : List String) (written : List (String × α)) :
    Option (List (Option α)) :=
  let names := written.map Prod.fst
  if names.Nodup && names.all (declaration.contains ·) then
    some (declaration.map fun label => (written.find? (·.1 == label)).map Prod.snd)
  else none

inductive UnitInput where
  | value
  | written (place : String)
  | temporary (position : Nat) (mode : Mode)
  deriving BEq

/-- An omitted borrow has a fresh place by its declaration position. A
written place stays in the ordinary overlap checks, including at unit. -/
def unitInputs (declaration : List (String × Mode)) (written : List (String × String)) :
    Option (List UnitInput) := do
  let slots ← labels (declaration.map Prod.fst) written
  pure (((declaration.zip slots).zipIdx).map fun ((entry, source), position) =>
    match source, entry.2 with
    | some name, _ => .written name
    | none, .val => .value
    | none, mode => .temporary position mode)

example : unitInputs [("left", .mut), ("value", .val), ("read", .shr), ("right", .mut)]
    [("right", "actual")] == some [.temporary 0 .mut, .value, .temporary 2 .shr,
      .written "actual"] := by decide

example : (unitInputs [("left", .mut)] [("left", "a"), ("left", "b")]).isNone := by decide

example : (unitInputs [("left", .mut)] [("right", "a")]).isNone := by decide

/-- A direct parameter occurrence in a written share type fixes that
parameter. Candidates in the ambient scope cannot contribute evidence. -/
def directIndex [BEq α] (parameter : Nat) (written : Option α)
    (arguments : List (Nat × α)) : Option α := do
  let claims := (arguments.filter fun entry => entry.1 == parameter).map Prod.snd
  let value ← written.orElse fun _ => claims.head?
  if claims.all (· == value) then some value else none

example : directIndex 0 none [(1, 9), (0, 4)] = some 4 := by decide

example : directIndex 0 none [(1, 9)] = none := by decide

example : directIndex 0 (some 5) [(0, 4)] = none := by decide

example : directIndex 0 none [(0, 5), (0, 4)] = none := by decide

def cases : Bool :=
  let newest : Candidate Nat := ⟨"new", 0, .val, false, false⟩
  let earlier : Candidate Nat := ⟨"unnamed", 0, .val, false, true⟩
  let oldest : Candidate Nat := ⟨"old", 0, .shr, false, false⟩
  let other : Candidate Nat := ⟨"other", 1, .val, false, true⟩
  discharge [newest, earlier, oldest, other] [] [(.val, 0), (.val, 0), (.shr, 0)] ==
    some ["unnamed", "new", "old"] &&
  discharge [newest, earlier, oldest] [("unnamed", .shr)] [(.val, 0), (.shr, 0)] ==
    some ["new", "unnamed"] &&
  discharge [newest, oldest] [("new", .val)] [(.shr, 0)] == some ["old"] &&
  (discharge [newest, oldest] [] [(.shr, 0), (.val, 0)]).isNone &&
  (discharge [other] [] [(.shr, 0)]).isNone

example : cases = true := by decide

example : labels ["read", "take"] [("take", "new")] = some [none, some "new"] := by decide

example : labels ["read", "take"] [("take", "new"), ("take", "old")] =
    (none : Option (List (Option String))) := by decide

private def exclusiveCases : Bool :=
  let immutable : Candidate Nat := ⟨"immutable", 0, .val, false, true⟩
  let owned : Candidate Nat := ⟨"owned", 0, .val, true, false⟩
  let shared : Candidate Nat := ⟨"shared", 0, .shr, false, true⟩
  let held : Candidate Nat := ⟨"held", 0, .mut, false, false⟩
  let scope := [immutable, shared, owned, held]
  discharge scope [] [(.mut, 0), (.mut, 0), (.shr, 0)] == some ["owned", "held", "immutable"] &&
  discharge scope [("owned", .shr)] [(.mut, 0)] == some ["held"] &&
  (discharge [immutable, shared] [] [(.mut, 0)]).isNone &&
  (discharge [held] [] [(.val, 0)]).isNone &&
  (discharge [owned] [] [(.shr, 0), (.mut, 0)]).isNone

example : exclusiveCases = true := by decide

private def sharedRecordCases : Bool :=
  let need := Ty.apply "Right" [Ty.named "Carrier"] [Term.var "key"]
  let wrong := Ty.apply "Right" [Ty.named "Carrier"] [Term.var "other key"]
  let older : Candidate Ty := ⟨"older", need, .val, false, false⟩
  let newer : Candidate Ty := ⟨"newer", need, .val, true, false⟩
  let unrelated : Candidate Ty := ⟨"unrelated", wrong, .val, false, false⟩
  -- The exclusive field borrow reserves its parent against a whole-record loan.
  discharge [unrelated, newer, older] [("newer", .mut)] [(.shr, need)] == some ["older"] &&
  discharge [unrelated, {newer with name := "moved"}, older] [] [(.shr, need)] == some ["moved"] &&
  discharge [unrelated, older] [] [(.shr, need)] == some ["older"] &&
  (discharge [unrelated] [] [(.shr, need)]).isNone

#guard sharedRecordCases

/-! ### Entries found part by part (`perm.tuple.parts`, `perm.merged`)

Every entry here is borrowed by `&mut`. -/

/-- What an entry asks for, or what the body holds for one of its own. -/
inductive Need where
  | one (ty : Nat)
  | tuple (parts : List Need)
  | merged (left right : Need)
  deriving BEq, Repr, Inhabited

/-- A place that the body holds: its own entry, counted from the newest, and
the way to a part of it. -/
abbrev Held := Nat × List Nat

/-- One part that a call asks for. `forks` are the `Merged`s of its entry that
it is in, each with the side it is in. -/
structure Asked where
  slot : Nat
  ty : Nat
  forks : List (List Nat × Nat) := []
  deriving BEq

partial def asked (slot : Nat) (need : Need) (path : List Nat := [])
    (forks : List (List Nat × Nat) := []) : List Asked :=
  match need with
  | .one ty => [{ slot, ty, forks }]
  | .tuple parts => parts.zipIdx.flatMap fun (n, i) => asked slot n (path ++ [i]) forks
  | .merged a b => [(a, 0), (b, 1)].flatMap fun (n, i) =>
      asked slot n (path ++ [i]) (forks ++ [(path, i)])

/-- Two parts of a call may have one place if they are in different sides of
one `Merged`. -/
def Asked.apart (a b : Asked) : Bool :=
  !(a.slot == b.slot && a.forks.any fun (at_, i) => b.forks.any fun (at', j) => at_ == at' && i != j)

/-- The parts of what the body holds that are in no `Merged`. -/
partial def outside (at_ : Held) : Need → List (Held × Nat)
  | .one ty => [(at_, ty)]
  | .tuple parts => parts.zipIdx.flatMap fun (n, i) => outside (at_.1, at_.2 ++ [i]) n
  | .merged .. => []

/-- The sides of a `Merged`, those of a `Merged` in it in place. -/
partial def sides (at_ : Held) : Need → List (List (Held × Nat))
  | .merged a b => sides (at_.1, at_.2 ++ [0]) a ++ sides (at_.1, at_.2 ++ [1]) b
  | n => [outside at_ n]

/-- The outermost `Merged`s of what the body holds, each as its sides. -/
partial def mergeds (at_ : Held) : Need → List (List (List (Held × Nat)))
  | .one _ => []
  | .tuple parts => parts.zipIdx.flatMap fun (n, i) => mergeds (at_.1, at_.2 ++ [i]) n
  | n => [sides at_ n]

/-- A place of `have_` for each of `parts`, no place for two that are apart. -/
def serve (have_ : List (Held × Nat)) (parts : List Asked) : Option (List Held) := do
  let mut taken : List (Asked × Held) := []
  for p in parts do
    let free := have_.find? fun (h, ty) =>
      ty == p.ty && !(taken.any fun (q, h') => h == h' && p.apart q)
    taken := taken ++ [(p, (← free).1)]
  return taken.map (·.2)

/-- Where a call finds the parts of `needs` in a body that holds `scope`, the
newest first. What is in no `Merged` comes first. All that the call takes from
one `Merged` comes from one side of it, unless it is all for one entry that is
a `Merged` too: each side of that entry is then served by itself. -/
def findParts (scope needs : List Need) : Option (List Held) := do
  let parts := needs.zipIdx.flatMap fun (n, slot) => asked slot n
  let open_ := scope.zipIdx.flatMap fun (n, i) => outside (i, []) n
  let shut := scope.zipIdx.flatMap fun (n, i) => mergeds (i, []) n
  -- a place outside, or the number of the `Merged` that the part comes from
  let mut found : List (Asked × (Held ⊕ Nat)) := []
  for p in parts do
    let free := open_.find? fun (h, ty) =>
      ty == p.ty && !(found.any fun
        | (q, .inl h') => h == h' && p.apart q
        | _ => false)
    match free with
    | some (h, _) => found := found ++ [(p, .inl h)]
    | none =>
      let m ← shut.findIdx? (·.any (·.any (·.2 == p.ty)))
      found := found ++ [(p, .inr m)]
  let isMerged (slot : Nat) := match needs[slot]? with
    | some (.merged ..) => true
    | _ => false
  let mut chosen : List (Asked × Held) := []
  for (m, k) in shut.zipIdx do
    let wants := found.filterMap fun
      | (p, .inr j) => if j == k then some p else none
      | _ => none
    let single := match wants with
      | [] => false
      | p :: rest => isMerged p.slot && rest.all (·.slot == p.slot)
    let groups := if single then (wants.map (·.forks)).eraseDups.map fun f =>
        wants.filter (·.forks == f) else [wants]
    for g in groups do
      let served ← m.findSome? (serve · g)
      chosen := chosen ++ g.zip served
  let mut out := []
  for (p, h) in found do
    match h with
    | .inl h => out := out ++ [h]
    | .inr _ =>
      let i ← chosen.findIdx? (·.1 == p)
      out := out ++ [(← chosen[i]?).2]
      chosen := chosen.eraseIdx i
  return out

private def partCases : Bool :=
  let (j, c) := (Need.one 0, Need.one 1)
  -- one permission for both sides, but not for two parts of one side, nor for
  -- a side and another entry
  findParts [j] [.merged j j] == some [(0, []), (0, [])] &&
  findParts [j] [.tuple [j, j]] == none &&
  findParts [j] [.merged (.tuple [j, j]) j] == none &&
  findParts [j] [.merged j j, j] == none &&
  findParts [j] [.merged j c] == none &&
  findParts [c, j] [.tuple [j, .tuple [c, .tuple []]]] == some [(1, []), (0, [])] &&
  findParts [.tuple [j, c]] [c, j] == some [(0, [1]), (0, [0])] &&
  -- the first side that has all of what a call takes
  findParts [.merged j (.tuple [j, c])] [j, c] == some [(0, [1, 0]), (0, [1, 1])] &&
  findParts [.merged j c] [j] == some [(0, [0])] &&
  findParts [.merged j c] [j, c] == none &&
  findParts [.merged j c, j] [j, c] == some [(1, []), (0, [1])] &&
  -- each side of one entry by itself
  findParts [.merged j c] [.merged c (.merged j c)] == some [(0, [1]), (0, [0]), (0, [1])] &&
  findParts [.merged j c] [.merged j c, j] == none

#guard partCases

end Reference.ContractLookup
