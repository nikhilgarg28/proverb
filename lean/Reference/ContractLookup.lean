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

/-! ### Entries found part by part (`perm.tuple.parts`, `perm.merged`,
`perm.borrows.entry`, `perm.borrows.merged`)

`one` is an exclusive part, `read` a shared one. A type number may also
identify an unknown family, taken as a whole in its declared mode. -/
inductive Need where
  | one (ty : Nat)
  | read (ty : Nat)
  | tuple (parts : List Need)
  | merged (left right : Need)
  deriving BEq, Repr, Inhabited

/-- A place in scope or a requested part: slot and path within it. -/
abbrev Held := Nat × List Nat

/-- Keep the path of every enclosing Merged and the side taken there.
Two tuple members can have different paths but still need to coexist. -/
structure Asked where
  place : Held
  ty : Nat
  shared : Bool
  forks : List (List Nat × Nat)
  deriving BEq, Inhabited

partial def asked (slot : Nat) (need : Need) (path : List Nat := [])
    (forks : List (List Nat × Nat) := []) : List Asked :=
  match need with
  | .one ty => [⟨(slot, path), ty, false, forks⟩]
  | .read ty => [⟨(slot, path), ty, true, []⟩]
  | .tuple parts => parts.zipIdx.flatMap fun (n, i) => asked slot n (path ++ [i]) forks
  | .merged a b => [(a, 0), (b, 1)].flatMap fun (n, i) =>
      asked slot n (path ++ [i]) (forks ++ [(path, i)])

/-- Shared parts of a Merged are available alongside either side. Only
exclusive leaves participate in the choice of a side. -/
private def Asked.root (a : Asked) : Option Held :=
  a.forks.head?.map fun (path, _) => (a.place.1, path)

private def opposite (a b : Asked) : Bool :=
  a.place.1 == b.place.1 && a.forks.any fun (path, i) =>
    b.forks.any fun (other, j) => path == other && i != j

/-- A live loan from an exclusive side rules out the opposite side.
A shared reborrow allows more readers of that leaf, but retains its
side. A shared part declared in the group has no such restriction. -/
private def afterLoans (scope : List Asked) (live : List (Held × Mode)) :
    Option (List Asked) := do
  let mut free := scope
  for (place, mode) in live do
    let loan ← free.find? (·.place == place)
    guard (mode == .shr || (mode == .mut && !loan.shared))
    free := free.filterMap fun h =>
      if opposite h loan then none
      else if h.place != place then some h
      else if mode == .shr then some { h with shared := true }
      else none
  return free

private abbrev Loans := List (Asked × Asked)

/-- A single permission can be read repeatedly or lent on opposite
exclusive sides. Reading through an exclusive permission still reserves it
against a writer. Different sides of a held Merged may alias too. -/
private def fits (p h : Asked) (taken : Loans) (switch : Bool) : Bool :=
  p.ty == h.ty && (p.shared || !h.shared) && taken.all fun (q, k) =>
    if h.place == k.place then (p.shared && q.shared) || opposite p q
    else if opposite h k then switch && opposite p q
    else true

/-- Pick the first side that supplies the whole simultaneous demand.
Only side choices can change. Within one side take the first eligible
place, even if another place has the same type. -/
private def chooseSides (switch : Bool) (taken : Loans) :
    List (Asked × List Asked) → Option Loans
  | [] => some taken
  | (p, choices) :: rest => do
    let mut tried := []
    for h in choices do
      if fits p h taken switch && !tried.contains h.forks then
        tried := h.forks :: tried
        if let some result := chooseSides switch ((p, h) :: taken) rest then
          return result
    none

/-- The caller provides a place for each leaf of a written entry. Reserve
these before looking up any omitted entries (`fn.contract.find.choice`).
The check for switching sides across a whole call follows below. -/
private def reserve (available : List Asked) (parts : List (List Asked))
    (written : List (Nat × List Held)) : Option Loans := do
  guard (written.map Prod.fst).Nodup
  let mut fixed := []
  for (slot, places) in written do
    let some ps := parts[slot]? | none
    guard (ps.length == places.length)
    for (p, place) in ps.zip places do
      let h ← available.find? (·.place == place)
      guard (fits p h fixed true)
      fixed := (p, h) :: fixed
  return fixed

/-- Scope is newest first. Outside a Merged, prefer unnamed places and
commit in declaration order. Otherwise commit to the newest Merged with
an eligible part, deferring only its choice of side. The result gives
places in request order, including duplicates and written arguments. -/
def resolveParts (scope needs : List Need) (unnamed : List Nat := [])
    (written : List (Nat × List Held) := []) (live : List (Held × Mode) := []) :
    Option (List (Asked × Held)) := do
  let parts := needs.zipIdx.map fun (n, slot) => asked slot n
  let available ← afterLoans (scope.zipIdx.flatMap fun (n, i) => asked i n) live
  let fixed ← reserve available parts written
  let mut chosen := fixed.filter fun (_, h) => h.root.isNone
  let mut pending : List (Held × Asked × List Asked) := []
  for p in parts.flatten do
    if let some (_, h) := fixed.find? (fun (q, _) => p.place == q.place) then
      if let some root := h.root then pending := (root, p, [h]) :: pending
      continue
    let free := available.filter fun h => h.root.isNone && fits p h chosen false
    match (free.find? fun h => unnamed.contains h.place.1).orElse (fun _ => free.head?) with
    | some h => chosen := (p, h) :: chosen
    | none =>
      let candidates := available.filter fun h => h.root.isSome && fits p h fixed false
      let some root := (← candidates.head?).root | none
      pending := (root, p, candidates.filter (·.root == some root)) :: pending
  pending := pending.reverse
  for root in (pending.map Prod.fst).eraseDups do
    let wants := pending.filterMap fun (r, p, hs) =>
      if r == root then some (p, hs) else none
    let slot := (← wants.head?).1.place.1
    let switch := match needs[slot]? with
      | some (.merged ..) => wants.all fun (p, _) => p.place.1 == slot
      | _ => false
    chosen := (← chooseSides switch [] wants) ++ chosen
  parts.flatten.mapM fun p => do
    let (_, h) ← chosen.find? fun (q, _) => p.place == q.place
    return (p, h.place)

/-- For callers that only need the selected places. -/
def findParts (scope needs : List Need) (unnamed : List Nat := [])
    (written : List (Nat × List Held) := []) (live : List (Held × Mode) := []) :
    Option (List Held) :=
  (resolveParts scope needs unnamed written live).map (List.map Prod.snd)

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

-- The first journal is needed alongside either side of the inner Merged.
-- The outer left side therefore needs two journals at once.
private def nestedCases : Bool :=
  let (j, c) := (Need.one 0, Need.one 1)
  let want := Need.merged (.tuple [j, .merged j j]) c
  (findParts [.merged j c] [want]).isNone &&
  findParts [.merged (.tuple [j, j]) c] [want] ==
    some [(0, [0, 0]), (0, [0, 1]), (0, [0, 1]), (0, [1])]

#guard nestedCases

end Reference.ContractLookup
