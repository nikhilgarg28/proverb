import Proverb.Syntax

namespace Reference.ContractLookup

open Proverb

structure Candidate (α : Type) where
  name : String
  ty : α
  placeMode : Mode
  mutable : Bool
  unnamed : Bool

/-- Primitive token candidates are listed from newest to oldest. Their types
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

/-- A direct parameter occurrence in a written token type fixes that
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

end Reference.ContractLookup
