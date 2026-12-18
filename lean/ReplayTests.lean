import Proverb.Replay

open Proverb.Replay

namespace Lookup

inductive Key where
  | inherent
  | traits
  deriving DecidableEq

-- The list is the complete answer to a lookup, including absence.
-- Method numbers stand for stable declaration identities.
def methods (inherent traits : List Nat) : Key → List Nat
  | .inherent => inherent
  | .traits => traits

def select : Query Key (List Nat) (Option Nat) :=
  .read .inherent fun
    | [] => .read .traits fun
      | [n] => .done (some n)
      | _ => .done none
    | [n] => .done (some n)
    | _ => .done none

def initial := methods [] [1]
def preferred := methods [3] [1]
def shadowed := methods [3] [1, 2]
def ambiguous := methods [] [1, 2]

-- Recording only the successful lookup would incorrectly authorize 1.
#guard valid preferred [(.traits, [1])]
#guard (run initial select).result != (run preferred select).result
#guard !valid preferred (run initial select).reads

-- A change to a set not consulted by this path need not invalidate it.
#guard valid shadowed (run preferred select).reads
#guard (run shadowed select).result == some 3

-- Removing the preferred method exposes the competing candidates.
#guard !valid ambiguous (run shadowed select).reads
#guard !valid ambiguous (run initial select).reads
#guard (run ambiguous select).result == none

end Lookup
