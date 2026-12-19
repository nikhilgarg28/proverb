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

namespace Publication

open Lookup

def cached (env : Key → List Nat) : Job Key (List Nat) (Option Nat) where
  query := select
  saved := some (run env select)
  origin _ h := ⟨env, Option.some.inj h⟩

-- Slot zero must repeat lookup after an inherent method appears.
-- Slot one is a live hit. Slot two has never been checked.
def jobs (i : Fin 3) : Job Key (List Nat) (Option Nat) :=
  match i.val with
  | 0 => cached initial
  | 1 => cached preferred
  | _ => ⟨.done (some 7), none, by simp⟩

def publish (done slots : List (Fin 3)) :=
  (slots.mapM (buffer shadowed jobs done)).map fun rs => rs.map (·.result)

#guard publish [2, 1, 1] [0, 1, 2] == none
#guard publish [0, 1] [0, 1] == some [some 3, some 3]
#guard publish [0, 1] [0, 1, 2] == none
#guard publish [0, 2, 1] [0, 1, 2] == some [some 3, some 3, some 7]
#guard publish [0, 2, 1] [0, 1, 2] == publish [2, 1, 0] [0, 1, 2]

end Publication

namespace Decoded

-- The alias selects a stable item. Decoding looks up that item's
-- revision-local number. Either can change independently.
def alias : Query Unit Nat Nat := .read () Query.done
def decode (item : Nat) : Query Nat (Option Nat) (Option Nat) :=
  .read item Query.done

def origin (_ : Unit) := 7
def before (i : Nat) := some i
def saved := run origin alias
def decoded := run before (decode saved.result)

-- Inserting a declaration can change numbering alone.
#guard valid origin saved.reads
#guard !valid (fun i => some (i + 1)) decoded.reads
#guard !valid (fun _ => none) decoded.reads

-- Retargeting the alias can change the payload alone.
#guard valid before decoded.reads
#guard !valid (fun _ => 8) saved.reads
#guard (run before (decode (run (fun _ => 8) alias).result)).result != decoded.result

-- Moving another item leaves the observed number alone.
#guard valid (fun i => if i == 7 then before i else none) decoded.reads

end Decoded

namespace OrderedAdmission

-- A row publishes a name after checking its private reference.
-- Zero represents a closed value.
def validate (seen : List Nat) (row : Nat × Nat) : Option Nat :=
  if row.2 == 0 || seen.contains row.2 then none else some row.1

def previous := [(1,0), (2,1), (3,2), (4,3)]
def replayRows := Admission.revise validate (fun seen name => name :: seen) Prod.fst [] previous

#guard Admission.fresh validate (fun seen name => name :: seen) Prod.fst [] previous == none
#guard replayRows [(1,0), (2,0), (3,2), (4,1)] == none
-- A private edit cannot use a later declaration.
#guard replayRows [(1,0), (2,3), (3,2), (4,1)] == some 2
-- A changed visible name invalidates the next unchanged reference.
#guard replayRows [(1,0), (5,1), (3,2), (4,0)] == some 3

end OrderedAdmission
