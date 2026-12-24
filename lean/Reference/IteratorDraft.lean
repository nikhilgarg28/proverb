-- Executable source rules for the draft surface, independent of Core.
namespace Reference.IteratorDraft

inductive CaptureMode where
  | owned | mutableOwned | shared | exclusive
  deriving BEq, Repr

structure Capture where
  binding : Nat
  mode : CaptureMode

-- Binding IDs are resolved outside the closure. Reads here are runtime locals
-- from the environment, including the captures of nested literals.
def validCaptures (available writable params reads : List Nat) (entries : List Capture) : Bool :=
  let names := entries.map (·.binding)
  names.eraseDups == names &&
  entries.all (fun c => available.contains c.binding && !params.contains c.binding &&
    (c.mode != .exclusive || writable.contains c.binding)) &&
  reads.all (names.contains ·)

#guard validCaptures [1] [] [] [1] [⟨1, .mutableOwned⟩]
#guard !validCaptures [1] [] [] [1] []
#guard !validCaptures [1] [] [] [] [⟨1, .exclusive⟩]
#guard !validCaptures [1] [1] [] [] [⟨1, .shared⟩, ⟨1, .exclusive⟩]
#guard !validCaptures [1] [] [1] [] [⟨1, .owned⟩]

inductive Tier where
  | ordinary | shared | exclusive
  deriving BEq, Repr

-- An ordinary lookup includes its entire dereference search. Only absence
-- advances to another tier. Errors, including ambiguity, are terminal.
def select (writable : Bool) (lookup : Tier → Except String (Option Nat)) :
    Except String (Option (Tier × Nat)) := do
  for t in [Tier.ordinary, .shared, .exclusive] do
    if t != .exclusive || writable then
      if let some id ← lookup t then return some (t, id)
  return none

#guard (select true (fun _ => .ok (some 1))).toOption == some (some (.ordinary, 1))
#guard (select true (fun t => if t == .ordinary then .ok none else .ok (some 2))).toOption ==
  some (some (.shared, 2))
#guard (select true (fun t => if t == .shared then .error "ambiguous" else .ok none)).toOption == none
#guard (select false (fun t => .ok (if t == .exclusive then some 3 else none))).toOption == some none

end Reference.IteratorDraft

namespace Reference.IteratorDraft

inductive Consumer where
  | dependent | complete | escapes
  deriving BEq

-- Inner to outer, never past the statement or branch boundary.
def extent (path : List Consumer) : Option Nat :=
  match path with
  | [] | .escapes :: _ => none
  | .complete :: _ => some 0
  | .dependent :: rest => (extent rest).map Nat.succ

#guard extent [.dependent, .complete, .complete] == some 1
#guard extent [.escapes, .complete] == none
#guard extent [.dependent] == none

end Reference.IteratorDraft
