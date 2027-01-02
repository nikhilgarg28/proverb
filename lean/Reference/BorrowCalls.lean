import Reference.Borrows

/-! RFC 0245, `perm.borrows.again` and `perm.borrows.entry`. A sequence
of calls after typing. Input binders identify lifetimes in the callee's
signature, including distinct names for elided lifetimes. The caller
supplies the last-use events determined by RFC 0227. -/
namespace Reference.Borrows

open Proverb ContractLookup

/-- Ordinary tuple arguments need no Fungible evidence. A leaf marked
`original` requires its reference's own lifetime (`refs.part`). The
type checker supplies Copy for components other than references. -/
inductive Component where
  | ref (binder : String) (mode : Mode) (original : Bool := false)
  | tuple (parts : List Component)
  | value (copy : Bool)

structure Argument where
  place : Held
  type : Component
  /-- How the tuple place was reached: owned, through & or through &mut. -/
  access : Mode := .val

/-- An unknown parameter is treated as an entry. Even if its implementation
has only one reference, the declaration remains the authority. -/
structure Entry where
  binder : String
  type : Group
  namedLifetime : Bool := false
  declaredUnknown : Bool := false

private def Entry.single (e : Entry) : Bool :=
  !e.declaredUnknown && match e.type with
    | .ref .. => true
    | _ => false

structure Call where
  arguments : List Argument := []
  entries : List Entry := []
  /-- Binders whose use extends beyond this call, including in its result. -/
  retained : List String := []
  written : List (Nat × List Held) := []
  /-- Permissions lent to ordinary arguments, with their signature binders. -/
  reserved : List (String × Held × Mode) := []

/-- Instantiations of the same signature in two calls are independent. -/
abbrev Lifetime := Nat × String
private abbrev Loan := Lifetime × Held × Mode

/-- Tuple storage and the permission scope have separate slot indices.
They are stable over the sequence. A move leaves the place unavailable
even after all results are dead. -/
structure CallState where
  next : Nat := 0
  moved : List Held := []
  tuples : List Loan := []
  permissions : List Loan := []
  deriving Inhabited

def CallState.endUse (s : CallState) (l : Lifetime) : CallState :=
  { s with tuples := s.tuples.filter (·.1 != l), permissions := s.permissions.filter (·.1 != l) }

private def overlaps (a b : Held) : Bool :=
  a.1 == b.1 && (a.2.isPrefixOf b.2 || b.2.isPrefixOf a.2)

private def CallState.free (s : CallState) (place : Held) (mode : Mode) : Bool :=
  !s.moved.any (overlaps place) && s.tuples.all fun (_, p, m) =>
    !overlaps place p || (mode == .shr && m == .shr)

private partial def Component.copy : Component → Bool
  | .ref _ mode _ => mode == .shr
  | .tuple parts => parts.all Component.copy
  | .value copy => copy

private partial def Component.references : Component → Bool
  | .ref .. => true
  | .tuple parts => parts.all Component.references
  | .value _ => false

/-- An ordinary binding, assignment, storage or return of a tuple. A call
also uses this rule if the tuple contains an ordinary value. -/
def CallState.transfer (s : CallState) (arg : Argument) : Option CallState := do
  if arg.type.copy then
    guard (s.free arg.place .shr)
    return s
  guard (arg.access == .val && s.free arg.place .mut)
  return { s with moved := arg.place :: s.moved }

/-- Each exclusive reborrow has a fresh origin identified by its call and
place. Two exclusive uses of the same place in one call are rejected.
No origin is assigned to a permission or to a Merged side. -/
structure CallResult where
  state : CallState
  origins : List (Nat × Held) := []
  places : List Held := []
  deriving Inhabited

private partial def lend (r : CallResult) (place : Held) (access : Mode) :
    Component → Option CallResult
  | .tuple parts => do
    let mut out := r
    for (part, i) in parts.zipIdx do
      out ← lend out (place.1, place.2 ++ [i]) access part
    return out
  | .ref binder mode original => do
    let s := r.state
    guard (mode != .val && (mode != .mut || access != .shr) && s.free place mode)
    if original && mode == .mut then
      guard (access == .val)
      return { r with state := { s with moved := place :: s.moved } }
    let loan := ((s.next, binder), place, mode)
    let origins := if mode == .mut then (s.next, place) :: r.origins else r.origins
    return { r with state := { s with tuples := loan :: s.tuples }, origins }
  | .value _ => none

/-- Check all loans together before releasing any. A direct permission
reference may lend into a result. For every other entry the lifetime is
elided and ends at return, also when a trait parameter has been reduced
to a concrete reference in the implementation. -/
def CallState.invoke (s : CallState) (bounds : Bounds) (scope : List (String × Group))
    (call : Call) (unnamed : List Nat := []) : Option CallResult := do
  for e in call.entries do
    guard (e.single || (!e.namedLifetime && !call.retained.contains e.binder))
  let mut r : CallResult := { state := s }
  for arg in call.arguments do
    if arg.type.references then
      r ← lend r arg.place arg.access arg.type
    else
      r := { r with state := ← r.state.transfer arg }
  let wants := call.entries.map fun e => (e.binder, e.type)
  let found ← resolveEntries bounds scope wants unnamed call.written
    (call.reserved.map Prod.snd ++ s.permissions.map Prod.snd)
  let mut permissions := s.permissions
  for (binder, h, mode) in call.reserved do
    if call.retained.contains binder then
      permissions := ((s.next, binder), h, mode) :: permissions
  for (p, h) in found do
    let some e := call.entries[p.place.1]? | none
    if call.retained.contains e.binder then
      permissions := ((s.next, e.binder), h, if p.shared then .shr else .mut) :: permissions
  let tuples := r.state.tuples.filter fun ((i, l), _, _) =>
    i != s.next || call.retained.contains l
  let state := { r.state with permissions, tuples, next := s.next + 1 }
  return { r with state, places := found.map Prod.snd }

end Reference.Borrows
