import Reference.BorrowCalls

namespace Reference.Borrows.Tests

open Proverb ContractLookup

private def journal : Ty := .named "Journal"
private def cache : Ty := .named "Cache"
private def tied (l : String) : Ty := .apply "Outer" [.indexed "Alive" [.var l]] []
private def needs (receiver : String) (args : List Term) : Ty :=
  .assoc "Source" (.param receiver) [] [] "Needs" args

private def bounds : Bounds :=
  [(journal, .fungible true), (cache, .fungible false),
   (needs "I" [], .borrows false true), (needs "F" [], .borrows true false),
   (tied "a", .fungible true), (tied "b", .fungible true)]

private def check := split bounds "a"
private def read : Group := .ref "a" .shr cache
private def write : Group := .ref "a" .mut journal
private def group (receiver : String) : Group := .other (needs receiver [.var "a"])
private def empty : Need := .tuple []

-- Mixed permissions, wrong modes, owned parts, and the group's own
-- lifetime hidden inside an otherwise fungible referent.
#guard check (.other .unit) == some ⟨empty, empty, true⟩
#guard check (.tuple [read, write]) ==
  some ⟨.tuple [.one 1, empty], .tuple [empty, .one 0], false⟩
#guard (check (.other journal)).isNone
#guard (check (.ref "a" .val journal)).isNone
#guard (check (.ref "b" .shr journal)).isNone
#guard (check (.ref "a" .mut (.named "Unmarked"))).isNone
#guard (check (.ref "a" .mut (tied "a"))).isNone
#guard (check (.ref "a" .mut (tied "b"))).isSome

-- The lifetime is erased only after checking the projection. Evidence
-- for another receiver, trait or member cannot supply the missing bound.
#guard check (group "I") == some ⟨.one 2, .one 2, true⟩
#guard check (group "F") == some ⟨.one 3, empty, false⟩
#guard split bounds "b" (.other (needs "I" [.var "b"])) == check (group "I")
#guard (check (group "G")).isNone
#guard (check (.other (needs "I" [.var "b"]))).isNone
#guard (check (.other (needs "I" []))).isNone
#guard (check (.other (.assoc "Other" (.param "I") [] [] "Needs" [.var "a"]))).isNone
#guard (check (.other (.assoc "Source" (.param "I") [] [] "Item" [.var "a"]))).isNone
#guard (check (.other (.assoc "Source" (.param "I") [journal] [] "Needs" [.var "a"]))).isNone
#guard (check (.other (.assoc "Source" (.param "I") [] [.nat 1] "Needs" [.var "a"]))).isNone
#guard (check (.tuple [write, .tuple [read]])).map Split.send == some false
#guard (check (.tuple [read, .tuple [group "F"]])).map Split.copy == some true
#guard (check (.tuple [read, group "I"])).map Split.copy == some false
#guard check (.merged read (group "F")) ==
  some ⟨.tuple [.one 1, .one 3], .merged empty empty, false⟩
#guard (check (.merged read read)).map Split.copy == some false

-- Feed the exclusive half to the existing permission lookup. One journal
-- serves alternating sides, never simultaneous tuple members.
private def fromOne (g : Group) (source : Group := write) : Option (List Held) := do
  let held ← check source
  let want ← check g
  findParts [held.exclusive] [want.exclusive]

#guard fromOne (.merged write write) == some [(0, []), (0, [])]
#guard (fromOne (.tuple [write, write])).isNone
#guard (fromOne (.merged write (.tuple [write, write]))).isNone
#guard (fromOne (group "I")).isNone
#guard fromOne (group "F") == some []
#guard (fromOne (.tuple [group "I", group "I"]) (group "I")).isNone
#guard fromOne (.merged (group "I") (group "I")) (group "I") == some [(0, []), (0, [])]

-- Grow the same context around a valid and an invalid leaf. Vary the
-- depth, side, constructor and sibling without relying on a source parser.
private def nest : Nat → Nat → Group → Group
  | 0, _, leaf => leaf
  | depth + 1, seed, leaf =>
    let next := (1664525 * seed + 1013904223) % 4294967296
    let inner := nest depth next leaf
    let sibling := if next % 7 < 3 then read else group "F"
    match (next / 65536) % 4 with
    | 0 => .merged inner sibling
    | 1 => .merged sibling inner
    | 2 => .tuple [sibling, inner]
    | _ => .tuple [inner, sibling]

#guard (List.range 128).all fun seed =>
  let wrap := nest (1 + seed % 8) seed
  (check (wrap write)).map Split.copy == some false &&
    (check (wrap (.ref "a" .mut (tied "a")))).isNone &&
    (check (wrap (.other journal))).isNone

/-! Lookup with both modes in declaration order. The paths on each
right-hand side refer to places in the scope on the left. -/
private def inspectJournal : Group := .ref "a" .shr journal
private def changeCache : Group := .ref "a" .mut cache

private def call (scope needs : List Group) (unnamed : List Nat := [])
    (written : List (Nat × List Held) := []) (live : List (Held × Mode) := []) :
    Option (List Held) :=
  lookup bounds (scope.map ("a", ·)) (needs.map ("a", ·)) unnamed written live

-- Unit consumes no place. Shared requests can read a mutable permission.
#guard call [] [.tuple [.other .unit, .merged (.tuple []) (.tuple [])]] == some []
#guard call [write, read] [.tuple [read, write], read] == some [(1, []), (0, []), (1, [])]
#guard call [write] [inspectJournal, inspectJournal] == some [(0, []), (0, [])]
#guard (call [inspectJournal] [write]).isNone
#guard (call [write] [inspectJournal, write]).isNone
#guard (call [write] [write, inspectJournal]).isNone
#guard (call [write] [.tuple [write, write]]).isNone
#guard (call [write] [.other journal]).isNone

-- No retry after selecting the most recent permission. Prefer an unnamed
-- one, and reserve an explicit entry even when it comes last.
#guard (call [write, inspectJournal] [.tuple [inspectJournal, write]]).isNone
#guard call [write, inspectJournal] [.tuple [inspectJournal, write]] [1] ==
  some [(1, []), (0, [])]
#guard call [write, inspectJournal] [inspectJournal, write] [] [(1, [(0, [])])] ==
  some [(1, []), (0, [])]
#guard (call [write] [write, inspectJournal] [] [(1, [(0, [])])]).isNone
#guard (call [read] [read] [] [(0, [(0, [])]), (0, [(0, [])])]).isNone
#guard (call [write] [write] [] [(0, [])]).isNone
#guard (call [write, read] [.tuple [read, write]] [] [(0, [(0, []), (1, [])])]).isNone
#guard call [write, read] [.tuple [read, write]] [] [(0, [(1, []), (0, [])])] ==
  some [(1, []), (0, [])]

-- An unknown group is an indivisible entry, matched modulo its lifetime.
#guard lookup bounds [("b", .other (needs "I" [.var "b"]))] [("a", group "I")] ==
  some [(0, [])]
#guard (call [group "I"] [group "F"]).isNone
#guard (call [group "I"] [group "I", group "I"]).isNone
#guard call [group "F"] [group "F", group "F"] == some [(0, []), (0, [])]
#guard call [group "I"] [.merged (group "I") (group "I")] == some [(0, []), (0, [])]

-- Reading and writing the same place is forbidden even on opposite
-- sides. This also holds when two different paths may name that place.
#guard call [write] [.merged write write] [] [(0, [(0, []), (0, [])])] ==
  some [(0, []), (0, [])]
#guard (call [write] [.merged write inspectJournal]).isNone
#guard (call [write] [.merged inspectJournal write] [] [(0, [(0, []), (0, [])])]).isNone
#guard (call [.merged write write] [.merged inspectJournal write]).isNone
#guard call [write, write] [.merged inspectJournal write] == some [(0, []), (1, [])]
#guard call [.merged read write] [read, write] == some [(0, [0]), (0, [1])]
#guard call [.merged write changeCache, write] [write, changeCache] ==
  some [(1, []), (0, [1])]
#guard (call [.merged write changeCache] [write, changeCache]).isNone
#guard call [.merged write changeCache] [.merged changeCache write] ==
  some [(0, [1]), (0, [0])]
#guard (call [.merged write changeCache] [.merged changeCache write, write]).isNone
#guard call [.merged write (.tuple [write, changeCache])] [write, changeCache] ==
  some [(0, [1, 0]), (0, [1, 1])]
#guard call [.merged (.tuple [write, .merged changeCache write]) write] [changeCache, write] ==
  some [(0, [0, 1, 0]), (0, [0, 0])]

-- A loan from the first exclusive side blocks the second until it ends,
-- even if the program explicitly selects the other path.
private def either := Group.merged write changeCache
#guard (call [either] [changeCache] (live := [((0, [0]), .mut)])).isNone
#guard (call [either] [changeCache] [] [(0, [(0, [1])])] [((0, [0]), .shr)]).isNone
#guard call [either] [changeCache] == some [(0, [1])]
#guard call [either] [inspectJournal] (live := [((0, [0]), .shr)]) == some [(0, [0])]
#guard (call [either] [write] (live := [((0, [0]), .shr)])).isNone
#guard call [.merged read write] [write] (live := [((0, [0]), .shr)]) == some [(0, [1])]
#guard call [.merged read write] [read] (live := [((0, [1]), .mut)]) == some [(0, [0])]

-- Keep one exclusive leaf among arbitrarily nested shared siblings.
-- Changing one of two alternating uses to a read must reject the call.
#guard (List.range 128).all fun seed =>
  let wrap := nest (1 + seed % 8) seed
  let scope := [write, read, group "F"]
  (call scope [wrap (.merged write write)]).isSome &&
    (call scope [wrap (.merged write inspectJournal)]).isNone &&
    (call scope [wrap (.tuple [write, write])]).isNone

/-! Loan extents over successive calls. -/
private def runCall (s : CallState) (c : Call) : Option CallResult :=
  s.invoke bounds [("a", write), ("a", group "I")] c

private def pass : Call := { entries := [{ binder := "a", type := group "I" }] }
private def single : Entry := { binder := "a", type := write, namedLifetime := true }
private def keep : Call := { entries := [single], retained := ["a"] }

-- A group must be elided, including in the method implementation. A
-- tuple entry cannot become an ordinary tuple parameter by giving it a name.
#guard (runCall {} { pass with retained := ["a"] }).isNone
#guard (runCall {} { entries := [{ binder := "a", type := group "I", namedLifetime := true }] }).isNone
#guard (runCall {} { keep with entries := [{ single with declaredUnknown := true }] }).isNone
#guard (runCall {} { keep with entries := [{ binder := "a", type := .tuple [write] }] }).isNone
#guard (runCall {} { keep with entries := [{ binder := "a", type := .merged write write }] }).isNone
#guard (runCall {} { keep with reserved := [("b", (0, []), .mut)] }).isNone

private def ordinaryLoan : Option Bool := do
  let ordinary : Call := { reserved := [("b", (0, []), .mut)], retained := ["b"] }
  let result ← runCall {} ordinary
  return (runCall result.state keep).isNone &&
    (runCall (result.state.endUse (0, "b")) keep).isSome

#guard ordinaryLoan == some true

private def groupCalls : Option Bool := do
  let a ← runCall {} pass
  let b ← runCall a.state pass
  let c ← runCall b.state { entries := [{ binder := "a", type := .merged write write }] }
  let d ← runCall c.state keep
  return a.places == [(1, [])] && b.places == a.places &&
    c.places == [(0, []), (0, [])] && c.origins.isEmpty &&
    (runCall d.state keep).isNone && (runCall (d.state.endUse (3, "a")) keep).isSome

#guard groupCalls == some true

-- Two results may each keep a shared reborrow from an exclusive entry.
-- Releasing one result does not release the other's loan.
private def sharedResults : Option Bool := do
  let see := { keep with entries := [{ single with type := inspectJournal }] }
  let a ← runCall {} see
  let b ← runCall a.state see
  let firstDone := b.state.endUse (0, "a")
  return (runCall firstDone keep).isNone &&
    (runCall (firstDone.endUse (1, "a")) keep).isSome

#guard sharedResults == some true

-- A result from one side of Merged keeps the other side unavailable,
-- even for a written argument, until the result's last use.
private def switchAfterUse : Option Bool := do
  let scope := [("a", either)]
  let see := { keep with entries := [{ single with type := inspectJournal }] }
  let change := { pass with entries := [{ binder := "a", type := changeCache }] }
  let writtenCall := { change with written := [(0, [(0, [1])])] }
  let a ← CallState.invoke {} bounds scope see
  let done := a.state.endUse (0, "a")
  return a.places == [(0, [0])] && (a.state.invoke bounds scope change).isNone &&
    (a.state.invoke bounds scope writtenCall).isNone && (done.invoke bounds scope change).isSome &&
    (done.invoke bounds scope writtenCall).isSome

#guard switchAfterUse == some true

private def pairArg : Argument :=
  { place := (0, []), type := .tuple [.ref "a" .mut, .ref "a" .mut] }
private def pairCall : Call := { arguments := [pairArg] }
private def project (i : Nat) : Call :=
  { arguments := [{ place := (0, [i]), type := .ref "a" .mut }] }

-- Ordinary reference tuples have no Fungible requirement. Each exclusive
-- component gets a fresh origin, including on later calls at the same site.
private def tupleCalls : Option Bool := do
  let a ← runCall {} pairCall
  let b ← runCall a.state { pairCall with retained := ["a"] }
  let done := b.state.endUse (1, "a")
  return a.origins.length == 2 && a.origins.eraseDups.length == 2 &&
    b.origins.length == 2 && b.origins.all (fun x => !a.origins.contains x) &&
    (runCall b.state pairCall).isNone && (runCall b.state (project 1)).isNone &&
    (runCall done pairCall).isSome

#guard tupleCalls == some true
#guard (runCall {} { arguments := [pairArg, pairArg] }).isNone
#guard (runCall {} { arguments := [{ pairArg with access := .shr }] }).isNone
#guard (runCall {} { arguments := [{ pairArg with access := .mut }] }).isSome

-- A result can keep one component live while its sibling is reborrowed.
-- A binding of the whole tuple still conflicts with the live component.
private def splitResult : Option Bool := do
  let arg := { pairArg with type := .tuple [.ref "a" .mut, .ref "b" .mut] }
  let a ← runCall {} { arguments := [arg], retained := ["a"] }
  let b ← runCall a.state (project 1)
  return (runCall b.state (project 0)).isNone && (b.state.transfer pairArg).isNone &&
    (runCall (b.state.endUse (0, "a")) pairCall).isSome

#guard splitResult == some true

private def moves : Option Bool := do
  let bound ← CallState.transfer {} pairArg
  let mixed := { pairArg with type := .tuple [.value true, .ref "a" .mut] }
  let moved ← runCall {} { arguments := [mixed] }
  let part := { pairArg with type := .tuple [.ref "a" .mut true, .ref "b" .mut] }
  let used ← runCall {} { arguments := [part], retained := ["a"] }
  let done := used.state.endUse (0, "a")
  return (runCall bound pairCall).isNone && (runCall moved.state (project 1)).isNone &&
    (runCall done (project 0)).isNone && (runCall done (project 1)).isSome &&
    (runCall {} { arguments := [{ part with access := .mut }] }).isNone

#guard moves == some true

-- Put one exclusive leaf at different depths and tuple positions. A
-- result tied to that leaf blocks another call until its last use. A
-- result tied only to the shared siblings permits immediate reuse.
private def nestedArgument : Nat → Nat → Component
  | 0, _ => .ref "held" .mut
  | depth + 1, seed =>
    let next := (1664525 * seed + 1013904223) % 4294967296
    let child := nestedArgument depth next
    let sibling := Component.ref "read" .shr
    if next < 2147483648 then .tuple [child, sibling] else .tuple [sibling, child]

private def reuse (seed : Nat) : Option Bool := do
  let arg := { pairArg with type := nestedArgument (1 + seed % 7) seed }
  let both : Call := { arguments := [arg], entries := pass.entries }
  let held ← runCall {} { both with retained := ["held"] }
  let released := held.state.endUse (0, "held")
  let shared ← runCall released { both with retained := ["read"] }
  return (runCall held.state both).isNone && (runCall shared.state both).isSome &&
    (runCall released { arguments := [{ arg with access := .shr }] }).isNone

#guard (List.range 128).all fun seed => reuse seed == some true

end Reference.Borrows.Tests
