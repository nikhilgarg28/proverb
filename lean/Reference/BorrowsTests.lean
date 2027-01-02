import Reference.Borrows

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

end Reference.Borrows.Tests
