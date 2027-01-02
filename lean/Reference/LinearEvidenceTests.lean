import Reference.LinearEvidence

namespace Reference.Shared.LinearEvidence.Tests

-- Core Nat.sub, independently of how a source subtraction is elaborated.
-- d = a - b implies d <= a. Both leaves contradict a + 1 <= d.
private def diff : Problem :=
  {goal := some (.atom "d", .atom "a"), facts := [],
   differences := [("d",.atom "a",.atom "b")]}

-- Left uses d + b <= a and 0 <= b. Right uses d <= 0 and 0 <= a.
private def nonnegative : Evidence :=
  .leaf ⟨"939180929181969181918293918096", "908081908181918281",
    ["a","d","b","deny","le:case:0"]⟩
private def truncated : Evidence :=
  .leaf ⟨"929180929181969181908096", "908081908181918081",
    ["a","d","deny","le:case:0"]⟩

private def verdict (a b : Evidence) :=
  decideEvidence diff {tree := .split "d" a b} none none

#guard verdict nonnegative truncated == "accept"
#guard verdict nonnegative .missing == "gap"
#guard verdict .missing truncated == "gap"
#guard verdict truncated nonnegative == "invalid-certificate"
#guard verdict nonnegative nonnegative == "invalid-certificate"
-- Atom order d, a, b. A bogus value of d must not refute the bound.
#guard decideEvidence diff {} (some [1,0,3]) none == "gap"

private def positive := {diff with goal := some (.num 1,.atom "d")}
#guard decideEvidence positive {} (some [0,1,3]) none == "reject"
#guard decideEvidence positive {} (some [0,3,1]) none == "gap"

private def fixed : Problem :=
  {goal := some (.atom "i", .atom "len:b"), facts := [], arrays := [("b",4)]}
-- Neither a witness against just the written goal nor an incorrect one
-- against the rewrite can justify a rejection.
#guard decideEvidence fixed {} (some [2,1]) none == "gap"
#guard decideEvidence fixed {} (some [2,1]) (some [4]) == "gap"
#guard decideEvidence fixed {} none (some [5]) == "gap"
#guard decideEvidence fixed {} (some [5,4]) (some [5]) == "reject"

-- Both leaves can use the denied goal 2 <= x and h : x <= 1.
-- The extra splits are redundant but each split fact is reachable.
private def bounded : Problem :=
  {goal := some (.atom "x",.num 1), facts := [("h",.atom "x",.num 1)],
   unequal := [("a",.atom "x",.num 2), ("b",.atom "x",.num 3),
               ("c",.atom "x",.num 4), ("d",.atom "x",.num 5),
               ("away",.atom "z",.atom "z")]}

private def tree : List String → Evidence
  | [] => .leaf ⟨"9190829180969180908196","908081908181",["x","deny","h"]⟩
  | key :: keys => .split key (tree keys) (tree keys)

private def checkDepth (keys : List String) :=
  decideEvidence bounded {tree := tree keys} none none

#guard checkDepth ["a","b","c"] == "accept"
#guard checkDepth ["a","b","c","d"] == "invalid-certificate"
#guard checkDepth ["a","away"] == "invalid-certificate"
#guard checkDepth ["a","a"] == "invalid-certificate"

-- Equal operands do not witness a refusal under a disequality.
private def ordered : Problem :=
  {goal := some (.atom "x",.atom "y"), facts := [],
   unequal := [("h",.atom "x",.atom "y")]}
#guard decideEvidence {ordered with goal := some (.num 1,.atom "x")} {}
    (some [0,0]) none == "gap"
#guard decideEvidence {ordered with goal := some (.num 1,.atom "x")} {}
    (some [0,1]) none == "reject"

end Reference.Shared.LinearEvidence.Tests
