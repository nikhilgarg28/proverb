import Std

/-! Size-change termination on a finite dependency graph. An edge records
relations from caller argument sizes to callee argument sizes. `strict`
means a proper structural subterm, `weak` equality or a non-strict bound.
Unknown projection sizes supply no relation. Closure includes complete
cycles; inspecting a single decreasing edge would be unsound.

This module checks the standard idempotent-closure criterion. The lemmas
below validate composition of size relations. They are not a proof of
source-to-core preservation or, by themselves, the global SCT theorem.
-/
namespace Proverb.SizeChange

inductive Rel where
  | unknown | weak | strict
  deriving BEq, Repr, DecidableEq, Inhabited

def Rel.compose : Rel → Rel → Rel
  | .unknown, _ | _, .unknown => .unknown
  | .strict, _ | _, .strict => .strict
  | .weak, .weak => .weak

def Rel.join : Rel → Rel → Rel
  | .strict, _ | _, .strict => .strict
  | .weak, _ | _, .weak => .weak
  | .unknown, .unknown => .unknown

def Rel.holds : Rel → Nat → Nat → Prop
  | .unknown, _, _ => True
  | .weak, caller, callee => callee ≤ caller
  | .strict, caller, callee => callee < caller

theorem Rel.compose_sound (r s : Rel) (a b c : Nat)
    (h₁ : r.holds a b) (h₂ : s.holds b c) :
    (r.compose s).holds a c := by
  cases r <;> cases s <;> simp_all [compose, holds] <;> omega

theorem Rel.join_sound (r s : Rel) (a b : Nat)
    (h₁ : r.holds a b) (h₂ : s.holds a b) :
    (r.join s).holds a b := by
  cases r <;> cases s <;> simp_all [join, holds]

structure Graph where
  source : Nat
  target : Nat
  rows : Nat
  cols : Nat
  entries : List Rel
  deriving BEq, Repr, Inhabited

def Graph.at (g : Graph) (row col : Nat) : Rel :=
  if row < g.rows && col < g.cols then
    g.entries[row * g.cols + col]?.getD .unknown else .unknown

def Graph.wellFormed (arities : List Nat) (g : Graph) : Bool :=
  arities[g.source]? == some g.rows && arities[g.target]? == some g.cols &&
  g.entries.length == g.rows * g.cols

def compose (a b : Graph) : Option Graph :=
  if a.target != b.source || a.cols != b.rows then none else
  some {
    source := a.source
    target := b.target
    rows := a.rows
    cols := b.cols
    entries := (List.range a.rows).flatMap fun i =>
      (List.range b.cols).map fun j =>
        (List.range a.cols).foldl (fun r k =>
          r.join ((a.at i k).compose (b.at k j))) .unknown }

/-- Work-list closure. Only well-formed graphs of the fixed finite arities
can be inserted. There are three choices per matrix entry; no query-depth
or specialization limit is a language rule. -/
partial def close (known pending : List Graph) : List Graph :=
  match pending with
  | [] => known
  | edge :: rest =>
    let candidates := known.flatMap fun other =>
      (compose edge other).toList ++ (compose other edge).toList
    let fresh := candidates.foldl (fun out g =>
      if known.contains g || out.contains g then out else out ++ [g]) []
    close (known ++ fresh) (rest ++ fresh)

def Graph.descending (g : Graph) : Bool :=
  (List.range (min g.rows g.cols)).any (fun i => g.at i i == .strict)

def terminates (arities : List Nat) (edges : List Graph) : Bool :=
  if !edges.all (Graph.wellFormed arities) then false else
  let unique := edges.foldl (fun out g => if out.contains g then out else out ++ [g]) []
  (close unique unique).all fun g =>
    g.source != g.target || compose g g != some g || g.descending

private def edge (source target rows cols : Nat) (entries : List Rel) : Graph :=
  ⟨source,target,rows,cols,entries⟩

-- Fixed destination and a shrinking receiver.
#guard terminates [2] [edge 0 0 2 2 [.strict,.unknown,.unknown,.weak]]
-- Compensating growth is unknown; the receiver still descends.
#guard terminates [2] [edge 0 0 2 2 [.strict,.unknown,.unknown,.unknown]]
#guard !terminates [1] [edge 0 0 1 1 [.weak]]
#guard !terminates [1] [edge 0 0 1 1 [.unknown]]
-- Permutation can carry the descending thread round several calls.
#guard terminates [2] [edge 0 0 2 2 [.unknown,.strict,.weak,.unknown]]
-- A local decrease followed by a reset proves nothing about the cycle.
#guard !terminates [1,1] [edge 0 1 1 1 [.strict], edge 1 0 1 1 [.unknown]]
-- Mutual recursion with one weak and one strict edge is well founded.
#guard terminates [1,1] [edge 0 1 1 1 [.weak], edge 1 0 1 1 [.strict]]
-- Different branches cannot choose unrelated descending arguments forever.
#guard !terminates [2]
  [edge 0 0 2 2 [.strict,.unknown,.unknown,.unknown],
   edge 0 0 2 2 [.unknown,.unknown,.unknown,.strict]]
-- Zero-argument cycles and malformed dimensions are rejected.
#guard !terminates [0] [edge 0 0 0 0 []]
#guard !terminates [1] [edge 0 1 1 1 [.strict]]
#guard !terminates [2] [edge 0 0 2 2 [.strict]]

end Proverb.SizeChange
