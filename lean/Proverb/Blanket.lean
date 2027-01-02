import Std

/-! RFC 0244. Both checkers supply the non-decreasing receiver edges.
An old edge costs zero, an edge needing the blanket allowance costs one.
Along any path the rank must pay for every marked edge. -/
namespace Proverb.Blanket

structure Edge where
  src : String
  dst : String
  marked : Bool
  deriving Repr, Inhabited

abbrev Ranks := Std.HashMap String Nat

def Edge.cost (e : Edge) : Nat := if e.marked then 1 else 0

def Edge.valid (r : Ranks) (e : Edge) : Bool :=
  decide (r.getD e.dst 0 + e.cost ≤ r.getD e.src 0)

/-- Relax in either declaration order. In a legal graph delete zero-cost
cycles from a longest path. At most edges.length steps are left. We check
the certificate independently, so the proof does not depend on the solver. -/
def ranks (edges : List Edge) : Ranks := Id.run do
  let mut r : Ranks := {}
  if !edges.any (·.marked) then return r
  for _ in edges do
    let mut changed := false
    for e in edges do
      if !e.valid r then
        r := r.insert e.src (r.getD e.dst 0 + e.cost)
        changed := true
    if !changed then break
  return r

def accepts (edges : List Edge) : Bool := edges.all (Edge.valid (ranks edges))

/-- Reachability includes paths through ordinary decreasing-argument
edges. Even a single marked edge on the return path is too many. -/
inductive Path (edges : List Edge) : String → String → Prop
  | nil (a) : Path edges a a
  | cons {a b c mark} : Edge.mk a b mark ∈ edges → Path edges b c → Path edges a c

theorem Path.rank {edges : List Edge} {a b : String} (p : Path edges a b)
    (ok : accepts edges = true) : (ranks edges).getD b 0 ≤ (ranks edges).getD a 0 := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons mem _ ih =>
    have hr := of_decide_eq_true (List.all_eq_true.mp ok _ mem)
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _) hr)

theorem noMarkedReturn {edges : List Edge} {a b : String} (ok : accepts edges = true)
    (step : Edge.mk a b true ∈ edges) : ¬ Path edges b a := by
  intro p
  have hr := of_decide_eq_true (List.all_eq_true.mp ok _ step)
  exact Nat.not_succ_le_self _ (Nat.le_trans hr (p.rank ok))

/-- The measures of a goal after substitution. The old occurrence test
gives the required size inequalities at every instantiation. -/
structure Goal where
  receiver : Nat
  trait : String
  whole : Nat

/-- A plain search or normalization step, oriented child before parent.
A marked edge can change the whole goal without any bound. -/
def Step (edges : List Edge) (child parent : Goal) : Prop :=
  child.receiver < parent.receiver ∨
    (child.receiver ≤ parent.receiver ∧
      ∃ mark, Edge.mk parent.trait child.trait mark ∈ edges ∧
        (mark = true ∨ child.whole < parent.whole))

def key (r : Ranks) (g : Goal) : Nat × Nat × Nat :=
  (g.receiver, r.getD g.trait 0, g.whole)

abbrev Order := Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)

theorem decreases {edges : List Edge} (ok : accepts edges = true)
    {c p : Goal} (h : Step edges c p) :
    Order (key (ranks edges) c) (key (ranks edges) p) := by
  rcases h with h | ⟨le, m, mem, smaller⟩
  · exact Prod.Lex.left _ _ h
  have hr := List.all_eq_true.mp ok _ mem
  have hr := of_decide_eq_true hr
  simp only [Edge.cost] at hr
  unfold key
  by_cases lt : c.receiver < p.receiver
  · exact Prod.Lex.left _ _ lt
  rw [show c.receiver = p.receiver by omega]
  apply Prod.Lex.right
  by_cases drop : (ranks edges).getD c.trait 0 < (ranks edges).getD p.trait 0
  · exact Prod.Lex.left _ _ drop
  have eq : (ranks edges).getD c.trait 0 = (ranks edges).getD p.trait 0 := by omega
  rw [eq]
  apply Prod.Lex.right
  rcases smaller with hm | hs
  · simp [hm] at hr
    omega
  · exact hs

theorem terminates {edges : List Edge} (ok : accepts edges = true) :
    WellFounded (Step edges) := by
  have wf : WellFounded Order :=
    @WellFoundedRelation.wf (Nat × Nat × Nat) inferInstance
  exact Subrelation.wf (fun h => decreases ok h) (InvImage.wf (key (ranks edges)) wf)

end Proverb.Blanket
