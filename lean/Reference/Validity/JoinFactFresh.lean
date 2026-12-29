import Reference.Validity.VersionRead
import Reference.Validity.Traversal

/-! Exact propositions are compared in the vocabulary of the join point. Resolved place names include field paths. A back edge contributes all of its writes, including implicit writes from loans and cleanup. Kept facts are those separately justified on entry and at every back edge. -/
namespace Reference.Validity.JoinFactFresh
open VersionRead VersionPath

-- spec: logic.facts.exits
abbrev Fact := Tree Place

-- spec: logic.facts.exits
def Stable (ws : List Place) (p : Fact) :=
  ∀ a ∈ refs p, ∀ w ∈ ws, ¬Overlap w a

-- spec: logic.facts.exits
def untouched (ws : List Place) (p : Fact) :=
  (refs p).all fun a => ws.all fun w => !(touches w a)

-- spec: logic.facts.exits
theorem stable (ws : List Place) (p : Fact) :
    untouched ws p = true ↔ Stable ws p := by
  simp only [untouched,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,overlap,Stable]

-- spec: logic.facts.exits logic.version
theorem versions (v : Versions) (ws : List Place) (p : Fact) :
    untouched ws p = true ↔ read (run v ws) p = read v p := by
  rw [stable,survives]; rfl

-- spec: logic.facts.exits elab.loop.writes
theorem back (v : Versions) (paths : List (List Place)) (p : Fact) :
    untouched paths.flatten p = true ↔ ∀ ws ∈ paths, read (run v ws) p = read v p := by
  rw [stable,across_paths]
  exact ⟨fun g w m a h => g a h w m,fun g a h w m => g w m a h⟩

-- spec: logic.facts.exits
theorem parts (left right : List Place) (p : Fact) :
    Stable (left ++ right) p ↔ Stable left p ∧ Stable right p := by
  constructor
  · intro h
    exact ⟨fun a m w n => h a m w (List.mem_append_left _ n),
           fun a m w n => h a m w (List.mem_append_right _ n)⟩
  · rintro ⟨l,r⟩ a m w n
    exact (List.mem_append.mp n).elim (l a m w) (r a m w)

-- spec: logic.facts.exits
def Visible (scope : Nat → Bool) (p : Fact) :=
  ∀ a ∈ refs p, scope a.home = true

-- spec: logic.facts.exits
def visible (scope : Nat → Bool) (p : Fact) :=
  (refs p).all fun a => scope a.home

-- spec: logic.facts.exits
theorem in_scope (scope : Nat → Bool) (p : Fact) :
    visible scope p = true ↔ Visible scope p := List.all_eq_true

/-- The query is a proposition transported to the current names. All
read identities, including projections, participate in equality. -/
-- spec: logic.facts.exits
def contains (ps : List Fact) (p : Fact) := ps.any fun q => decide (q = p)

-- spec: logic.facts.exits
theorem member (ps : List Fact) (p : Fact) : contains ps p = true ↔ p ∈ ps := by
  simp only [contains,List.any_eq_true,decide_eq_true_eq,exists_eq_right]

-- spec: logic.facts.exits elab.loop.writes
structure Top where
  before : List Fact
  backEdges : List (List Place)
  kept : List Fact

-- spec: logic.facts.exits elab.loop.writes
def available (i : Top) (p : Fact) : Bool :=
  contains i.kept p || (contains i.before p && untouched i.backEdges.flatten p)

-- spec: logic.facts.exits elab.loop.writes
def Known (i : Top) (p : Fact) :=
  p ∈ i.kept ∨ (p ∈ i.before ∧ ∀ path ∈ i.backEdges, Stable path p)

-- spec: logic.facts.exits elab.loop.writes
theorem known (i : Top) (p : Fact) : available i p = true ↔ Known i p := by
  simp only [available,Known,Bool.or_eq_true,Bool.and_eq_true,member,stable]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact ⟨fun h ws m a r w t => h a r w (List.mem_flatten.mpr ⟨ws,m,t⟩),fun h a r w m => by
    obtain ⟨ws,n,y⟩ := List.mem_flatten.mp m
    exact h ws n a r w y⟩

end Reference.Validity.JoinFactFresh
