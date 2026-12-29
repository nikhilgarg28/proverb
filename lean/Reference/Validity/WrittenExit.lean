import Reference.Validity.WrittenVisits

/-! On a reachable exit both the earlier passes and the last path
matter. A break to this loop skips its else. A break to another loop
never joins here. -/
namespace Reference.Validity.WrittenExit
open WrittenRoute WrittenRepeat WrittenVisits

variable (l : Nat)

-- spec: elab.loop.writes
def Leaves (e : Exit) := e = .next ∨ e = .leave l

-- spec: elab.loop.writes
theorem finished (r : Route) :
    (finish l r).exit = .next ↔ Leaves l r.exit := by
  rw [finish,Leaves]
  split <;> simp_all

-- spec: elab.loop.writes
theorem unchanged (r : Route) : (finish l r).clean = r.clean := by
  rw [finish]; split <;> rfl

-- spec: elab.loop.writes
def AllEnds (P : Paths) := ∀ r, P r → Leaves l r.exit → r.clean = true

-- spec: elab.loop.writes
theorem preserved (P : Paths) (top : EveryBack l P) (tail : AllEnds l P) :
    Preserved (ThroughLoop l P) := by
  suffices ∀ r, ThroughLoop l P r → r.exit = .next → r.clean = true from fun _ h => this _ h rfl
  intro r h
  induction h with
  | last path _ =>
    rw [unchanged,finished]
    exact tail _ path
  | more hit _ ih =>
    rw [top _ hit]
    simpa [combine] using ih

-- spec: elab.loop.writes
theorem arrived {P : Paths} (h : P r) (e : Leaves l r.exit) :
    ThroughLoop l P ⟨.next,r.clean⟩ := by
  have no : r.exit ≠ .again l := by rcases e with e | e <;> simp [e]
  have eq : finish l r = ⟨.next,r.clean⟩ :=
    by rw [← (finished ..).mpr e,← unchanged l r]
  rw [← eq]
  exact .last h no

-- spec: elab.loop.writes
theorem after (P : Paths) (live : ∃ r, P r ∧ Leaves l r.exit) :
    Preserved (ThroughLoop l P) ↔ EveryBack l P ∧ AllEnds l P := by
  constructor
  · intro ok
    obtain ⟨r,m,e⟩ := live
    exact ⟨fun b h => (Bool.and_eq_true_iff.mp
      (ok (b && r.clean) (.more h (arrived l m e)))).1,
      fun _ p q => ok _ (arrived l p q)⟩
  · exact fun h => preserved l P h.1 h.2

end Reference.Validity.WrittenExit
