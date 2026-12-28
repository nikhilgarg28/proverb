import Reference.Validity.VersionRead

/-! An observation of a fact from before a loop, at the loop top.
The control-flow judgment supplies the path-back write footprints,
including ordinary expansions and cleanup. Failure here means the
*old evidence* is unavailable. It does not preclude a new proof. -/
namespace Reference.Validity.VersionLoop
open VersionPath VersionRead

-- spec: logic.version elab.loop.writes
abbrev Paths := List (List Place)

-- spec: logic.version elab.loop.writes
def clear (x : Tree Place) (paths : Paths) :=
  paths.all fun ws => ws.all fun w => (refs x).all (fun p => !touches w p)

-- spec: logic.version elab.loop.writes
theorem clear_iff (x : Tree Place) (paths : Paths) :
    clear x paths = true ↔ ∀ w ∈ paths.flatten, ∀ p ∈ refs x, ¬Overlap w p := by
  simp only [clear,List.all_eq_true,Bool.not_eq_true',← overlap,Bool.not_eq_true]
  constructor
  · intro h w m
    obtain ⟨ws,a,b⟩ := List.mem_flatten.mp m
    exact h ws a w b
  · intro h ws m w a; exact h w (List.mem_flatten.mpr ⟨_,m,a⟩)

-- spec: logic.version elab.loop.writes
def keep (v : Versions) (paths : Paths) (x : Tree Place) : Except Unit Statement :=
  if clear x paths then .ok (read v x) else .error ()

-- spec: logic.version elab.loop.writes
def Available (v : Versions) (paths : Paths) (x : Tree Place) (q : Statement) :=
  q = read v x ∧ ∀ ws ∈ paths, read (run v ws) x = q

-- spec: logic.version elab.loop.writes
theorem kept (v : Versions) (paths : Paths) (x : Tree Place) (q : Statement) :
    keep v paths x = .ok q ↔ Available v paths x q := by
  constructor
  · unfold keep; split
    · next h => intro e; cases e; exact ⟨rfl,(across_paths ..).mpr ((clear_iff ..).mp h)⟩
    · intro h; cases h
  · rintro ⟨rfl,h⟩; rw [keep,ite_eq_left ((clear_iff ..).mpr ((across_paths ..).mp h))]

-- spec: logic.version elab.loop.writes
def stage (v : Versions) (paths : Paths) :=
  Stage.ofDecision (keep v paths) (Available v paths) (kept v paths)

-- spec: logic.version elab.loop.writes
theorem reorder (v : Versions) (x : Tree Place) {a b : Paths} (agree : ∀ w, w ∈ a.flatten ↔ w ∈ b.flatten) :
    keep v a x = keep v b x := by
  have eq : clear x a = true ↔ clear x b = true := by simp only [clear_iff,agree]
  unfold keep; simp only [eq]

-- spec: logic.version elab.loop.writes
theorem repeated (v : Versions) (h : Available v paths x q)
    (visits : Paths) (ok : ∀ ws ∈ visits, ws ∈ paths) :
    read (run v visits.flatten) x = q := by
  obtain ⟨rfl,h⟩ := h
  apply (survives ..).mpr
  intro p m w hit
  obtain ⟨ws,b,c⟩ := List.mem_flatten.mp hit
  exact (across_paths ..).mp h w (List.mem_flatten.mpr ⟨_,ok ws b,c⟩) p m

-- spec: logic.version elab.loop.writes
def yIsOne : Tree Place := .app (.app (.rigid 2) (.ref ⟨0,[1]⟩)) (.rigid 1)

-- spec: logic.version elab.loop.writes
theorem unwritten (v : Versions) :
    keep v [[⟨0,[0]⟩,⟨1,[]⟩]] yIsOne = .ok (read v yIsOne) := rfl

-- spec: logic.version elab.loop.writes
theorem written_field (v : Versions) :
    keep v [[⟨0,[1]⟩,⟨1,[]⟩]] yIsOne = .error () := rfl

end Reference.Validity.VersionLoop
