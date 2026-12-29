import Reference.Validity.WrittenTrace
import Reference.Validity.VersionLoop

/-! External summaries need agree only on the union of actual back
writes, not on the number of paths or on an unrolling bound. -/
namespace Reference.Validity.WrittenBridge
open WrittenBlock WrittenLoop WrittenTrace WrittenStatus WrittenEffect
open JoinFactFresh JoinFactPath JoinFactLoop JoinFactMerge VersionPath VersionRead

variable (i : Loop) (p : Fact)

-- spec: elab.loop.writes
def BackWrite (w : Place) :=
  ∃ es, Trace (pass i) (.again i.label) es ∧ w ∈ es.flatMap places

-- spec: elab.loop.writes
theorem top_paths : assess ⟨i,p,.entered,.top⟩ = .known ↔
    ∀ es, Trace (pass i) (.again i.label) es → safe p es = true := by
  rw [header]
  constructor
  · exact fun h _ path => h _ (on_path p path)
  · intro h b path
    obtain ⟨es,t,eq⟩ := witness p (pass i) _ path
    exact eq.trans (h es t)

-- spec: elab.loop.writes logic.version
theorem unchanged (v : Versions) : assess ⟨i,p,.entered,.top⟩ = .known ↔
    ∀ es, Trace (pass i) (.again i.label) es →
      read (VersionPath.run v (es.flatMap places)) p = read v p := by
  simp only [top_paths,← WrittenEffect.reads]

-- spec: elab.loop.writes
theorem footprint_iff : assess ⟨i,p,.entered,.top⟩ = .known ↔
    ∀ w, BackWrite i w → ∀ a ∈ refs p, ¬Overlap w a := by
  rw [top_paths]
  simp only [safe,stable]
  constructor
  · rintro h w ⟨es,t,m⟩ a r
    exact h es t a r w m
  · exact fun h es t a r w m => h w ⟨es,t,m⟩ a r

-- spec: elab.loop.writes logic.version
theorem versioned (v : Versions) (ws : VersionLoop.Paths)
    (covers : ∀ w, w ∈ ws.flatten ↔ BackWrite i w) :
    VersionLoop.keep v ws p = .ok (read v p) ↔ assess ⟨i,p,.entered,.top⟩ = .known := by
  rw [footprint_iff,← show (∀ w ∈ ws.flatten, ∀ a ∈ refs p, ¬Overlap w a) ↔
      (∀ w, BackWrite i w → ∀ a ∈ refs p, ¬Overlap w a) by simp only [covers],
      ← VersionLoop.clear_iff]
  rw [VersionLoop.keep]
  split <;> simp_all

-- spec: elab.loop.writes logic.facts.exits
theorem reported (c : Context) (xs : List Edge) (before : p ∈ c.before) (ordinary : p ∉ c.kept)
    (covers : ∀ w, BackWrite i w ↔
      ∃ e ∈ xs, e.exit = .back ∧ w ∈ footprint e.events) :
    available (top c xs) p = true ↔ assess ⟨i,p,.entered,.top⟩ = .known := by
  rw [starts,or_iff_right ordinary,and_iff_right before,footprint_iff]
  simp only [covers]
  constructor
  · rintro h w ⟨e,m,b,j⟩ a r; exact h e m b a r w j
  · exact fun h e m b a r w j => h w ⟨e,m,b,j⟩ a r

end Reference.Validity.WrittenBridge
