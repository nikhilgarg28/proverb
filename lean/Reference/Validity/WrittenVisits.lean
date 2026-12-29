import Reference.Validity.WrittenBlock

/-! Visits to this top start on entry. Only a return to this same top
can extend a visit. A transfer to an enclosing loop never does so. -/
namespace Reference.Validity.WrittenVisits
open WrittenRoute WrittenRepeat

variable (l : Nat)

-- spec: elab.loop.writes
inductive Visit (P : Paths) : Paths where
  | first : Visit P ⟨.next,true⟩
  | again : P ⟨.again l,b⟩ → Visit P ⟨.next,c⟩ → Visit P ⟨.next,c && b⟩

-- spec: elab.loop.writes
theorem back (P : Paths) (r : Route) :
    Visit l P r ↔ r.exit = .next ∧ (r.clean = true ∨ P ⟨.again l,false⟩) := by
  constructor
  · intro h
    induction h with
    | first => exact ⟨rfl,.inl rfl⟩
    | @again b c hit _ ih =>
      refine ⟨rfl,?_⟩
      cases b
      · exact .inr hit
      · simpa using ih.2
  · rcases r with ⟨e,b⟩
    rintro ⟨h,k⟩
    change e = .next at h
    subst e
    cases b
    · exact .again (k.resolve_left (by decide)) .first
    · exact .first

-- spec: elab.loop.writes
def visits (rs : List Route) : List Route :=
  ⟨.next,true⟩ :: if (⟨.again l,false⟩ : Route) ∈ rs then [⟨.next,false⟩] else []

-- spec: elab.loop.writes
theorem to_top (h : Exact rs P) : Exact (visits l rs) (Visit l P) := by
  rintro ⟨e,b⟩
  rw [back,← h,visits]
  split <;> cases b <;> simp_all

-- spec: elab.loop.writes
def Preserved (P : Paths) := ∀ b, P ⟨.next,b⟩ → b = true

-- spec: elab.loop.writes
def EveryBack (P : Paths) := ∀ b, P ⟨.again l,b⟩ → b = true

-- spec: elab.loop.writes
theorem all_visits (P : Paths) : Preserved (Visit l P) ↔ EveryBack l P := by
  constructor
  · intro ok b h
    exact ok _ (.again h .first)
  · intro ok b h
    exact ((back ..).mp h).2.resolve_right fun d => absurd (ok _ d) (by decide)

-- spec: elab.loop.writes
theorem restored {P Q : Paths} (x : Preserved P) (y : Preserved Q) : Preserved (Then P Q) := by
  suffices ∀ r, Then P Q r → r.exit = .next → r.clean = true from fun b h => this _ h rfl
  intro r h
  cases h with
  | away _ e => exact fun k => absurd k e
  | @next b r left right =>
    cases r with
    | mk e c =>
      change e = .next → (b && c) = true
      rintro rfl
      rw [x _ left,y _ right]; rfl

-- spec: elab.loop.writes
theorem arrival (P Q : Paths) (live : ∃ b, Q ⟨.next,b⟩) :
    Preserved (Then (Visit l P) Q) ↔ EveryBack l P ∧ Preserved Q := by
  constructor
  · intro ok
    obtain ⟨b,path⟩ := live
    constructor
    · intro c h
      have v : Visit l P ⟨.next,c⟩ := .again h .first
      exact (Bool.and_eq_true_iff.mp (ok (c && b) (Then.next v path))).1
    · intro c q
      exact ok (true && c) (Then.next Visit.first q)
  · exact fun h => restored ((all_visits ..).mpr h.1) h.2

end Reference.Validity.WrittenVisits
