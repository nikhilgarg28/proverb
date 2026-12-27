import Reference.Validity.Symbolic

/-! Which variant facts survive a symbolic write. This is a directed
test from the written place to the recorded fact. An index step on
both paths breaks the need for equal indices or matching suffixes. -/
namespace Reference.Validity.Retention
open Proverb.CoreSpec

variable {Tm LT : Type}

-- spec: core.check.case
inductive Index : RProj Tm → Prop where
  | element : Index (.elem i)
  | range : Index (.range lo hi)

-- spec: core.check.case
inductive Reaches : List (RProj Tm) → List (RProj Tm) → Prop where
  | root : Reaches [] ys
  | same : Reaches xs ys → Reaches (x :: xs) (x :: ys)
  | indices : Index x → Index y → Reaches (x :: xs) (y :: ys)

-- spec: core.check.case
theorem indexed {x : RProj Tm} : x.indexed = true ↔ Index x := by
  cases x <;> constructor <;> intro h <;> first | rfl | constructor | cases h

variable [DecidableEq Tm] {xs ys : List (RProj Tm)}

-- spec: core.check.case
theorem reach : mayLead xs ys = true ↔ Reaches xs ys := by
  induction xs generalizing ys with
  | nil => exact ⟨fun _ => .root, fun _ => rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => constructor <;> intro h <;> cases h
    | cons y ys =>
      simp only [mayLead, Bool.or_eq_true, Bool.and_eq_true, indexed, decide_eq_true_eq, ih]
      constructor
      · rintro (⟨a, b⟩ | ⟨rfl, h⟩)
        · exact .indices a b
        · exact .same h
      · intro h
        cases h with
        | same h => exact .inr ⟨rfl, h⟩
        | indices a b => exact .inl ⟨a, b⟩

-- spec: core.check.case
def Affects (p q : RPlace Tm) : Prop := p.root = q.root ∧ Reaches p.path q.path

variable {S S' : State Tm LT} {p : RPlace Tm} {c : Content Tm LT}
    {K : Logic Tm LT} {D : Decls Tm LT}

-- spec: core.check.case
theorem affects {p q : RPlace Tm} : p.mayLead q = true ↔ Affects p q := by
  simp [RPlace.mayLead, Affects, reach]

-- spec: core.check.case
theorem known (h : WritesHere K D S p c S') (q : RPlace Tm) (v : String) :
    (q, v) ∈ S'.known ↔ (q, v) ∈ S.known ∧ ¬ Affects p q := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  simp [State.forget, State.setContent, ← Bool.not_eq_true, affects]

-- spec: core.check.case
theorem payload (h : WritesHere K D S p c S') (q : RPlace Tm) (v : String) (t : Tm) :
    (q, v, t) ∈ S'.payloads ↔ (q, v, t) ∈ S.payloads ∧ ¬ Affects p q := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  simp [State.forget, State.setContent, ← Bool.not_eq_true, affects]

-- spec: core.check.case
def Retained (S : State Tm LT) (p q : RPlace Tm) : Prop :=
  (∀ e, S.payloadUnder p = some e → ¬ Affects e.1 q) ∧ ¬ Affects p q

-- spec: core.check.case
theorem write (h : Writes K D S p c S') (q : RPlace Tm) (v : String) (t : Tm) :
    ((q, v) ∈ S'.known ↔ (q, v) ∈ S.known ∧ Retained S p q) ∧
    ((q, v, t) ∈ S'.payloads ↔ (q, v, t) ∈ S.payloads ∧ Retained S p q) := by
  unfold Writes at h
  unfold Retained
  cases e : S.payloadUnder p with
  | none =>
    rw [e] at h
    simp [known h, payload h]
  | some arm =>
    rw [e] at h
    obtain ⟨_, first, second⟩ := h
    simp [known second, known first, payload second, payload first, and_assoc]

-- spec: core.check.case core.syntax.places
def Under (e : RPlace Tm × String × Tm) (p : RPlace Tm) : Prop :=
  e.1.root = p.root ∧ ∃ rest, (e.1.path ++ [.payload e.2.1]) ++ rest = p.path

-- spec: core.check.case core.syntax.places
theorem under_iff (e : RPlace Tm × String × Tm) (p : RPlace Tm) :
    (e.1.push (.payload e.2.1)).prefixOf p = true ↔ Under e p := by
  simp [RPlace.prefixOf, RPlace.push, Under, List.IsPrefix]
  intro _ _
  exact decide_eq_true_iff

-- spec: core.check.case
theorem selected (e : RPlace Tm × String × Tm) :
    S.payloadUnder p = some e ↔ Under e p ∧
      ∃ before after, S.payloads = before ++ e :: after ∧ ∀ a ∈ before, ¬ Under a p := by
  simp only [State.payloadUnder, List.find?_eq_some_iff_append, Bool.not_eq_true',
    ← Bool.not_eq_true, under_iff]

-- spec: core.check.case
theorem absent :
    S.payloadUnder p = none ↔ ∀ e ∈ S.payloads, ¬ Under e p := by
  simp only [State.payloadUnder, List.find?_eq_none, under_iff]

/-- Which value supplies the fields of a known variant. The first surviving
binding for this exact place and variant wins. Without one, the checker
uses the present whole content. -/
-- spec: core.check.case
inductive PayloadSource (p : RPlace Tm) (v : String) (whole : Tm) :
    List (RPlace Tm × String × Tm) → Tm → Prop where
  | none : PayloadSource p v whole [] whole
  | hit : PayloadSource p v whole ((p, v, t) :: tail) t
  | skip : (q ≠ p ∨ w ≠ v) → PayloadSource p v whole tail t →
      PayloadSource p v whole ((q, w, u) :: tail) t

-- spec: core.check.case
theorem payload_source {v : String} {whole out : Tm} :
    S.payloadTerm K p v whole = out ↔
      ∃ source, PayloadSource p v whole S.payloads source ∧ K.part source (.payload v) = out := by
  unfold State.payloadTerm
  induction S.payloads with
  | nil =>
    exact ⟨fun h => ⟨_, .none, h⟩, fun ⟨_, src, h⟩ => by cases src; exact h⟩
  | cons entry rest ih =>
    obtain ⟨q,w,u⟩ := entry
    by_cases key : q = p ∧ w = v
    · obtain ⟨rfl, rfl⟩ := key
      simp only [List.find?_cons, decide_true, Bool.and_self]
      constructor
      · intro h; exact ⟨_, .hit, h⟩
      · rintro ⟨_, src, h⟩
        cases src with
        | hit => exact h
        | skip missed _ => simp at missed
    · have missed : q ≠ p ∨ w ≠ v := by grind
      have no : (decide (q = p) && decide (w = v)) = false := by
        simpa only [← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq] using key
      simp only [List.find?_cons, no, ih]
      constructor
      · rintro ⟨_, src, h⟩; exact ⟨_, .skip missed src, h⟩
      · rintro ⟨_, src, h⟩
        cases src with
        | hit => simp at key
        | skip _ sub => exact ⟨_, sub, h⟩

end Reference.Validity.Retention
