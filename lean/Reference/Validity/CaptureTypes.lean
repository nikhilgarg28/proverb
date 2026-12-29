import Reference.Validity.CaptureHistory

/-! The ordinary typing environment supplies the type of each resolved
entry and distinguishes propositions from other types. For a proof,
the syntax to transport is its proposition. Process every entry before
making it available to the next one. -/
namespace Reference.Validity.CaptureTypes
open CaptureAnchor CaptureHistory VersionRead VersionPath
open CaptureResolution (Binding)

-- spec: fn.capture.about fn.capture.fact
inductive Kind where
  | data | proof

-- spec: fn.capture.about fn.capture.fact
structure Descriptor where
  kind : Kind
  term : Tree Place

-- spec: fn.capture.about fn.capture.fact
abbrev Schema := Binding → Descriptor

-- spec: fn.capture.about fn.capture.fact
structure Field where
  binding : Binding
  inside : Tree Place

variable (d : Schema)

-- spec: fn.capture.about
inductive Layout : List Binding → List Binding → List Field → Prop where
  | nil : Layout bs [] []
  | cons : Rebased bs (d b).term y → Layout (bs ++ [b]) xs ys →
      Layout bs (b :: xs) (⟨b,y⟩ :: ys)

-- spec: fn.capture.about
def build (bs : List Binding) : List Binding → Except Unit (List Field)
  | [] => .ok []
  | b :: xs => do
    let y ← rewriteType bs (d b).term
    let ys ← build (bs ++ [b]) xs
    return ⟨b,y⟩ :: ys

-- spec: fn.capture.about
theorem built (bs xs : List Binding) (ys : List Field) :
    build d bs xs = .ok ys ↔ Layout d bs xs ys := by
  induction xs generalizing bs ys with
  | nil =>
    rw [build,Except.ok.injEq]
    exact ⟨by rintro rfl; constructor,by intro h; cases h; rfl⟩
  | cons b xs ih =>
    rw [build]
    simp only [bind_ok,rebased,ih,pure,Except.pure,Except.ok.injEq]
    constructor
    · rintro ⟨y,a,tail,g,rfl⟩; exact .cons a g
    · intro h; cases h with
      | cons a g => exact ⟨_,a,_,g,rfl⟩

-- spec: fn.capture.about
def stage := Stage.ofDecision (build d []) (Layout d []) (built d [])

-- spec: fn.capture.about fn.capture.entry
def pipeline (env : CaptureResolution.Environment) :=
  (CaptureResolution.pipeline env).thenDo (stage d)

-- spec: fn.capture.about fn.capture.entry
theorem from_syntax (env : CaptureResolution.Environment) (xs : List CaptureSyntax.Raw)
    (ys : List Field) :
    (pipeline d env).check xs = .ok ys ↔
      ∃ bs, (CaptureResolution.pipeline env).check xs = .ok bs ∧ Layout d [] bs ys := by
  rw [Stage.accepts]
  simp only [Stage.accepts]
  rfl

-- spec: fn.capture.about
def Earlier (bs xs : List Binding) :=
  ∀ pre b rest, xs = pre ++ b :: rest → Covered (bs ++ pre) (d b).term

-- spec: fn.capture.about
theorem prior (bs xs : List Binding) :
    (∃ ys, Layout d bs xs ys) ↔ Earlier d bs xs := by
  induction xs generalizing bs with
  | nil =>
    refine ⟨?_,fun _ => ⟨_,.nil⟩⟩
    intro _ pre b rest e; cases pre <;> cases e
  | cons b xs ih =>
    constructor
    · rintro ⟨ys,h⟩ pre a rest eq
      cases h with
      | cons head tail =>
        cases pre with
        | nil =>
          cases eq; rw [List.append_nil]; exact head.1
        | cons z zs =>
          rw [List.cons_append,List.cons.injEq] at eq
          obtain ⟨rfl,t⟩ := eq
          have ok := (ih _).mp ⟨_,tail⟩ zs a rest t
          rw [List.append_assoc,List.singleton_append] at ok; exact ok
    · intro h
      have a := h [] b xs rfl
      rw [List.append_nil] at a
      have t : Earlier d (bs ++ [b]) xs := by
        intro pre z rest eq
        rw [List.append_assoc,List.singleton_append]
        exact h (b :: pre) z rest (by rw [eq,List.cons_append])
      obtain ⟨ys,g⟩ := (ih _).mpr t
      exact ⟨_,.cons ⟨a,rfl⟩ g⟩

-- spec: fn.capture.about
theorem exactly (xs : List Binding) :
    (∃ ys, (stage d).check xs = .ok ys) ↔
      ∀ pre b rest, xs = pre ++ b :: rest →
        ∀ p ∈ refs (d b).term, ∃ a ∈ pre, Names a p.home := by
  simp only [Stage.accepts]
  change (∃ ys, Layout d [] xs ys) ↔ _
  rw [prior]; simp only [Earlier,Covered,List.nil_append]

variable {d : Schema}

-- spec: fn.capture.about fn.capture.entry
theorem order (h : Layout d bs xs ys) : ys.map Field.binding = xs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,ih]

-- spec: fn.capture.about fn.capture.fact
theorem same_read (h : Layout d bs xs ys) (held : Retains (bs ++ xs) v t) :
    ∀ f ∈ ys, subst t f.inside = read v (d f.binding).term := by
  induction h with
  | nil => intro f m; cases m
  | @cons pre b y xs ys a _ ih =>
    intro f m
    rcases List.mem_cons.mp m with rfl | m
    · exact transport (after := b :: xs) a held
    · apply ih _ f m
      rw [List.append_assoc,List.singleton_append]; exact held

end Reference.Validity.CaptureTypes
