import Reference.Validity.Equality

/-! Nominal selection precedes evaluation. A library entry carries
the component method contracts at the requested level. Absence of an
implementation is distinct from failure of the mathematical law. -/
namespace Reference.Validity.EqualityEntry
open Reference.Validity.Equivalence Structural StructuralLibrary CheckedDerive Equality

variable {R S M X Y Z : Type}
    (v : View R S M) (w : View X Y Z) (l : Grade)

-- spec: gen.std.equality
abbrev Entry := Option (PLift (Needs v l))

-- spec: gen.std.equality
def optionalStage : Stage (Entry v l) (PLift (Needs (optional v) l)) Unit :=
  unaryStage (optional_needs v l)

-- spec: gen.std.equality
theorem optional_iff (entry : Entry v l) :
    (∃ out, (optionalStage v l).check entry = .ok out) ↔ entry ≠ none := by
  simp only [Stage.accepts]
  constructor
  · exact fun ⟨_,h⟩ => h
  · cases entry with
    | none => simp
    | some h => exact fun present => ⟨⟨optional_needs v l h.down⟩,present⟩

-- spec: gen.std.equality
def sequenceStage (bound : Nat → Prop) :
    Stage (Entry v l) (PLift (Needs (sequence v bound) l)) Unit :=
  unaryStage (sequence_needs v l bound)

-- spec: gen.std.equality
theorem sequence_iff (bound : Nat → Prop) (entry : Entry v l) :
    (∃ out, (sequenceStage v l bound).check entry = .ok out) ↔ entry ≠ none := by
  simp only [Stage.accepts]
  constructor
  · exact fun ⟨_,h⟩ => h
  · cases entry with
    | none => simp
    | some h => exact fun present => ⟨⟨sequence_needs v l bound h.down⟩,present⟩

-- spec: gen.std.equality
def outcomeEntry : Entry v l × Entry w l → Except Unit (PLift (Needs (outcome v w) l))
  | (some a,some b) => .ok ⟨outcome_needs v w l a.down b.down⟩
  | _ => .error ()

-- spec: gen.std.equality
theorem outcome_iff (entries : Entry v l × Entry w l) (out : PLift (Needs (outcome v w) l)) :
    outcomeEntry v w l entries = .ok out ↔ entries.1 ≠ none ∧ entries.2 ≠ none := by
  rcases entries with ⟨x,y⟩
  cases x <;> cases y <;> cases out <;> simp [outcomeEntry]

-- spec: gen.std.equality
def outcomeStage : Stage (Entry v l × Entry w l) (PLift (Needs (outcome v w) l)) Unit :=
  Stage.ofDecision (outcomeEntry v w l) (fun e _ => e.1 ≠ none ∧ e.2 ≠ none) (outcome_iff v w l)

-- spec: gen.std.equality
theorem missing (a : Entry v l) (b : Entry w l) :
    outcomeEntry v w l (a,b) = .error () ↔ a = none ∨ b = none := by
  cases a <;> cases b <;> simp [outcomeEntry]

-- spec: gen.std.equality gen.derive.checked
def user : Option (Source × Body (Needs v l)) → Except Unit (PLift (Needs v l))
  | some (_, .proved h) => .ok ⟨h⟩
  | _ => .error ()

-- spec: gen.std.equality gen.derive.checked
theorem user_iff (input : Option (Source × Body (Needs v l))) (out : PLift (Needs v l)) :
    user v l input = .ok out ↔ ∃ src body, input = some (src,body) ∧ Supplies body := by
  cases input with
  | none => simp [user]
  | some pair =>
    rcases pair with ⟨src,b⟩
    cases b <;> cases out <;> simp [user]
    · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩
    · exact ⟨_,_,⟨rfl,rfl⟩,.proved _⟩

-- spec: gen.std.equality gen.derive.checked
theorem ordinary (src : Source) (b : Body (Partial v)) :
    user v .partialEq (some (src,b)) = (checkStage v).check (src,b) := by cases b <;> rfl

-- spec: gen.std.equality
def userStage : Stage (Option (Source × Body (Needs v l))) (PLift (Needs v l)) Unit :=
  Stage.ofDecision (user v l)
    (fun input _ => ∃ src b, input = some (src,b) ∧ Supplies b) (user_iff v l)

variable {n : Nat} {A B C : Fin n → Type} (parts : ∀ i, View (A i) (B i) (C i))

-- spec: gen.std.equality gen.std.tuple-impl
def select (entries : ∀ i, Entry (parts i) l) :
    Except Unit (PLift (Needs (product parts) l)) :=
  if h : n ≤ 12 ∧ ∀ i, (entries i).isSome = true then
    .ok ⟨tuple_needs parts l (fun i => ((entries i).get (h.2 i)).down)⟩
  else .error ()

-- spec: gen.std.equality gen.std.tuple-impl
theorem selected (entries : ∀ i, Entry (parts i) l) (out : PLift (Needs (product parts) l)) :
    select l parts entries = .ok out ↔ n ≤ 12 ∧ ∀ i, entries i ≠ none := by
  simp only [select, Option.isSome_iff_ne_none]
  split
  · rename_i yes; exact iff_of_true (by cases out; rfl) yes
  · rename_i no
    exact iff_of_false (fun h => nomatch h) no

-- spec: gen.std.equality gen.std.tuple-impl
theorem unavailable (entries : ∀ i, Entry (parts i) l) :
    select l parts entries = .error () ↔ 12 < n ∨ ∃ i, entries i = none := by
  simp only [select, Option.isSome_iff_ne_none]
  split
  · simp_all
  · rename_i no
    apply iff_of_true rfl
    by_cases ok : n ≤ 12
    · exact .inr (by simpa [ok] using no)
    · exact .inl (Nat.lt_of_not_le ok)

-- spec: gen.std.equality gen.std.tuple-impl
def tupleStage : Stage ((i : Fin n) → Entry (parts i) l) (PLift (Needs (product parts) l)) Unit :=
  Stage.ofDecision (select l parts) (fun es _ => n ≤ 12 ∧ ∀ i, es i ≠ none) (selected l parts)

end Reference.Validity.EqualityEntry
