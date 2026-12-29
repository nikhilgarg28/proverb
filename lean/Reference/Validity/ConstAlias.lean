import Reference.Validity.ConstApplication

/-! Transparent aliases substitute their resolved arguments at every use of
a formal. An argument can itself have come from an earlier expansion. The
substitution maps are local to the alias and replacements retain the calling
implementation's identities. -/
namespace Reference.Validity.ConstAlias
open Proverb.GenericHead ConstDispatch ConstPattern ConstApplication

-- spec: gen.impl.const
def append : Slots → Slots → Slots
  | .nil, more => more
  | .node k args rest, more => .node k args (append rest more)
  | .param i rest, more => .param i (append rest more)
  | .logical v rest, more => .logical v (append rest more)
  | .count c rest, more => .count c (append rest more)

-- spec: gen.impl.const
theorem appended (a b : Slots) :
    ordinary (append a b) = ordinary a ++ ordinary b ∧
    uses (append a b) = uses a ++ uses b := by
  induction a <;> simp_all [append, ordinary, uses, List.append_assoc]

/-- Substitution into a resolved body. Const references never turn a
literal or associated constant into a parameter, even when the value is
known or happens to coincide with that of some parameter. -/
-- spec: gen.impl.const
def expand (types : Nat → Slots) (consts : Nat → Use) : Slots → Slots
  | .nil => .nil
  | .node k args rest => .node k (expand types consts args) (expand types consts rest)
  | .param i rest => append (types i) (expand types consts rest)
  | .logical v rest => .logical v (expand types consts rest)
  | .count (.parameter i) rest => .count (consts i) (expand types consts rest)
  | .count (.other n) rest => .count (.other n) (expand types consts rest)

/-- With one ordinary pattern per type argument, projection commutes
with substitution for every body and arbitrary const arguments. -/
-- spec: gen.impl.const gen.impl.coherence
theorem structure_preserved (types : Nat → Slots) (consts : Nat → Use) (body : Slots)
    (shape : Nat → Pattern) (single : ∀ i, ordinary (types i) = [shape i]) :
    ordinary (expand types consts body) = substituteArgs shape (ordinary body) := by
  induction body with
  | count use rest ih => cases use <;> simp [ordinary, expand, ih]
  | param i rest ih => simp [expand, (appended ..).1, ordinary, single, ih, substituteArgs, substitute]
  | _ => simp_all [ordinary, expand, substituteArgs, substitute]

/-- The occurrence trace of an alias body includes all the consts of
each substituted type, once per occurrence of that type. -/
-- spec: gen.impl.const
inductive Trace (types : Nat → Slots) (consts : Nat → Use) : Slots → List Use → Prop where
  | nil : Trace types consts .nil []
  | param : Trace types consts rest xs →
      Trace types consts (.param i rest) (uses (types i) ++ xs)
  | node : Trace types consts args ys → Trace types consts rest xs →
      Trace types consts (.node k args rest) (ys ++ xs)
  | logical : Trace types consts rest xs → Trace types consts (.logical v rest) xs
  | reference : Trace types consts rest xs →
      Trace types consts (.count (.parameter i) rest) (consts i :: xs)
  | other : Trace types consts rest xs →
      Trace types consts (.count (.other n) rest) (.other n :: xs)

-- spec: gen.impl.const
theorem trace_iff (types : Nat → Slots) (consts : Nat → Use) (body : Slots) (xs : List Use) :
    uses (expand types consts body) = xs ↔ Trace types consts body xs := by
  constructor
  · rintro rfl
    induction body with
    | nil => exact .nil
    | node _ _ _ a b => exact .node a b
    | param _ _ ih =>
      rw [expand, (appended ..).2]
      exact .param ih
    | logical _ _ ih => exact .logical ih
    | count use _ ih =>
      cases use with
      | parameter => exact .reference ih
      | other => exact .other ih
  · intro derivation
    induction derivation <;> simp_all [uses, expand, (appended ..).2]

-- spec: gen.impl.const
theorem admission (f : SFile) (owner : Nat) (types : Nat → Slots) (consts : Nat → Use)
    (body : Slots) (ps : List Pattern) (ids : List Nat) :
    admit f owner (expand types consts body) = .ok (ps, ids) ↔
      ordinary (expand types consts body) = ps ∧
      Trace types consts body (ids.map Use.parameter) ∧ ∀ i ∈ ids, Declares f owner i := by
  simp only [admit_iff, Valid, projection, Admits, ← trace_iff, and_assoc, exists_and_left, exists_eq_left']

-- spec: gen.impl.const
def grid (r c : Use) : Slots := .node "Grid" (.count r (.count c .nil)) .nil

-- spec: gen.impl.const
def square (n : Nat) : Slots :=
  expand (fun _ => .nil) (fun _ => .parameter n) (grid (.parameter 0) (.parameter 0))

/-- Either spelling admits the same pair of references to a single binder.
The same declaration cannot admit a fixed literal under a transparent name. -/
-- spec: gen.impl.const
theorem spellings (f : SFile) (owner n literal : Nat) (decl : Declares f owner n) :
    square n = grid (.parameter n) (.parameter n) ∧
    admit f owner (square n) = .ok ([.node "Grid" []], [n,n]) ∧
    admit f owner (expand (fun _ => .nil) (fun _ => .parameter n)
      (grid (.other literal) (.other literal))) = .error () := by
  simp [square, grid, expand, admit, ordinary, uses, check, references, owns, decl, Except.map]

/-- In either spelling the registry keeps both dimensions. A literal
at either gate is fatal even if the other gate has no const slots. -/
-- spec: gen.impl.const
theorem both (f : SFile) (owner n site : Nat) (decl : Declares f owner n) :
    let aliasHead := Slots.node "Square" (.count (.parameter n) .nil) .nil
    let direct := grid (.parameter n) (.parameter n)
    let erased := Slots.node "Ignore" (.count (.other site) .nil) .nil
    prepare ⟨f, owner, aliasHead, square n⟩ = .ok ([.node "Grid" []], [n,n]) ∧
    prepare ⟨f, owner, direct, direct⟩ = .ok ([.node "Grid" []], [n,n]) ∧
    prepare ⟨f, owner, erased, .node "Unit" .nil .nil⟩ = .error () ∧
    prepare ⟨f, owner, .node "Fixed" .nil .nil, grid (.other site) (.other site)⟩ = .error () := by
  simp [prepare, square, grid, expand, admit, ordinary, uses, check, references, owns, decl, Except.map]

/-- A repeated parameter cannot separate two implementations, even before
the registry has seen any calls. -/
-- spec: gen.impl.const gen.impl.coherence
theorem conflict (n r c : Nat) :
    overlap (ordinary (square n)) (ordinary (grid (.parameter r) (.parameter c))) = true := by
  apply (HeadUnification.overlap_iff ..).mpr
  exact ⟨fun _ => .node "" [], fun _ => .node "" [], rfl⟩

/-- Both dimensions originate in the same ground query. The chosen
implementation is identical at every pair. Applying it checks equality. -/
-- spec: gen.impl.const
theorem mark (n r c : Nat) :
    let rows := candidates id [square n] (grid (.other r) (.other c))
    let args : Slots → Values (fun _ => Nat) [n,n] := fun _ => .cons r (.cons c .nil)
    rows = [square n] ∧ applyRow args rows =
      if r = c then .ok (square n) else .error .disagreement := by
  have hit : overlap (ordinary (square n)) (ordinary (grid (.other r) (.other c))) = true :=
    conflict n r c
  simp only [candidates, List.filter_cons, id_eq, hit, ↓reduceIte, List.filter_nil, applyRow, twice, and_self]

end Reference.Validity.ConstAlias
