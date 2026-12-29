import Reference.Organization.Modules

namespace Ground
open Reference.Organization

/-- Buckets ordered by lexical distance, ending with module, primitive and prelude.
A nonempty bucket shadows the rest even when its contents are ambiguous. -/
inductive Nearest (x : String) : List (List String) → Prop where
  | here : x ∈ xs → Nearest x (xs :: more)
  | skip : Nearest x more → Nearest x ([] :: more)

-- Membership, with no assumption that names or identities are distinct.
-- spec: mod.names.lookup
theorem nearest (x : String) (buckets : List (List String)) :
    x ∈ lookupLexical buckets ↔ Nearest x buckets := by
  induction buckets with
  | nil => simp [lookupLexical]; intro h; cases h
  | cons first rest ih =>
    cases first with
    | nil =>
      simp only [lookupLexical, List.isEmpty_nil, ↓reduceIte, ih]
      exact ⟨.skip, fun h => by cases h with
        | here h => simp at h
        | skip h => exact h⟩
    | cons a more =>
      simp only [lookupLexical, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_eraseDups]
      exact ⟨.here, fun h => by cases h; assumption⟩

def Below (owner site : ModuleId) : Prop :=
  owner.crateId = site.crateId ∧ owner.path <+: site.path

-- Default access is exactly ancestry within one crate.
-- spec: mod.vis.default
theorem privateReach (owner site : ModuleId) :
    Visibility.permits site (.within owner) = true ↔ Below owner site := by
  simp [Visibility.permits, ModuleId.contains, Below, List.prefix_iff_eq_take]

-- A resolved restricted path is legal precisely at a containing module.
-- spec: mod.vis
theorem restricted (owner target : ModuleId) :
    (restrict owner target).isSome = true ↔ Below target owner := by
  simp [restrict, ModuleId.contains, Below, List.prefix_iff_eq_take]

-- Re-export to a restricted audience must not widen the original private binding.
-- spec: mod.vis.local
theorem reexport (scope owner audience : ModuleId) (alias : String) (b : Binding) :
    namedReexport scope alias (.within audience) {b with visibility := .within owner} =
      some {b with scope, name := alias, visibility := .within audience} ↔
    Below owner scope ∧ Below owner audience := by
  simp [namedReexport, Visibility.covers, Visibility.permits, ModuleId.contains, Below,
        List.prefix_iff_eq_take, and_assoc]

-- Absolute dependency roots bypass a shadowing local. Relative roots prefer it.
-- spec: mod.use
theorem root (absolute : Bool) (localName dependency : Option String) (name : String) :
    importRoot absolute localName dependency = some name ↔
      (absolute = false ∧ localName = some name) ∨
      ((absolute = true ∨ localName = none) ∧ dependency = some name) := by
  cases absolute <;> cases localName <;> simp [importRoot]

-- A self leaf selects only the type, while a named sibling selects both namespaces.
-- spec: mod.use.forms
theorem brace (base p q : List String) (a b : Option String) :
    flattenImports base (.group p [.leaf .selfName a, .leaf (.name q) b]) =
      [⟨base ++ p, a, true⟩, ⟨base ++ p ++ q, b, false⟩] := by
  simp [flattenImports]

inductive ContainsGlob : ImportTree → Prop where
  | star : ContainsGlob (.leaf (.glob path) alias)
  | nested : child ∈ children → ContainsGlob child → ContainsGlob (.group parent children)

-- Detection anywhere in an arbitrarily nested import tree.
-- spec: mod.use.glob
theorem glob (tree : ImportTree) : hasGlob tree = true ↔ ContainsGlob tree := by
  induction tree using hasGlob.induct with
  | case1 p children ih =>
    rw [hasGlob, List.any_eq_true]
    constructor
    · rintro ⟨⟨e, he⟩, _, found⟩
      exact .nested he ((ih e he).mp found)
    · intro h
      cases h with
      | nested he found =>
        exact ⟨⟨_, he⟩, List.mem_attach _ _, (ih _ he).mpr found⟩
  | case2 => exact ⟨fun _ => .star, fun _ => by rw [hasGlob]⟩
  | case3 sel a h =>
    cases sel with
    | glob p => exact False.elim (h p rfl)
    | _ => constructor <;> intro bad <;> first | cases bad | simp [hasGlob] at bad

-- Accessibility alone decides a single inherent method after receiver matching.
-- spec: mod.method.own
theorem inherent (scope bounds : List String) (id : String) (visible : Bool) :
    selectMethods scope bounds [⟨id, none, visible⟩] ≠ [] ↔ visible = true := by
  cases visible <;> simp [selectMethods] <;> exact List.cons_ne_nil _ _

-- A visible trait candidate requires its trait in scope or a matching bound.
-- spec: mod.method.outside
theorem imported (scope bounds : List String) (id trait : String) :
    selectMethods scope bounds [⟨id, some trait, true⟩] ≠ [] ↔
    trait ∈ scope ∨ trait ∈ bounds := by
  simp [selectMethods, List.filter_cons]
  split <;> simp_all <;> exact List.cons_ne_nil _ _

-- An inherent candidate wins even when an applicable trait was seen first.
-- spec: mod.method.clash
theorem precedes (scope bounds : List String) (id other trait : String) :
    selectMethods scope bounds [⟨other, some trait, true⟩, ⟨id, none, true⟩] =
      [⟨id, none, true⟩] := by
  simp [selectMethods, List.filter_cons]
  split <;> rfl

-- In a qualified call an omitted receiver marker always means by value.
-- spec: values.modes.call-site
theorem receiver (expected : Proverb.Mode) (marker : Option Proverb.Mode) :
    qualifiedReceiverMatches expected marker = true ↔
    marker = some expected ∨ (marker = none ∧ expected = .val) := by
  cases marker with
  | none => cases expected <;> decide
  | some m => cases m <;> cases expected <;> decide

/-- Stop at the first local nominal head. Crossing a bare parameter is forbidden. -/
inductive Anchored (home : String) : List OrdinaryHead → Prop where
  | localHead : Anchored home (.nominal home :: tail)
  | foreignHead : foreign ≠ home → Anchored home tail → Anchored home (.nominal foreign :: tail)
  | other : Anchored home tail → Anchored home (.other :: tail)

private def beforeLocal (home : String) (hs : List OrdinaryHead) :=
  hs.takeWhile (· != .nominal home)

private def parameter : OrdinaryHead → Option String
  | .parameter name => some name
  | _ => none

private theorem anchor (home : String) (hs : List OrdinaryHead) :
    (beforeLocal home hs).length ≠ hs.length ∧
    (beforeLocal home hs).findSome? parameter = none ↔ Anchored home hs := by
  induction hs with
  | nil => simp [beforeLocal]; intro h; cases h
  | cons a tail ih =>
    cases a with
    | parameter n =>
      have s : (OrdinaryHead.parameter n != .nominal home) = true := rfl
      simp [beforeLocal, s, List.findSome?_cons, parameter]
      intro h; cases h
    | other =>
      have s : (OrdinaryHead.other != .nominal home) = true := rfl
      simp only [beforeLocal, List.takeWhile_cons, s, ↓reduceIte, List.length_cons,
        ne_eq, Nat.add_right_cancel_iff, List.findSome?_cons, parameter] at *
      exact ⟨fun h => .other (ih.mp h), fun h => by cases h; apply ih.mpr; assumption⟩
    | nominal f =>
      have s : (OrdinaryHead.nominal f != .nominal home) = true ↔ f ≠ home := by
        change (f != home) = true ↔ _
        simp
      by_cases e : f = home
      · subst f
        simp [beforeLocal, s]
        exact .localHead
      · rw [show beforeLocal home (.nominal f :: tail) =
              .nominal f :: beforeLocal home tail by simp [beforeLocal, s, e]]
        simp only [List.length_cons, ne_eq, Nat.add_right_cancel_iff, List.findSome?_cons, parameter]
        exact ⟨fun h => .foreignHead e (ih.mp h), fun h => by
          cases h with
          | localHead => contradiction
          | foreignHead _ t => exact ih.mpr t⟩

-- All resolved ordinary heads, in order, including the receiver. No bound on arity.
-- spec: mod.coherence.orphan
theorem orphan (home owner : String) (self : OrdinaryHead) (args : List OrdinaryHead) :
    orphanCheck home owner self args = .ok () ↔
      home = owner ∨ Anchored home (self :: args) := by
  rw [← anchor]
  unfold orphanCheck beforeLocal parameter
  by_cases eq : home = owner
  · simp [eq]
  · simp only [beq_iff_eq, eq, ↓reduceIte, false_or, List.length_cons]
    split
    · simp_all
    · rename_i h
      generalize hx : List.findSome? _ _ = x
      cases x <;> simp [h, -List.findSome?_eq_none_iff]
      · exact hx
      · intro hn; cases hx.symm.trans hn

end Ground
