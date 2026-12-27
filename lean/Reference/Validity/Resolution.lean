import Reference.Organization.Modules

namespace Reference.Validity.Resolution
open Reference.Organization

/-- Buckets ordered by lexical distance, ending with module, primitive and prelude.
A nonempty bucket shadows the rest even when its contents are ambiguous. -/
-- spec: mod.names.lookup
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

-- spec: mod.vis.default mod.vis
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

-- spec: mod.use.glob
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

-- In a qualified call an omitted receiver marker always means by value.
-- spec: values.modes.call-site
theorem receiver (expected : Proverb.Mode) (marker : Option Proverb.Mode) :
    qualifiedReceiverMatches expected marker = true ↔
    marker = some expected ∨ (marker = none ∧ expected = .val) := by
  cases marker with
  | none => cases expected <;> decide
  | some m => cases m <;> cases expected <;> decide

/-- An import request has a path through the brace tree. A self leaf only
introduces a type binding. Glob errors are caught by the separate glob test. -/
-- spec: mod.use.forms mod.use.glob
inductive Requested : List String → ImportTree → ImportRequest → Prop where
  | name : Requested base (.leaf (.name path) a) ⟨base ++ path, a, false⟩
  | selfName : Requested base (.leaf .selfName a) ⟨base, a, true⟩
  | nested : child ∈ children → Requested (base ++ path) child r →
      Requested base (.group path children) r

-- spec: mod.use.forms mod.use.glob
theorem requests (base : List String) (tree : ImportTree) (r : ImportRequest) :
    r ∈ flattenImports base tree ↔ Requested base tree r := by
  induction base, tree using flattenImports.induct with
  | case1 parent path xs ih =>
    rw [flattenImports, List.mem_flatten]
    constructor
    · rintro ⟨rs, h, mem⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact .nested hx ((ih _ hx).mp mem)
    · intro h; cases h with
      | nested hx inside => exact ⟨_, List.mem_map.mpr ⟨_, hx, rfl⟩, (ih _ hx).mpr inside⟩
  | case2 =>
    rw [flattenImports, List.mem_singleton]
    exact ⟨fun h => h.symm ▸ Requested.name, fun h => by cases h; rfl⟩
  | case3 =>
    rw [flattenImports, List.mem_singleton]
    exact ⟨fun h => h.symm ▸ Requested.selfName, fun h => by cases h; rfl⟩
  | case4 =>
    rw [flattenImports]
    constructor <;> intro h <;> cases h

deriving instance ReflBEq, LawfulBEq for ModuleId
deriving instance ReflBEq, LawfulBEq for Namespace
deriving instance ReflBEq, LawfulBEq for MethodCandidate

-- spec: mod.vis mod.vis.default
def Visible (site : ModuleId) : Visibility → Prop
  | .everywhere => True
  | .within m => Below m site

-- spec: mod.vis mod.vis.default
theorem permits (site : ModuleId) (v : Visibility) :
    v.permits site = true ↔ Visible site v := by
  cases v with
  | everywhere => simp [Visibility.permits, Visible]
  | within => exact privateReach ..

/-- Membership allows ambiguous input, repeated imports and re-exports.
Only identities in the requested namespace at the requested scope qualify. -/
-- spec: mod.names.lookup mod.vis mod.use.namespaces
theorem lookupAt_iff (scope site : ModuleId) (name : String) (space : Namespace)
    (bs : List Binding) (id : String) :
    id ∈ lookupAt scope site name space bs ↔
      ∃ b ∈ bs, b.scope = scope ∧ b.name = name ∧ b.space = space ∧
        Visible site b.visibility ∧ b.identity = id := by
  simp only [lookupAt, List.mem_eraseDups, List.mem_map, List.mem_filter,
    Bool.and_eq_true, beq_iff_eq, permits, and_assoc]

/-- Receiver matching, applicable bounds and access are inputs. -/
-- spec: mod.method.own mod.method.outside
def Available (scope bounds : List String) (m : MethodCandidate) : Prop :=
  m.accessible = true ∧ ∀ t, m.traitId = some t → t ∈ scope ∨ t ∈ bounds

/-- For any number of candidates and any order, an accessible inherent
method suppresses all trait candidates. This is before argument inference. -/
-- spec: mod.method.own mod.method.outside mod.method.clash
theorem methods (scope bounds : List String) (ms : List MethodCandidate) (m : MethodCandidate) :
    m ∈ selectMethods scope bounds ms ↔
      m ∈ ms ∧ Available scope bounds m ∧
      (m.traitId = none ∨ ¬∃ i ∈ ms, i.accessible = true ∧ i.traitId = none) := by
  let visible := ms.filter fun i => i.accessible &&
    i.traitId.all (fun t => scope.contains t || bounds.contains t)
  have mem (i) : i ∈ visible ↔ i ∈ ms ∧ Available scope bounds i := by
    simp [visible, Available, Option.all_eq_true]
  have own : (visible.filter (fun i => i.traitId.isNone)).isEmpty = true ↔
      ¬∃ i ∈ ms, i.accessible = true ∧ i.traitId = none := by
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff, mem, Option.isNone_iff_eq_none, Available]
    grind
  unfold selectMethods
  change m ∈ (if (visible.filter (fun i => i.traitId.isNone)).isEmpty then visible.eraseDups
              else (visible.filter (fun i => i.traitId.isNone)).eraseDups) ↔ _
  rw [← own]
  split <;> rename_i h <;> simp [h, mem, and_assoc]

/-- Compare audiences extensionally over all possible module sites. In
particular, a public re-export must also work in crates outside this build. -/
-- spec: mod.vis.local
theorem covers_iff (a b : Visibility) :
    a.covers b = true ↔ ∀ site, Visible site b → Visible site a := by
  cases a with
  | everywhere => simp [Visibility.covers, Visible]
  | within outer =>
    cases b with
    | everywhere =>
      have foreign : ∃ name : String, outer.crateId ≠ name := by
        by_cases h : outer.crateId = ""
        · exact ⟨"other", by simp [h]⟩
        · exact ⟨"", h⟩
      obtain ⟨name, diff⟩ := foreign
      exact iff_of_false (by simp [Visibility.covers]) (fun all => diff (all ⟨name, []⟩ trivial).1)
    | within inner =>
      change Visibility.permits inner (.within outer) = true ↔
        ∀ site, Below inner site → Below outer site
      rw [privateReach]
      exact ⟨fun h _ k => ⟨h.1.trans k.1, h.2.trans k.2⟩,
        fun all => all inner ⟨rfl, List.prefix_rfl⟩⟩

/-- Two audiences containing the same site are comparable. Distinct branches
of a module tree have disjoint audiences. -/
-- spec: mod.vis.local
private theorem comparable (a b : Visibility) (site : ModuleId)
    (ha : Visible site a) (hb : Visible site b) : a.covers b = true ∨ b.covers a = true := by
  cases a with
  | everywhere => exact .inl rfl
  | within u =>
    cases b with
    | everywhere => exact .inr rfl
    | within v =>
      have h := ha.1.trans hb.1.symm
      rcases List.prefix_or_prefix_of_prefix ha.2 hb.2 with uv | vu
      · exact .inl ((privateReach ..).mpr ⟨h, uv⟩)
      · exact .inr ((privateReach ..).mpr ⟨h.symm, vu⟩)

-- spec: mod.vis.local
theorem intersection (a b : Visibility) (site : ModuleId) :
    (∃ reach, a.intersect b = some reach ∧ Visible site reach) ↔
    Visible site a ∧ Visible site b := by
  unfold Visibility.intersect
  split
  · rename_i h
    simp only [Option.some.injEq, exists_eq_left']
    exact ⟨fun p => ⟨(covers_iff ..).mp h site p, p⟩, And.right⟩
  · rename_i h
    split
    · rename_i k
      simp only [Option.some.injEq, exists_eq_left']
      exact ⟨fun p => ⟨p, (covers_iff ..).mp k site p⟩, And.left⟩
    · rename_i k
      exact iff_of_false (by simp) (fun p => (comparable a b site p.1 p.2).elim h k)

-- spec: mod.vis.local
theorem named_iff (scope : ModuleId) (alias : String) (audience : Visibility)
    (b out : Binding) :
    namedReexport scope alias audience b = some out ↔
      Visible scope b.visibility ∧ (∀ site, Visible site audience → Visible site b.visibility) ∧
      out = { b with scope, name := alias, visibility := audience } := by
  rw [← covers_iff, ← permits]
  unfold namedReexport
  split
  · rename_i h
    obtain ⟨p, q⟩ := Bool.and_eq_true _ _ |>.mp h
    simp [p, q, eq_comm]
  · rename_i h
    rw [Bool.and_eq_true] at h
    exact iff_of_false (by simp) (fun p => h ⟨p.1, p.2.1⟩)

end Reference.Validity.Resolution
