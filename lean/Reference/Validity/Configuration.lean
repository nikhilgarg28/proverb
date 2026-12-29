import Reference.Validity.Traversal
import Reference.Organization.Source

/-! Configuration over parsed, loaded forms. The target and package have
already supplied the declared and enabled atoms. Input predicates have the
specified arity. No assumption that a declaration is active is needed. -/
namespace Reference.Validity.Configuration
open Reference.Organization

deriving instance ReflBEq, LawfulBEq for Atom

variable (c : Organization.Configuration)

/-- All children must have a meaning, even when a single child already
determines the enclosing truth value. Membership is set membership. -/
-- spec: cfg.predicate
inductive Eval : Predicate → Bool → Prop where
  | lit : Eval (.literal b) b
  | atom : a ∈ c.declared → (b = true ↔ a ∈ c.enabled) → Eval (.atom a) b
  | neg : Eval p v → Eval (.not p) (!v)
  | all : Each Eval ps values → (b = true ↔ ∀ x ∈ values, x = true) → Eval (.all ps) b
  | any : Each Eval ps values → (b = true ↔ true ∈ values) → Eval (.any ps) b

-- spec: cfg.predicate
theorem evaluate_iff (p : Predicate) (b : Bool) : evaluate c p = .ok b ↔ Eval c p b := by
  induction p using evaluate.induct c generalizing b with
  | case1 v =>
    rw [evaluate, Except.ok.injEq]
    exact ⟨fun h => h ▸ Eval.lit, fun h => by cases h; rfl⟩
  | case2 a h =>
    rw [evaluate, ite_eq_left h, Except.ok.injEq]
    rw [List.contains_iff_mem] at h
    constructor
    · rintro rfl; exact .atom h List.contains_iff_mem
    · intro r; cases r with
      | atom _ hb => exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans hb.symm)
  | case3 a h =>
    rw [evaluate, ite_eq_right h]
    rw [List.contains_iff_mem] at h
    constructor
    · intro r; cases r
    · intro r; cases r with
      | atom ha _ => contradiction
  | case4 p ih =>
    rw [evaluate, map_ok]
    simp only [ih]
    constructor
    · rintro ⟨_, hv, rfl⟩; exact .neg hv
    · intro r; cases r with
      | neg h => exact ⟨_, h, rfl⟩
  | case5 ps ih =>
    rw [evaluate, map_ok]
    simp only [traverse _ _ _ ih]
    constructor
    · rintro ⟨_, h, rfl⟩; exact .all h (by simp)
    · intro r; cases r with
      | all h b => exact ⟨_, h, Bool.eq_iff_iff.mpr (by simpa using b.symm)⟩
  | case6 ps ih =>
    rw [evaluate, map_ok]
    simp only [traverse _ _ _ ih]
    constructor
    · rintro ⟨_, h, rfl⟩; exact .any h (by simp)
    · intro r; cases r with
      | any h b => exact ⟨_, h, Bool.eq_iff_iff.mpr (by simpa using b.symm)⟩

-- spec: cfg.predicate
def predicate : Stage Predicate Bool Unit :=
  Stage.ofDecision (evaluate c) (Eval c) (evaluate_iff c)

/-- The premises for nested attributes hold even when their parent
supplies nothing. The ordered lists preserve source order. -/
-- spec: cfg.predicate cfg.helpers
inductive Expansion : Attribute → List Attribute → Prop where
  | keep : Eval c p b → Expansion (.cfg p) [.cfg p]
  | nested : Eval c p b → Each Expansion attrs pieces →
      Expansion (.cfgAttr p attrs) (if b then pieces.flatten else [])
  | path : Expansion (.path path) [.path path]
  | test : Expansion (.test i) [.test i]

-- spec: cfg.predicate cfg.helpers
theorem expand_iff (a : Attribute) (out : List Attribute) :
    expand c a = .ok out ↔ Expansion c a out := by
  induction a using expand.induct generalizing out with
  | case1 p =>
    rw [expand, bind_ok]
    simp only [evaluate_iff, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨_, h, rfl⟩; exact .keep h
    · intro r; cases r with
      | keep h => exact ⟨_, h, rfl⟩
  | case2 p attrs ih =>
    rw [expand, bind_ok]
    simp only [evaluate_iff, bind_ok, traverse _ _ _ ih, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨_, h, _, l, rfl⟩; exact .nested h l
    · intro r; cases r with
      | nested h l => exact ⟨_, h, _, l, rfl⟩
  | case3 a h k =>
    cases a with
    | cfg => exact False.elim (h _ rfl)
    | cfgAttr => exact False.elim (k _ _ rfl)
    | path =>
      rw [expand, Except.ok.injEq] <;> try assumption
      exact ⟨fun e => e ▸ Expansion.path, fun r => by cases r; rfl⟩
    | test =>
      rw [expand, Except.ok.injEq] <;> try assumption
      exact ⟨fun e => e ▸ Expansion.test, fun r => by cases r; rfl⟩

-- spec: cfg.placement cfg.helpers
inductive Gated : Attribute → Prop where
  | direct : Gated (.cfg p)
  | nested : a ∈ attrs → Gated a → Gated (.cfgAttr p attrs)

-- spec: cfg.placement cfg.helpers
theorem gates_iff (a : Attribute) : a.gates = true ↔ Gated a := by
  induction a using Attribute.gates.induct with
  | case1 => exact ⟨fun _ => .direct, fun _ => by rw [Attribute.gates]⟩
  | case2 p xs ih =>
    rw [Attribute.gates, List.any_eq_true]
    constructor
    · rintro ⟨⟨a, h⟩, _, g⟩; exact .nested h ((ih a h).mp g)
    · intro r; cases r with
      | nested h g => exact ⟨⟨_, h⟩, List.mem_attach _ _, (ih _ h).mpr g⟩
  | case3 a h k =>
    cases a <;> first | exact False.elim (h _ rfl) | exact False.elim (k _ _ rfl)
                      | constructor <;> intro r <;> first | cases r | simp [Attribute.gates] at r

-- spec: cfg.placement
def Signature (p : Position) : Prop :=
  p = .field ∨ p = .variant ∨ p = .parameter ∨ p = .genericParameter ∨
  p = .traitMember ∨ p = .typeElement

-- spec: cfg.placement
theorem signature_iff (p : Position) : p.inSignature = true ↔ Signature p := by
  cases p <;> simp [Position.inSignature, Signature]

-- spec: cfg.placement
theorem written_iff (p : Position) (xs : List Attribute) :
    (p.inSignature && xs.any (·.gates)) = true ↔ Signature p ∧ ∃ a ∈ xs, Gated a := by
  simp only [Bool.and_eq_true, signature_iff, List.any_eq_true, gates_iff]

-- spec: cfg.placement
theorem contract_iff (p : Position) (xs : List Attribute) :
    (p == .contract && xs.any (fun a => match a with | .cfg _ => true | _ => false)) = true ↔
    p = .contract ∧ ∃ q, Attribute.cfg q ∈ xs := by
  have pos : (p == .contract) = true ↔ p = .contract := by cases p <;> simp <;> decide
  simp only [Bool.and_eq_true, pos, List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a, h, r⟩
    cases a <;> first | exact ⟨_, h⟩ | contradiction
  · rintro ⟨q, h⟩; exact ⟨_, h, rfl⟩

/-- A test implicitly demands cfg(test). Non-gating attributes contribute
the identity for conjunction. -/
-- spec: cfg.predicate test.inclusion
def Flag : Attribute → Bool → Prop
  | .cfg p, b => Eval c p b
  | .test _, b => Eval c (.atom (.flag "test")) b
  | _, b => b = true

-- spec: cfg.predicate test.inclusion
theorem flag_iff (a : Attribute) (b : Bool) :
    (match a with
      | .cfg p => evaluate c p
      | .test _ => evaluate c (.atom (.flag "test"))
      | _ => pure true) = .ok b ↔ Flag c a b := by
  cases a <;> simp [Flag, evaluate_iff, pure, Except.pure]

-- spec: cfg.helpers cfg.placement cfg.predicate test.inclusion
def Chosen (pos : Position) (attrs : List Attribute) (out : Selection) : Prop :=
  ∃ pieces, Each (Expansion c) attrs pieces ∧
    ¬ (Signature pos ∧ ∃ a ∈ attrs, Gated a) ∧
    ¬ (pos = .contract ∧ ∃ q, Attribute.cfg q ∈ pieces.flatten) ∧
    ∃ flags, Each (Flag c) pieces.flatten flags ∧
      out.attrs = pieces.flatten ∧ (out.included = true ↔ ∀ b ∈ flags, b = true)

-- spec: cfg.helpers cfg.placement cfg.predicate test.inclusion
theorem select_iff (pos : Position) (attrs : List Attribute) (out : Selection) :
    selectAttributes c pos attrs = .ok out ↔ Chosen c pos attrs out := by
  rw [selectAttributes, bind_ok]
  unfold Chosen
  simp only [traverse _ _ _ (fun a _ => expand_iff c a)]
  apply exists_congr
  intro pieces
  apply and_congr_right
  intro _
  split
  · rename_i h
    rw [← written_iff, h]
    exact iff_of_false (by intro h; contradiction) (fun r => r.1 rfl)
  · rename_i h
    rw [and_iff_right (mt (written_iff ..).mpr h)]
    split
    · rename_i h
      exact iff_of_false (by intro eq; contradiction) (fun r => r.1 ((contract_iff ..).mp h))
    · rename_i h
      rw [and_iff_right (mt (contract_iff ..).mpr h), bind_ok]
      apply exists_congr
      intro flags
      apply and_congr
      · exact traverse _ (Flag c) _ (fun a _ => flag_iff c a) _
      · cases out
        simp only [pure, Except.pure, Except.ok.injEq, Selection.mk.injEq]
        apply and_congr eq_comm
        rw [eq_comm, Bool.eq_iff_iff]
        simp

/-- Result implementation and harness input are facts supplied by typing. -/
-- spec: test.declaration test.permissions
def Eligible (pos : Position) (f : FunctionShape) : Prop :=
  pos = .function ∧ f.genericParameters = 0 ∧ f.ordinaryParameters = 0 ∧
    f.needsHarnessInput = false ∧ f.terminates = true

-- spec: test.inclusion
def ActiveTest (x : Selection) : Prop :=
  x.included = true ∧ ∃ i, Attribute.test i ∈ x.attrs

-- spec: test.inclusion test.declaration test.permissions
def Discovered (pos : Position) (f : FunctionShape) (x : Selection) (b : Bool) : Prop :=
  (b = true ↔ ActiveTest x) ∧ (ActiveTest x → Eligible pos f)

-- spec: test.inclusion test.declaration test.permissions
theorem discover_iff (pos : Position) (f : FunctionShape) (x : Selection) (b : Bool) :
    discoverTest pos f x = .ok b ↔ Discovered pos f x b := by
  have marker : x.attrs.any (· matches .test _) = true ↔ ∃ i, Attribute.test i ∈ x.attrs := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨a, h, r⟩; cases a <;> first | exact ⟨_, h⟩ | contradiction
    · rintro ⟨i, h⟩; exact ⟨_, h, rfl⟩
  have place : (pos == .function) = true ↔ pos = .function := by cases pos <;> simp <;> decide
  have inactive : (!x.included || !x.attrs.any (· matches .test _)) = true ↔ ¬ActiveTest x := by
    rw [ActiveTest, ← marker]
    cases x.included <;> cases x.attrs.any (· matches .test _) <;> decide
  rw [discoverTest, Discovered]
  split
  · rename_i h; cases b <;> simp [inactive.mp h]
  · rename_i h
    have active := Classical.byContradiction (mt inactive.mpr h)
    have eligible : (pos == .function && f.genericParameters == 0 && f.ordinaryParameters == 0 &&
        !f.needsHarnessInput && f.terminates) = true ↔ Eligible pos f := by
      simp [Eligible, place, and_assoc]
    rw [← eligible]
    split <;> rename_i ok <;> cases b <;> simp [active, ok]

mutual
/-- Each child receives the inherited gate. Excluded children still require
a derivation. Flattening their optional outputs is the only deletion step. -/
-- spec: cfg.selection cfg.helpers cfg.placement test.inclusion test.declaration
inductive Selected : Bool → SourceForm → Option SelectedForm → Prop where
  | value : Eval c p b →
      Selected parent (.cfgValue p) (if parent then some (.boolValue b) else none)
  | form {parent : Bool} {pos : Position} {name : String} {attrs : List Attribute}
      {shape : FunctionShape} {children : List SourceForm} {s : Selection}
      {outputs : List (Option SelectedForm)} {test : Bool} :
      Chosen c pos attrs s →
      Children (parent && s.included) children outputs →
      Discovered pos shape ⟨s.attrs, parent && s.included⟩ test →
      Selected parent (.form pos name attrs shape children)
        (if parent && s.included then some (.form pos name s.attrs test (outputs.filterMap id))
         else none)

-- spec: cfg.selection
inductive Children : Bool → List SourceForm → List (Option SelectedForm) → Prop where
  | nil : Children parent [] []
  | cons : Selected parent x y → Children parent xs ys → Children parent (x :: xs) (y :: ys)
end

-- spec: cfg.selection
theorem children (parent : Bool) (xs : List SourceForm) (ys : List (Option SelectedForm)) :
    Each (Selected c parent) xs ys ↔ Children c parent xs ys := by
  induction xs generalizing ys with
  | nil => exact ⟨fun h => by cases h; exact .nil, fun h => by cases h; exact .nil⟩
  | cons x xs ih =>
    constructor
    · intro h; cases h with
      | cons a b => exact .cons a ((ih _).mp b)
    · intro h; cases h with
      | cons a b => exact .cons a ((ih _).mpr b)

-- spec: cfg.selection cfg.helpers cfg.placement test.inclusion test.declaration
theorem selected_iff (parent : Bool) (form : SourceForm) (result : Option SelectedForm) :
    selectForm c parent form = .ok result ↔ Selected c parent form result := by
  induction parent, form using selectForm.induct generalizing result with
  | case1 parent p =>
    rw [selectForm, bind_ok]
    simp only [evaluate_iff, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨_, h, rfl⟩; exact .value h
    · intro r; cases r with
      | value h => exact ⟨_, h, rfl⟩
  | case2 parent pos name attrs shape children ih =>
    rw [selectForm, bind_ok]
    have children_iff (s : Selection) (ys : List (Option SelectedForm)) :=
      (traverse (selectForm c (parent && s.included)) (Selected c (parent && s.included))
        children (ih s) ys).trans (Configuration.children c _ _ _)
    simp only [select_iff, bind_ok, discover_iff, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨s, h, ys, hy, _, ht, rfl⟩
      exact .form h ((children_iff s ys).mp hy) ht
    · intro r; cases r with
      | form choice kids test => exact ⟨_, choice, _, (children_iff _ _).mpr kids, _, test, rfl⟩

-- spec: cfg.selection cfg.helpers cfg.placement test.inclusion test.declaration
def stage : Stage SourceForm (Option SelectedForm) Unit :=
  Stage.ofDecision (selectForm c true) (Selected c true) (selected_iff c true)

-- A disabled parent still validates every nested predicate.
#guard ((stage ⟨[], []⟩).check
    (.form .module "m" [.cfg (.literal false)] {}
      [.cfgValue (.any [.literal true, .atom (.flag "missing")])])).toOption.isNone

end Reference.Validity.Configuration
