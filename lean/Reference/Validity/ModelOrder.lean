import Reference.Validity.EqualityCall

/-! Total order up to model equivalence. RFC 0179 keeps the
proof by cases on the trait. Separate its other laws so we can state
precisely what this additional member supplies. -/
namespace Reference.Validity.ModelOrder
open Reference.Validity.Equivalence Structural Equality

variable {M R S : Type} {rel le : M → M → Prop}

-- spec: gen.std.logical
structure Base (rel le : M → M → Prop) : Prop extends EquivLaws rel where
  reflexive : ∀ a, le a a
  transitive : ∀ a b c, le a b → le b c → le a c
  total : ∀ a b, le a b ∨ le b a
  tie : ∀ a b, le a b ∧ le b a ↔ rel a b

-- spec: gen.std.logical
def Cases (le : M → M → Prop) : Prop := ∀ a b, le a b ∨ ¬ le a b

-- spec: gen.std.logical
structure Total (rel le : M → M → Prop) : Prop extends Base rel le where
  le_decidable : Cases le

-- spec: gen.std gen.std.logical
def Describes (le : M → M → Prop) (a b : M) : Ordering → Prop
  | .lt => le a b ∧ ¬ le b a
  | .eq => le a b ∧ le b a
  | .gt => le b a ∧ ¬ le a b

-- spec: gen.std.logical
theorem unique {a b : M} {x y : Ordering}
    (h : Describes le a b x) (k : Describes le a b y) : x = y := by
  cases x <;> cases y <;> simp [Describes] at * <;> grind

-- spec: gen.std.logical
theorem directions (law : Base rel le) :
    Cases le ↔ ∀ a b, ∃ d, Describes le a b d := by
  constructor
  · intro dec a b
    cases dec a b with
    | inl ab =>
      cases dec b a with
      | inl ba => exact ⟨.eq,ab,ba⟩
      | inr ba => exact ⟨.lt,ab,ba⟩
    | inr ab => exact ⟨.gt,(law.total a b).resolve_left ab,ab⟩
  · intro all a b
    obtain ⟨d,h⟩ := all a b
    cases d with
    | lt | eq => exact .inl h.1
    | gt => exact .inr h.2

-- spec: gen.std.logical gen.std
theorem equal (law : Total rel le) {a b : M} {d : Ordering} (h : Describes le a b d) :
    d = .eq ↔ rel a b := by
  rw [← law.tie]
  cases d with
  | lt => exact ⟨fun e => (nomatch e),fun k => False.elim (h.2 k.2)⟩
  | eq => exact ⟨fun _ => h,fun _ => rfl⟩
  | gt => exact ⟨fun e => (nomatch e),fun k => False.elim (h.2 k.1)⟩

-- spec: gen.std.logical
theorem respects (law : Total rel le) {a b x y : M} (ax : rel a x) (by' : rel b y) :
    le a b ↔ le x y := by
  obtain ⟨forward,back⟩ := (law.tie a x).mpr ax
  obtain ⟨right,left⟩ := (law.tie b y).mpr by'
  exact ⟨fun h => law.transitive _ _ _ back (law.transitive _ _ _ h right),
    fun h => law.transitive _ _ _ forward (law.transitive _ _ _ h left)⟩

variable (v : View R S M) (order : M → M → Prop) (cmp : R → R → Ordering)

-- spec: gen.std gen.std.logical
structure Ordered : Prop where
  parent : Needs v .eq
  model : Total v.rel order
  agrees : ∀ a b, Describes order (v.model (v.snap a)) (v.model (v.snap b)) (cmp a b)

-- spec: gen.std gen.std.logical
theorem comparison (h : Ordered v order cmp) (a b : R) :
    (cmp a b = .eq ↔ v.eq a b = true) ∧
    (cmp a b ≠ .gt ↔ order (v.model (v.snap a)) (v.model (v.snap b))) := by
  have good := h.agrees a b
  refine ⟨(equal h.model good).trans (h.parent.contract a b).symm,?_⟩
  cases e : cmp a b <;> rw [e] at good
  · exact ⟨fun _ => good.1,fun _ h => nomatch h⟩
  · exact ⟨fun _ => good.1,fun _ h => nomatch h⟩
  · exact ⟨fun ne => False.elim (ne rfl),fun lt => False.elim (good.2 lt)⟩

-- spec: gen.std
theorem determined (h : Ordered v order cmp) (other : R → R → Ordering)
    (k : Ordered v order other) : cmp = other :=
  funext fun a => funext fun b => unique (h.agrees a b) (k.agrees a b)

end Reference.Validity.ModelOrder
