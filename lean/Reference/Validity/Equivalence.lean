import Init

/-! Declarative semantics for RFC 0084. A relation is an arbitrary Lean
predicate on a logical carrier. A member body contributes a proof of its
signature in the surrounding context. No type checker or proof search
algorithm is imported. -/
namespace Reference.Validity.Equivalence

-- spec: gen.std.logical.laws
structure PartialLaws {α : Type u} (r : α → α → Prop) : Prop where
  symm : ∀ a b, r a b → r b a
  trans : ∀ a b c, r a b → r b c → r a c

-- spec: gen.std.logical.refl
structure EquivLaws {α : Type u} (r : α → α → Prop) : Prop extends PartialLaws r where
  refl : ∀ a, r a a

-- spec: gen.std.exact-equiv
structure ExactLaws {α : Type u} (r : α → α → Prop) : Prop extends EquivLaws r where
  exact : ∀ a b, r a b → a = b

/-- Source and standard-library bodies obey the same judgment. A present
but ill-typed body has a different verdict from an omitted member. -/
-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
inductive Body (claim : Prop) where
  | missing
  | invalid
  | proved (term : claim)

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
inductive Supplies {claim : Prop} : Body claim → Prop where
  | proved (term : claim) : Supplies (.proved term)

/-- The implementation writes its relation explicitly. Different syntax
with the same denotation is interchangeable at this judgment. -/
-- spec: gen.std.logical.laws
inductive PartialDecl (α : Type u) where
  | missingRelation
  | members (r : α → α → Prop) (symm : Body (∀ a b, r a b → r b a))
      (trans : Body (∀ a b c, r a b → r b c → r a c))

-- spec: gen.std.logical.laws
inductive PartialDecl.Admits : PartialDecl α → (α → α → Prop) → Prop where
  | checked (s : ∀ a b, r a b → r b a) (t : ∀ a b c, r a b → r b c → r a c) :
      Admits (.members r (.proved s) (.proved t)) r

-- spec: gen.std.logical.laws
theorem partial_admission (d : PartialDecl α) (r : α → α → Prop) :
    d.Admits r ↔ ∃ s t, d = .members r (.proved s) (.proved t) := by
  constructor
  · intro h; cases h; exact ⟨_, _, rfl⟩
  · rintro ⟨s, t, rfl⟩; exact .checked s t

-- spec: gen.std.logical.laws
theorem partial_laws (d : PartialDecl α) (h : d.Admits r) : PartialLaws r := by
  obtain ⟨s, t, _⟩ := (partial_admission d r).mp h
  exact ⟨s,t⟩

-- spec: gen.std.logical.laws
theorem partial_iff (r : α → α → Prop) : (∃ d, PartialDecl.Admits d r) ↔ PartialLaws r :=
  ⟨fun ⟨d,h⟩ => partial_laws d h, fun h => ⟨_, .checked h.symm h.trans⟩⟩

/-- The supertrait supplies symmetry and transitivity. The only new
member required by Equiv is the submitted reflexivity proof. -/
-- spec: gen.std.logical.refl
def AdmitsEquiv (r : α → α → Prop) (parent : Prop) (body : Body (∀ a, r a a)) : Prop :=
  parent ∧ Supplies body

-- spec: gen.std.logical.refl
theorem equiv_admission {r : α → α → Prop} (d : PartialDecl α) (body : Body (∀ a, r a a)) :
    AdmitsEquiv r (d.Admits r) body ↔ d.Admits r ∧ ∃ h, body = .proved h := by
  constructor
  · rintro ⟨parent, member⟩; cases member; exact ⟨parent, _, rfl⟩
  · rintro ⟨parent, h, rfl⟩; exact ⟨parent, .proved h⟩

-- spec: gen.std.logical.laws gen.std.logical.refl
theorem equiv_laws {r : α → α → Prop} (d : PartialDecl α) {body : Body (∀ a, r a a)}
    (h : AdmitsEquiv r (d.Admits r) body) : EquivLaws r := by
  obtain ⟨parent, proof, _⟩ := (equiv_admission d body).mp h
  exact ⟨partial_laws d parent, proof⟩

/-- The checked method of std::logical::ExactEquiv (logic.exact_equiv). -/
-- spec: gen.std.exact-equiv
def AdmitsExact (r : α → α → Prop) (parent : Prop) (body : Body (∀ a b, r a b → a = b)) : Prop :=
  parent ∧ Supplies body

-- spec: gen.std.exact-equiv
theorem exact_admission {r : α → α → Prop} (parent : Prop) (body : Body (∀ a b, r a b → a = b)) :
    AdmitsExact r parent body ↔ parent ∧ ∃ h, body = .proved h := by
  constructor
  · rintro ⟨p, member⟩; cases member; exact ⟨p, _, rfl⟩
  · rintro ⟨p, h, rfl⟩; exact ⟨p, .proved h⟩

-- spec: gen.std.logical.refl gen.std.exact-equiv
theorem exact_laws {r : α → α → Prop} (d : PartialDecl α) {reflBody : Body (∀ a, r a a)}
    {body : Body (∀ a b, r a b → a = b)}
    (h : AdmitsExact r (AdmitsEquiv r (d.Admits r) reflBody) body) : ExactLaws r := by
  obtain ⟨parent, proof, _⟩ := (exact_admission _ body).mp h
  exact ⟨equiv_laws d parent, proof⟩

-- spec: gen.std.logical.refl gen.std.exact-equiv
theorem coincides {r : α → α → Prop} (laws : ExactLaws r) (a b : α) : r a b ↔ a = b :=
  ⟨laws.exact a b, fun eq => eq ▸ laws.refl a⟩

/-- The public helper takes exact evidence, even if the caller only needs
the equality to pass it as another argument. -/
-- spec: gen.std.exact-equiv.helper gen.std.exact-equiv
theorem helper_equality {r : α → α → Prop} (laws : ExactLaws r) {a b : α} (h : r a b) : a = b :=
  laws.exact a b h

-- spec: gen.std.exact-equiv.helper
theorem replace_in_fact {r : α → α → Prop} (laws : ExactLaws r) (p : α → Prop) {a b : α}
    (h : r a b) (ha : p a) : p b := helper_equality laws h ▸ ha

-- spec: gen.std.exact-equiv
theorem equality_laws (α : Type u) : ExactLaws (α := α) Eq :=
  ⟨⟨⟨fun _ _ h => h.symm, fun _ _ _ ab bc => ab.trans bc⟩, Eq.refl⟩, fun _ _ h => h⟩

-- spec: gen.derive.exact-equiv gen.std.exact-equiv
inductive Level where
  | partialEquiv | equiv | exactEquiv
  deriving DecidableEq

-- spec: gen.derive.exact-equiv gen.std.exact-equiv
def Level.Laws (r : α → α → Prop) : Level → Prop
  | .partialEquiv => PartialLaws r
  | .equiv => EquivLaws r
  | .exactEquiv => ExactLaws r

/-- Each implementation (source, builtin or generated) supplies bodies
for its level and evidence of its supertrait. -/
-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv gen.derive.exact-equiv
def Declared (r : α → α → Prop) : Level → Prop
  | .partialEquiv => ∃ d, PartialDecl.Admits d r
  | .equiv => ∃ d b, AdmitsEquiv r (PartialDecl.Admits d r) b
  | .exactEquiv => ∃ d b e, AdmitsExact r (AdmitsEquiv r (PartialDecl.Admits d r) b) e

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv gen.derive.exact-equiv
theorem declarations (r : α → α → Prop) (level : Level) : Declared r level ↔ level.Laws r := by
  cases level with
  | partialEquiv => exact partial_iff r
  | equiv =>
    constructor
    · rintro ⟨d,b,h⟩; exact equiv_laws d h
    · intro h; exact ⟨_, .proved h.refl, .checked h.symm h.trans, .proved _⟩
  | exactEquiv =>
    constructor
    · rintro ⟨d,b,e,h⟩; exact exact_laws d h
    · intro h; exact ⟨_, .proved h.refl, .proved h.exact,
        ⟨.checked h.symm h.trans, .proved _⟩, .proved _⟩

/-- The public trait path, compiler lang item and own members. Inherited
members are supplied by the parent declaration. -/
-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
def Level.signature : Level → String × String × List String
  | .partialEquiv => ("std::logical::PartialEquiv", "logic.partial_equiv", ["equiv", "symm", "trans"])
  | .equiv => ("std::logical::Equiv", "logic.equiv", ["refl"])
  | .exactEquiv => ("std::logical::ExactEquiv", "logic.exact_equiv", ["exact"])

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
theorem named_laws (r : α → α → Prop) (name : String × String × List String) :
    (∃ l : Level, l.signature = name ∧ Declared r l) ↔ ∃ l : Level, l.signature = name ∧ l.Laws r := by
  constructor
  · rintro ⟨l, eq, d⟩; exact ⟨l, eq, (declarations ..).mp d⟩
  · rintro ⟨l, eq, h⟩; exact ⟨l, eq, (declarations ..).mpr h⟩

/-- A resolved implementation or generic bound supplies the callable law. -/
-- spec: gen.std.exact-equiv.helper
structure Context {α : Type u} (r : α → α → Prop) where
  visible : Level → Prop
  evidence : ∀ l, visible l → l.Laws r

-- spec: gen.std.exact-equiv.helper
inductive Helper {r : α → α → Prop} (ctx : Context r) {a b : α} (h : r a b) : (a = b) → Prop where
  | apply (found : ctx.visible .exactEquiv) : Helper ctx h (helper_equality (ctx.evidence _ found) h)

-- spec: gen.std.exact-equiv.helper
theorem helper_available {r : α → α → Prop} (ctx : Context r) {a b : α} (h : r a b) :
    (∃ proof, Helper ctx h proof) ↔ ctx.visible .exactEquiv := by
  constructor
  · rintro ⟨_, derivation⟩; cases derivation; assumption
  · intro found; exact ⟨_, .apply found⟩

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
inductive Diagnostic where
  | missingMember   -- P0225
  | invalidProof    -- P0312

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
def Body.diagnostic {p : Prop} : Body p → Option Diagnostic
  | .missing => some .missingMember
  | .invalid => some .invalidProof
  | .proved _ => none

-- spec: gen.std.logical.laws gen.std.logical.refl gen.std.exact-equiv
theorem body_verdict {p : Prop} (b : Body p) : Supplies b ↔ b.diagnostic = none := by
  cases b with
  | missing | invalid => constructor <;> intro h <;> cases h
  | proved h => exact ⟨fun _ => rfl, fun _ => .proved h⟩

end Reference.Validity.Equivalence
