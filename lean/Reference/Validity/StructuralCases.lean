import Reference.Validity.CheckedDerive
import Reference.Validity.StructuralLibrary

/-! Resolved witnesses for the Structural examples, including a manual
method on a derived model and a faithful manual model. -/
namespace Reference.Validity.StructuralCases
open Reference.Validity.Equivalence EquivalenceLibrary Structural StructuralLibrary
  DerivedRelation StructuralDerive StructuralRequest

-- spec: types.class.structural gen.std.float
theorem signed_zeros (p : Precision) :
    ∃ x y : (ieee p).ty, (ieee p).rel x y ∧ x ≠ y := by
  cases p with
  | binary32 =>
    exact ⟨(⟨0,by decide⟩ : Fin (2^32)),(⟨0x80000000,by decide⟩ : Fin (2^32)),
      ⟨by decide,by decide,.inr ⟨by decide,by decide⟩⟩,by intro h; cases h⟩
  | binary64 =>
    exact ⟨(⟨0,by decide⟩ : Fin (2^64)),(⟨0x8000000000000000,by decide⟩ : Fin (2^64)),
      ⟨by decide,by decide,.inr ⟨by decide,by decide⟩⟩,by intro h; cases h⟩

-- spec: types.class.structural gen.std.float
theorem raw_float {R M : Type} (p : Precision) (v : View R (ieee p).ty M)
    (comparison : ∀ x y, v.rel (v.model x) (v.model y) ↔ (ieee p).rel x y) :
    ¬ Law v := by
  obtain ⟨x,y,eq,ne⟩ := signed_zeros p
  exact fun law => ne (law.identical x y ((comparison x y).mpr eq))

-- spec: types.class.structural gen.std.float types.class.literal
theorem float_bound {R M : Type} (p : Precision) (v : View R (ieee p).ty M)
    (comparison : ∀ x y, v.rel (v.model x) (v.model y) ↔ (ieee p).rel x y)
    (entry : Option (PLift (Law v))) (x y : R) :
    LiteralClass.Has [] (.base .float) ∧ Structural.compare v x y entry = .error () := by
  refine ⟨.base,?_⟩
  cases entry with
  | none => rfl
  | some h => exact (raw_float p v comparison h.down).elim

/-- Represent the f64 comparison on snapshot bits by pulling IEEE
equality back to its two bit-pattern arguments. -/
-- spec: types.class.structural gen.std.float
def binary64 : View (Fin (2^64)) (ieee .binary64).ty (ieee .binary64).ty :=
  ⟨id,id,(ieee .binary64).rel,fun x y => decide
    (x.val % (2^63) ≤ 2^63 - 2^52 ∧ y.val % (2^63) ≤ 2^63 - 2^52 ∧
      (x = y ∨ (x.val % (2^63) = 0 ∧ y.val % (2^63) = 0)))⟩

-- spec: types.class.structural gen.std.float
theorem one_and_half (entry : Option (PLift (Law binary64))) :
    let x : Fin (2^64) := 0x3ff8000000000000
    Agrees binary64 ∧ binary64.eq x x = true ∧
      Structural.compare binary64 x x entry = .error () := by
  intro x
  refine ⟨?_,rfl,(float_bound .binary64 binary64 (fun _ _ => Iff.rfl) entry x x).2⟩
  intro a b
  simp only [binary64,decide_eq_true_eq]
  rfl

-- spec: types.class.structural gen.std.float
theorem bits (p : Precision) :
    Law (scalar (id : Fin (2^p.width) → Fin (2^p.width))) :=
  injective _ (fun _ _ eq => eq)

/-- Both kinds of callable lack an Eq entry at the resolution boundary. -/
-- spec: types.class.structural
inductive Callable where
  | functionPointer | closure

-- spec: types.class.structural
def callableParent {R S M : Type} (v : View R S M) :
    Callable → Option (PLift (Parent v))
  | .functionPointer | .closure => none

-- spec: types.class.structural
theorem callable {R S M : Type} (v : View R S M) (kind : Callable)
    (b : Body (Identical v)) :
    install v ⟨callableParent v kind,b⟩ = .error () := by cases kind <;> rfl

-- spec: types.class.structural gen.std.exact-equiv
def extra : View Nat Nat (Nat × Bool) :=
  ⟨id,fun x => (x,false),fun x y => x.1 = y.1,fun x y => decide (x = y)⟩

-- spec: types.class.structural gen.std.exact-equiv
theorem outside : Law extra ∧ ¬ ExactLaws extra.rel := by
  refine ⟨⟨⟨⟨⟨fun _ _ h => Eq.symm h,fun _ _ _ h k => Eq.trans h k⟩,
    fun _ => rfl⟩,by intro x y; simp [extra]⟩,fun _ _ h => h⟩,?_⟩
  intro h
  have bad := h.exact (0,true) (0,false) rfl
  cases bad

-- spec: types.class.structural
def level : Schema Unit :=
  ⟨.either .unit (.field ()),by intro i; cases i; simp [Shape.fields]⟩

-- spec: types.class.structural
def byte (_ : Unit) := scalar (fun x : Fin 256 => x.val)

-- spec: types.class.structural
abbrev LevelValue := Whole level (fun _ => Fin 256)

-- spec: types.class.structural
def levelEq : LevelValue → LevelValue → Bool
  | .left _, .left _ => true
  | .right (.field x), .right (.field y) => decide (x = y)
  | _,_ => false

-- spec: types.class.structural gen.derive.checked
theorem level_code (x y : LevelValue) :
    levelEq x y = true ↔ Related (fun i a b => (byte i).eq a b = true) x y := by
  cases x with
  | left a =>
    cases a
    cases y with
    | left b => cases b; exact iff_of_true rfl (.left .unit)
    | right b => exact iff_of_false (fun h => Bool.false_ne_true h) (fun h => nomatch h)
  | right a =>
    cases a
    cases y with
    | left b => exact iff_of_false (fun h => Bool.false_ne_true h) (fun h => nomatch h)
    | right b =>
      cases b
      exact ⟨fun h => .right (.field h),fun h => by
        cases h with | right h => cases h with | field h => exact h⟩

-- spec: types.class.structural
def levelContext : Context level byte levelEq where
  header := ⟨.enumeration,.derivedRelations,true,fun _ => .resolved true []⟩
  visible := fun _ => false
  parent := fun _ _ => parent byte level levelEq (fun _ => (primitive 8).1.toParent) level_code
  fields := fun _ _ _ => (primitive 8).1

-- spec: types.class.structural types.class.literal
theorem level_case :
    let t := LiteralClass.Ty.derived ⟨.enumeration,[.resolved true],false,false⟩ [.base .integer]
    let on : LevelValue := .right (.field 2)
    let off : LevelValue := .left .unit
    LiteralClass.Has [] t ∧
    (comparisonStage level byte levelEq on on).check levelContext = .ok true ∧
    (comparisonStage level byte levelEq on off).check levelContext = .ok false := by
  refine ⟨(LiteralClass.membership ..).mp ?_,rfl,rfl⟩
  simp [LiteralClass.member]
  rfl

/-- Point and Tag have the same resolved two-word schema. Each position
is compared even though the two field types are the same. -/
-- spec: types.class.structural gen.derive.model.relations
def pair : Schema Unit :=
  ⟨.pair (.field ()) (.field ()),by intro i; cases i; simp [Shape.fields]⟩

-- spec: types.class.structural gen.derive.model.relations
def word (_ : Unit) := scalar (fun x : Fin (2^32) => x.val)

-- spec: types.class.structural gen.derive.model.relations
abbrev Two := Whole pair (fun _ => Fin (2^32))

-- spec: types.class.structural gen.derive.model.relations
def both : Two → Two → Bool
  | .pair (.field a) (.field b), .pair (.field c) (.field d) =>
      decide (a = c) && decide (b = d)

-- spec: types.class.structural gen.derive.model.relations gen.derive.checked
theorem both_code (x y : Two) :
    both x y = true ↔ Related (fun i a b => (word i).eq a b = true) x y := by
  cases x; rename_i a b; cases a; cases b
  cases y; rename_i a b; cases a; cases b
  constructor
  · intro h
    exact .pair (.field (Bool.and_eq_true_iff.mp h).1) (.field (Bool.and_eq_true_iff.mp h).2)
  · intro h
    cases h with
    | pair l r =>
      cases l with | field hl =>
        cases r with | field hr => exact Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

-- spec: gen.derive.model.relations gen.derive.checked
theorem point (x y : Fin (2^32)) :
    (aggregate word pair both).model ((aggregate word pair both).snap
      (.pair (.field x) (.field y))) = .pair (.field x.val) (.field y.val) ∧
    Parent (aggregate word pair both) ∧
    (∃ b out, (CheckedDerive.checkStage (aggregate word pair both)).check
      (.generated,b) = .ok out) := by
  have p := parent word pair both (fun _ => (primitive 32).1.toParent) both_code
  exact ⟨rfl,p,(CheckedDerive.possible ..).mpr ⟨p.relation.toPartialLaws,p.contract⟩⟩

-- spec: types.class.structural
def tag : Context pair word both where
  header := ⟨.structureType,.derivedRelations,true,fun _ => .resolved true []⟩
  visible := fun _ => false
  parent := fun _ _ => parent word pair both (fun _ => (primitive 32).1.toParent) both_code
  fields := fun _ _ _ => (primitive 32).1

-- spec: types.class.structural gen.derive.checked
theorem written_eq :
    let a : Two := .pair (.field 1) (.field 2)
    let b : Two := .pair (.field 1) (.field 3)
    (comparisonStage pair word both a b).check tag = .ok false ∧
    (∃ body out, (CheckedDerive.checkStage (aggregate word pair both)).check
      (.written,body) = .ok out) := by
  have p := (point 1 2).2.1
  exact ⟨rfl,(CheckedDerive.possible ..).mpr ⟨p.relation.toPartialLaws,p.contract⟩⟩

-- spec: types.class.structural
def tagModel := scalar (fun x : Fin (2^32) × Fin (2^32) => (x.1.val,x.2.val))

-- spec: types.class.structural types.class.literal
theorem written_model :
    derive pair {tag.header with model := .writtenModel} = .error () ∧
    (∃ q, Admits tagModel q) ∧
    ¬ LiteralClass.Has [] (.undeclared .structureType) := by
  refine ⟨rfl,(possible tagModel).mpr ?_,fun h => nomatch h⟩
  exact injective _ (fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h))
    (Fin.ext (congrArg Prod.snd h)))

end Reference.Validity.StructuralCases
