import Reference.Validity.OrderCall
import Reference.Validity.EqualityCases
import Reference.Validity.BooleanOrder

/-! Resolved operands from the comparison fixtures. Keep absence,
an unordered observation, and a false result contract distinct. -/
namespace Reference.Validity.OrderCases
open Reference.Validity.Structural StructuralLibrary EqualityCases ModelOrder OrderRelation
open OrderEntry OrderCall

-- spec: gen.std.ordering
abbrev Word := Fin (2^32)

-- spec: gen.std.ordering
def cmp (a b : Word) : Ordering :=
  if a.val < b.val then .lt else if b.val < a.val then .gt else .eq

-- spec: gen.std.ordering gen.std
theorem lawful : Ordered u32 Nat.le cmp where
  parent := (primitive 32).1.toParent
  model := {
    toEquivLaws := (primitive 32).1.relation
    reflexive := Nat.le_refl
    transitive := fun _ _ _ => Nat.le_trans
    total := Nat.le_total
    tie := fun _ _ => ⟨fun h => Nat.le_antisymm h.1 h.2,fun e => e ▸ ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    le_decidable := fun a b => Decidable.em (a ≤ b)
  }
  agrees a b := by
    change Describes Nat.le a.val b.val (cmp a b)
    unfold cmp
    split
    · rename_i lt
      exact ⟨Nat.le_of_lt lt,Nat.not_le_of_lt lt⟩
    · rename_i ab
      split
      · rename_i lt
        exact ⟨Nat.le_of_lt lt,Nat.not_le_of_lt lt⟩
      · rename_i ba
        exact ⟨Nat.le_of_not_lt ba,Nat.le_of_not_lt ab⟩

-- spec: gen.std.ordering
def word : Method u32 .partialOrd :=
  ⟨Nat.le,fun a b => some (cmp a b),Equality.inherited _ lawful.parent,
   OrderRelation.inherited lawful.model,lawful.agrees⟩

-- spec: gen.std.ordering gen.std.tuple-impl
theorem singleton :
    let a := fun _ : Fin 1 => (1 : Word)
    let b := fun _ : Fin 1 => (2 : Word)
    (pipeline (args a b) (OrderEntry.tupleStage .partialOrd (fun _ : Fin 1 => u32))).check
      ((0,0),fun _ => some word) = .ok (some .lt,(a,b)) := rfl

-- spec: gen.std.ordering
def pair (a b : Word) := fun i : Fin 2 => if i.val = 0 then a else b

-- spec: gen.std.ordering
def examplePair :=
  pipeline (args (pair 1 100) (pair 2 0)) (OrderEntry.tupleStage .partialOrd (fun _ : Fin 2 => u32))

-- spec: gen.std.ordering
theorem lexicographic :
    examplePair.check ((0,0),fun _ => some word) = .ok (some .lt,(pair 1 100,pair 2 0)) := rfl

-- spec: gen.std.ordering
theorem contract :
    ∃ d state, examplePair.check ((0,0),fun _ => some word) = .ok (d,state) ∧
      BooleanOrder.contractStage.check (decide (d = some .lt)) = .ok true ∧
      BooleanOrder.contractStage.check (decide (d = some .gt)) = .error () :=
  ⟨_,_,lexicographic,rfl,rfl⟩

-- spec: gen.std.ordering
theorem unreached (later : OrderScan.Probe) :
    OrderScan.scan [fun _ => word.cmp 0 1,later] = ⟨some .lt,1⟩ := rfl

-- spec: gen.std.ordering
theorem variants (a b : Option Word) (x y : Sum Word Word) :
    (pipeline (args a b) (optionStage .partialOrd u32)).check ((0,0),some word) =
      .ok (VariantOrder.optionCmp word.cmp a b,(a,b)) ∧
    (pipeline (args x y) (resultStage .partialOrd u32 u32)).check ((0,0),(some word,some word)) =
      .ok (VariantOrder.resultCmp word.cmp word.cmp x y,(x,y)) ∧
    VariantOrder.optionCmp word.cmp none (some 0) = some .lt ∧
    VariantOrder.resultCmp word.cmp word.cmp (.inl 99) (.inr 0) = some .lt :=
  ⟨rfl,rfl,rfl,rfl⟩

-- spec: gen.std.ordering
theorem sequence (bound : Nat → Prop) (a b : {xs : List Word // bound xs.length}) :
    (pipeline (args a b) (sequenceStage .ord u32 bound)).check ((0,0),some (ofOrd lawful)) =
      .ok (SequenceOrder.run word.cmp a.val b.val,(a,b)) := rfl

-- spec: gen.std.tuple-impl gen.std.equality
theorem dozen :
    let a := fun i : Fin 12 => (⟨i.val,Nat.lt_trans i.isLt (by decide)⟩ : Word)
    (EqualityCall.pipeline _ (EqualityEntry.tupleStage .partialEq (fun _ : Fin 12 => u32))
      (args a a)).check ((0,0),fun _ => wordEntry) = .ok (true,(a,a)) := rfl

-- spec: gen.std.tuple-impl gen.std.equality
theorem missing {R S M : Type} (v : View R S M) (a b : Fin 1 → R) :
    (EqualityCall.pipeline _ (EqualityEntry.tupleStage .partialEq (fun _ : Fin 1 => v))
      (args a b)).check ((0,0),fun _ => none) = .error (.inr (.inl ())) := rfl

/- The only value of this example is unrelated even to itself.
    This witnesses a lawful partial order with an unordered result. -/
-- spec: gen.std.ordering gen.std.logical
def lone : View Unit Unit Unit := ⟨id,id,fun _ _ => False,fun _ _ => false⟩

-- spec: gen.std.ordering gen.std.logical
def apart : Method lone .partialOrd where
  le := fun _ _ => False
  cmp := fun _ _ => none
  parent := ⟨⟨fun _ _ => id,fun _ _ _ h _ => h⟩,fun _ _ => by simp [lone]⟩
  laws := ⟨⟨fun _ _ => id,fun _ _ _ h _ => h⟩,fun _ _ _ h _ => h,
    fun _ _ => ⟨And.left,fun h => ⟨h,h⟩⟩⟩
  agrees _ _ := ⟨id,id⟩

-- spec: gen.std.ordering gen.std.logical
theorem observed :
    let x := some ()
    (pipeline (args x x) (optionStage .partialOrd lone)).check ((0,0),some apart) =
      .ok (none,(x,x)) ∧
    (pipeline (args x x) (optionStage .partialOrd lone)).check ((0,0),none) =
      .error (.inr (.inl ())) ∧
    ¬ Nonempty (Method lone .ord) := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨m⟩
  have law : Total lone.rel m.le := m.laws
  exact law.refl ()

end Reference.Validity.OrderCases
