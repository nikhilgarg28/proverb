import Reference.Validity.EqualityCall

/-! The resolved comparison obligations in the equality fixtures. The
selection stages run before either operand is inspected by the method. -/
namespace Reference.Validity.EqualityCases
open Reference.Validity.Equivalence Structural StructuralLibrary Equality EqualityEntry EqualityCall

-- spec: gen.std.equality
def args {R : Type} (a b : R) : Operands R (R × R) := ⟨Prod.fst,Prod.snd,(a,b)⟩

-- spec: gen.std.equality gen.std.tuple-impl
def u32 := scalar (fun x : Fin (2^32) => x.val)

-- spec: gen.std.equality gen.std.tuple-impl
def wordEntry : Entry u32 .partialEq := some ⟨inherited _ (primitive 32).1.toParent⟩

-- spec: gen.std.equality
theorem sequences (bound : Nat → Prop) (a b : {xs : List (Fin (2^32)) // bound xs.length}) :
    (pipeline _ (sequenceStage u32 .partialEq bound) (args a b)).check ((0,0),wordEntry) =
      .ok (sameList u32.eq a.val b.val,(a,b)) := rfl

-- spec: gen.std.equality
theorem aggregate (width : Nat)
    (a b : {xs : List (Fin (2^32)) // xs.length = 2})
    (x y : {xs : List (Fin (2^32)) // xs.length < 2^width}) :
    (pipeline _ (sequenceStage u32 .partialEq (· = 2)) (args a b)).check ((0,0),wordEntry) =
      .ok (sameList u32.eq a.val b.val,(a,b)) ∧
    (pipeline _ (sequenceStage u32 .partialEq (· < 2^width)) (args x y)).check ((1,1),wordEntry) =
      .ok (sameList u32.eq x.val y.val,(x,y)) :=
  ⟨sequences (· = 2) a b,rfl⟩

variable {R S M : Type} (v : View R S M)

-- spec: gen.std.equality
theorem empty_array :
    let empty : {xs : List R // xs.length = 0} := ⟨[],rfl⟩
    (pipeline _ (sequenceStage v .partialEq (· = 0)) (args empty empty)).check
      ((0,0),none) = .error (.inr (.inl ())) := rfl

-- spec: gen.std.equality
theorem optional_bound (h : Needs v .partialEq) (a b : Option R) :
    (pipeline _ (optionalStage v .partialEq) (args a b)).check ((0,0),some ⟨h⟩) =
      .ok ((optional v).eq a b,(a,b)) := rfl

-- spec: gen.std.equality
theorem both_none :
    (pipeline _ (optionalStage v .partialEq) (args none none)).check ((0,0),none) =
      .error (.inr (.inl ())) := rfl

-- spec: gen.std.equality gen.std.tuple-impl
theorem unit_result (a b : Sum Unit (Fin (2^32))) :
    let unit := scalar (id : Unit → Unit)
    let evidence : Entry unit .partialEq := some ⟨inherited _ (primitive 32).2.2.2.2.toParent⟩
    (pipeline _ (outcomeStage unit u32 .partialEq) (args a b)).check ((0,0),(evidence,wordEntry)) =
      .ok ((outcome unit u32).eq a b,(a,b)) := rfl

-- spec: gen.std.equality gen.std.tuple-impl
theorem singleton :
    let a := fun _ : Fin 1 => (1 : Fin (2^32))
    (pipeline _ (EqualityEntry.tupleStage .partialEq (fun _ : Fin 1 => u32)) (args a a)).check
      ((0,0),fun _ => wordEntry) = .ok (true,(a,a)) := rfl

-- spec: gen.std.equality gen.std.tuple-impl
theorem thirteen :
    let a := fun i : Fin 13 => (⟨i.val,Nat.lt_trans i.isLt (by decide)⟩ : Fin (2^32))
    (pipeline _ (EqualityEntry.tupleStage .partialEq (fun _ : Fin 13 => u32)) (args a a)).check
      ((0,0),fun _ => wordEntry) = .error (.inr (.inl ())) := rfl

-- spec: gen.std.equality gen.derive.checked
theorem capacities :
    let vec := CheckedDerive.vector false
    let a : List Nat × Nat := ([],0)
    let b : List Nat × Nat := ([],1)
    let p : Needs vec .partialEq := inherited _ CheckedDerive.payload.1
    (pipeline _ (userStage vec .partialEq) (args a b)).check
      ((0,0),some (.written,.proved p)) = .ok (true,(a,b)) ∧
    (pipeline _ (userStage vec .partialEq) (args a b)).check
      ((0,0),none) = .error (.inr (.inl ())) := ⟨rfl,rfl⟩

end Reference.Validity.EqualityCases
