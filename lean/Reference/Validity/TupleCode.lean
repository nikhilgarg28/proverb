import Reference.Validity.TupleLinks

/-! Comparison bodies at the component-call boundary. The argument
of a call is the field position in the borrowed pair. The interpreter
of a target uses the selected method at that position. -/
namespace Reference.Validity.TupleCode
open LibraryCode TupleOrder OrderScan

variable {n : Nat} (dict : Fin n → Nat)

-- spec: gen.std.tuple-impl gen.std.equality gen.compile
def equality : List (Fin n) → Body (Fin n) Nat Bool Bool
  | [] => .done true
  | i :: rest => .call i i.val fun value => if value then equality rest else .done false

-- spec: gen.std.tuple-impl gen.std.ordering gen.compile
def ordering : List (Fin n) → Body (Fin n) Nat (Option Ordering) (Option Ordering)
  | [] => .done (some .eq)
  | i :: rest => .call i i.val fun value =>
    if value = some .eq then ordering rest else .done value

-- spec: gen.std.tuple-impl gen.std.equality gen.compile
theorem all_fields (invoke : Invoke Nat Bool Unit Empty) (test : Fin n → Bool)
    (calls : ∀ i, invoke (dict i) i.val () = .ok (test i,())) (is : List (Fin n)) :
    run invoke dict (equality is) () = .ok (is.all test,()) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [equality,run,calls,List.all_cons]
    cases test i <;> simp [run,ih]

-- spec: gen.std.tuple-impl gen.std.ordering gen.compile
theorem scanned (invoke : Invoke Nat (Option Ordering) Nat Empty)
    (test : Fin n → Option Ordering)
    (calls : ∀ i c, invoke (dict i) i.val c = .ok (test i,c+1))
    (is : List (Fin n)) (start : Nat) :
    let trace := scan (is.map (fun i _ => test i))
    run invoke dict (ordering is) start = .ok (trace.direction,start + trace.count) := by
  induction is generalizing start with
  | nil => rfl
  | cons i is ih =>
    simp only [ordering,run,calls,List.map_cons,scan]
    split
    · simp only [ih,bump,Nat.add_succ,Nat.succ_add]
    · rfl

variable {X Y Z : Fin n → Type} (parts : ∀ i, Structural.View (X i) (Y i) (Z i))
    (a b : Tuple X)

-- spec: gen.std.tuple-impl gen.std.equality gen.compile
theorem equality_result (invoke : Invoke Nat Bool Unit Empty)
    (calls : ∀ i, invoke (dict i) i.val () = .ok ((parts i).eq (a i) (b i),())) :
    let code := equality (List.finRange n)
    let expected := Except.ok (ε := Empty) ((StructuralLibrary.product parts).eq a b,())
    run invoke dict code () = expected ∧ run invoke id (specialize dict code) () = expected := by
  have h := all_fields dict invoke (fun i => (parts i).eq (a i) (b i)) calls (List.finRange n)
  exact ⟨h,(dispatch ..).trans h⟩

-- spec: gen.std.tuple-impl gen.std.ordering gen.compile
theorem order_result (g : OrderRelation.Grade) (methods : ∀ i, OrderRelation.Method (parts i) g)
    (invoke : Invoke Nat (Option Ordering) Nat Empty)
    (calls : ∀ i c, invoke (dict i) i.val c = .ok ((methods i).cmp (a i) (b i),c+1)) :
    let code := ordering (List.finRange n)
    let trace := TupleComparison.compare methods a b
    let expected := Except.ok (ε := Empty) (trace.direction,trace.count)
    run invoke dict code 0 = expected ∧ run invoke id (specialize dict code) 0 = expected := by
  have h := scanned dict invoke (fun i => (methods i).cmp (a i) (b i)) calls (List.finRange n) 0
  simp only [Nat.zero_add] at h
  exact ⟨h,(dispatch ..).trans h⟩

end Reference.Validity.TupleCode
