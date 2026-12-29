import Reference.Validity.OrderScan

/-! Compare a heterogeneous product in increasing index order.
The model order groups a prefix and its last field. Agreement with
the flat scan therefore needs a theorem about concatenation. -/
namespace Reference.Validity.TupleComparison
open Reference.Validity.Structural StructuralLibrary TupleOrder OrderRelation OrderScan

-- spec: gen.std.ordering gen.std.tuple-impl
theorem singleton (f : Probe) : (scan [f]).direction = f () := by
  by_cases h : f () = some .eq <;> simp [scan,h,bump]

-- spec: gen.std.ordering gen.std.tuple-impl
theorem agreement {n : Nat} {M : Fin n → Type} (le : ∀ i, M i → M i → Prop)
    (x y : Tuple M) (inspect : Fin n → Probe)
    (h : ∀ i, DescribesResult (le i) (x i) (y i) (inspect i ())) :
    DescribesResult (order le) x y (scan ((List.finRange n).map inspect)).direction := by
  induction n with
  | zero => exact ⟨True.intro,True.intro⟩
  | succ n ih =>
    let last := inspect (Fin.last n)
    have left := ih (M := fun i => M i.castSucc) (fun i => le i.castSucc)
      (splitLast x).1 (splitLast y).1 (inspect ∘ Fin.castSucc) (fun i => h i.castSucc)
    have joint := combines (last := last) left (h (Fin.last n))
    rw [List.finRange_succ_last,List.map_append,List.map_map,List.map_singleton,appended,singleton]
    exact reindex joint Iff.rfl Iff.rfl

variable {n : Nat} {X Y Z : Fin n → Type} {v : ∀ i, View (X i) (Y i) (Z i)}
    {g : Grade} (parts : ∀ i, Method (v i) g)

-- spec: gen.std.ordering gen.std.tuple-impl
def compare (a b : Tuple X) : Report :=
  scan ((List.finRange n).map (fun i _ => (parts i).cmp (a i) (b i)))

-- spec: gen.std.ordering gen.std.tuple-impl gen.std.equality
theorem tied (a b : Tuple X) :
    (compare parts a b).direction = some .eq ↔ (product v).eq a b = true := by
  simp [compare,OrderScan.tied,List.mem_map,product,List.all_eq_true,agrees_eq]

-- spec: gen.std.ordering gen.std.tuple-impl gen.std.logical
theorem models :
    Laws (product v).rel (order (fun i => (parts i).le)) g := by
  cases g with
  | partialOrd => exact product_weak _ _ (fun i => (parts i).laws)
  | ord => exact TupleOrder.all _ _ (fun i => (parts i).laws)

-- spec: gen.std.ordering gen.std.tuple-impl gen.std
def method : Method (product v) g where
  le := order (fun i => (parts i).le)
  cmp a b := (compare parts a b).direction
  parent := Equality.tuple_needs v g.parent (fun i => (parts i).parent)
  laws := models parts
  agrees a b := agreement (fun i => (parts i).le)
    (fun i => (v i).model ((v i).snap (a i))) (fun i => (v i).model ((v i).snap (b i)))
    (fun i _ => (parts i).cmp (a i) (b i)) (fun i => (parts i).agrees (a i) (b i))

-- spec: gen.std.ordering gen.std.tuple-impl gen.std
theorem total {fields : ∀ i, Method (v i) .ord} :
    ModelOrder.Ordered (product v) (order (fun i => (fields i).le))
      (fun a b => (compare fields a b).direction.getD .eq) :=
  ordered (method fields)

-- spec: gen.std.ordering gen.std.tuple-impl
theorem two {A B C : Fin 2 → Type} {views : ∀ i, View (A i) (B i) (C i)}
    (methods : ∀ i, Method (views i) g) (a b : Tuple A)
    (stop : (methods 0).cmp (a 0) (b 0) ≠ some .eq) :
    compare methods a b = ⟨(methods 0).cmp (a 0) (b 0),1⟩ := by
  change scan [(fun _ => (methods 0).cmp (a 0) (b 0)),(fun _ => (methods 1).cmp (a 1) (b 1))] = _
  rw [scan,ite_eq_right stop]

end Reference.Validity.TupleComparison
