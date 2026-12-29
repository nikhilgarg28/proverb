import Reference.Validity.FieldFreeze

/-! The ordinary type view gives the normalized non-index shape and
ordered identities of the index terms. Equal identities require no
hole. A proof of equality can still relate distinct identities. -/
namespace Reference.Validity.FieldIndices
open TupleValues FieldFreeze

-- spec: values.open.dependent perm.index-eq
structure Shape where
  head : Nat
  indices : List Nat

-- spec: values.open.dependent perm.index-eq
abbrev Pair := Nat × Nat

-- spec: values.open.dependent perm.index-eq
inductive Differences : List Nat → List Nat → List Pair → Prop where
  | nil : Differences [] [] []
  | same : Differences xs ys zs → Differences (x :: xs) (x :: ys) zs
  | different : x ≠ y → Differences xs ys zs →
      Differences (x :: xs) (y :: ys) ((x,y) :: zs)

-- spec: values.open.dependent perm.index-eq
def compare : List Nat → List Nat → Except Unit (List Pair)
  | [],[] => .ok []
  | x :: xs,y :: ys => do
    let rest ← compare xs ys
    return if x = y then rest else (x,y) :: rest
  | _,_ => .error ()

-- spec: values.open.dependent perm.index-eq
theorem compared (xs ys : List Nat) (zs : List Pair) :
    compare xs ys = .ok zs ↔ Differences xs ys zs := by
  constructor
  · induction xs generalizing ys zs with
    | nil => cases ys <;> intro h <;> cases h; exact .nil
    | cons x xs ih =>
      cases ys with
      | nil => intro h; cases h
      | cons y ys =>
        rw [compare,bind_ok]
        rintro ⟨more,h,q⟩
        by_cases eq : x = y
        · rw [ite_eq_left eq] at q; cases q; cases eq; exact .same (ih _ _ h)
        · rw [ite_eq_right eq] at q; cases q; exact .different eq (ih _ _ h)
  · intro h
    induction h with
    | nil => rfl
    | same _ ih => rw [compare,ih]; simp
    | different ne _ ih => rw [compare,ih]; simp [ne]; rfl

-- spec: values.open.dependent perm.index-eq
theorem exact_pairs (h : Differences xs ys zs) :
    xs.length = ys.length ∧ zs = (xs.zip ys).filter (fun p => decide (p.1 ≠ p.2)) := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | same _ ih =>
    refine ⟨congrArg Nat.succ ih.1,?_⟩
    rw [List.zip_cons_cons,List.filter_cons,ite_eq_right (by simp)]
    exact ih.2
  | different ne _ ih =>
    refine ⟨congrArg Nat.succ ih.1,?_⟩
    rw [List.zip_cons_cons,List.filter_cons,ite_eq_left (decide_eq_true ne),ih.2]

-- spec: values.open.dependent perm.index-eq
def holes (a b : Shape) :=
  if a.head = b.head then compare a.indices b.indices else .error ()

-- spec: values.open.dependent perm.index-eq
theorem generated (a b : Shape) (zs : List Pair) :
    holes a b = .ok zs ↔ a.head = b.head ∧ Differences a.indices b.indices zs := by
  rw [holes,guard_success,compared]

-- spec: values.open.dependent perm.index-eq
def stage (a : Shape) := Stage.ofDecision (holes a)
  (fun b zs => a.head = b.head ∧ Differences a.indices b.indices zs) (generated a)

-- spec: values.open.dependent perm.index-eq
structure Rules where
  shape : Expected → Shape
  equality : Stage Pair Unit Unit

variable (p : Rules)

-- spec: values.open.dependent perm.index-eq
def Converts (a b : Expected) :=
  ∃ zs, (stage (p.shape a)).valid (p.shape b) zs ∧ ∀ z ∈ zs, p.equality.valid z ()

-- spec: values.open.dependent perm.index-eq
def fits (a b : Expected) : Bool :=
  match holes (p.shape a) (p.shape b) with
  | .error _ => false
  | .ok zs => zs.all fun z => (p.equality.check z).isOk

-- spec: values.open.dependent perm.index-eq
theorem converts (a b : Expected) : fits p a b = true ↔ Converts p a b := by
  have each (z : Pair) : (p.equality.check z).isOk = true ↔ p.equality.valid z () := by
    rw [← Stage.accepts]; cases p.equality.check z <;> simp [Except.isOk,Except.toBool]
  unfold fits Converts
  change _ ↔ ∃ zs, ((p.shape a).head = (p.shape b).head ∧
    Differences (p.shape a).indices (p.shape b).indices zs) ∧ _
  simp only [← generated]
  cases holes (p.shape a) (p.shape b) <;> simp [List.all_eq_true,each]

-- spec: values.open.dependent perm.index-eq
theorem reflexive (a : Expected) : Converts p a a := by
  refine ⟨[],⟨rfl,?_⟩,by simp⟩
  generalize (p.shape a).indices = xs
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .same ih

-- spec: values.open.dependent perm.index-eq
theorem necessary (ok : Converts p a b) {i : Nat}
    (left : (p.shape a).indices[i]? = some x) (right : (p.shape b).indices[i]? = some y)
    (ne : x ≠ y) : p.equality.valid (x,y) () := by
  obtain ⟨zs,⟨_,diff⟩,solved⟩ := ok
  apply solved
  rw [(exact_pairs diff).2,List.mem_filter]
  exact ⟨List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨left,right⟩), decide_eq_true ne⟩

end Reference.Validity.FieldIndices
