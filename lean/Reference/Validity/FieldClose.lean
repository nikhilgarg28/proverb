import Reference.Validity.FieldIndices

/-! At a whole use compare the type held by each initialized
occurrence with the declaration under the current sibling values.
The diagnostic carries all stale positions in declaration order. -/
namespace Reference.Validity.FieldClose
open TupleValues FieldFreeze FieldIndices

variable (p : Rules) (w : World)

-- spec: values.open.dependent types.tuple.dependent
def Ready (xs : List Cell) :=
  ∀ x ∈ xs, Converts p x.held (expected w (current xs) x.field)

-- spec: values.open.dependent types.tuple.dependent
def Stale (xs : List Cell) (i : Nat) :=
  ∃ x, xs[i]? = some x ∧ ¬ Converts p x.held (expected w (current xs) x.field)

-- spec: values.open.dependent types.tuple.dependent
def bad (xs : List Cell) (i : Nat) : Bool :=
  xs[i]?.any fun x => !(fits p x.held (expected w (current xs) x.field))

-- spec: values.open.dependent types.tuple.dependent
theorem stale (xs : List Cell) (i : Nat) : bad p w xs i = true ↔ Stale p w xs i := by
  unfold bad Stale
  cases xs[i]? <;> simp [← converts]

-- spec: values.open.dependent types.tuple.dependent
def report (xs : List Cell) := (List.range xs.length).filter (bad p w xs)

-- spec: values.open.dependent types.tuple.dependent
theorem precise (xs : List Cell) (i : Nat) : i ∈ report p w xs ↔ Stale p w xs i := by
  rw [report,List.mem_filter,List.mem_range,stale]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,h,_⟩
  exact (List.getElem?_eq_some_iff.mp h).1

-- spec: values.open.dependent types.tuple.dependent
theorem ready (xs : List Cell) : report p w xs = [] ↔ Ready p w xs := by
  constructor
  · intro h x m
    obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp m
    have no : ¬Stale p w xs i := by rw [← precise,h]; simp
    exact (converts ..).mp (by
      cases f : fits p x.held (expected w (current xs) x.field)
      · exact (no ⟨x,g,fun z => by cases f.symm.trans ((converts ..).mpr z)⟩).elim
      · rfl)
  · intro h
    cases eq : report p w xs with
    | nil => rfl
    | cons i is =>
      have m : i ∈ report p w xs := by rw [eq]; exact List.mem_cons_self
      obtain ⟨x,g,n⟩ := (precise ..).mp m
      exact (n (h _ (List.mem_of_getElem? g))).elim

-- spec: values.open.dependent types.tuple.dependent
def Labels (xs : List Cell) (ns : List Nat) :=
  ns ≠ [] ∧ ∃ f : Nat → Bool, (∀ i, f i = true ↔ Stale p w xs i) ∧
    ns = (List.range xs.length).filter f

-- spec: values.open.dependent types.tuple.dependent
def close (xs : List Cell) : Except (List Nat) Whole :=
  let ns := report p w xs
  if ns = [] then .ok (xs.map erase) else .error ns

-- spec: values.open.dependent types.tuple.dependent
theorem closed (xs : List Cell) (out : Whole) :
    close p w xs = .ok out ↔ Ready p w xs ∧ xs.map erase = out := by
  simp only [close,guard_success,ready,Except.ok.injEq]

-- spec: values.open.dependent types.tuple.dependent
theorem refused (xs : List Cell) (ns : List Nat) :
    close p w xs = .error ns ↔ Labels p w xs ns := by
  constructor
  · simp only [close]
    split
    · intro h; cases h
    · intro h; cases h; exact ⟨by assumption,_,stale p w xs,rfl⟩
  · rintro ⟨ne,f,h,rfl⟩
    have eq : f = bad p w xs := by
      funext i
      have same := (h i).trans (stale p w xs i).symm
      cases g : f i <;> cases q : bad p w xs i <;> simp_all
    cases eq
    change report p w xs ≠ [] at ne
    change close p w xs = .error (report p w xs)
    simp only [close]
    split
    · contradiction
    · rfl

-- spec: values.open.dependent types.tuple.dependent
def stage : Stage (List Cell) Whole (List Nat) where
  valid xs out := Ready p w xs ∧ xs.map erase = out
  rejects := Labels p w
  check := close p w
  accepts := closed p w
  errors := refused p w

-- spec: values.open.dependent types.tuple.dependent
theorem untouched (xs : Whole) : close p w (freeze w xs) = .ok xs := by
  have h := (frozen w xs _).mp rfl
  refine (closed ..).mpr ⟨?_,h.1⟩
  intro x m
  rw [instant,h.2 x m]
  exact reflexive ..

end Reference.Validity.FieldClose
