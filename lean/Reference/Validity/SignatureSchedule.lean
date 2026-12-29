import Reference.Validity.SignatureCycles
import Reference.Validity.Transform

/-! Execute the checking jobs for a resolved program. The caller
provides immutable per-item judgments. Only prerequisites still in
the batch can block a job. Completed results are indexed by item,
so checking order never becomes part of the resulting program. -/
namespace Reference.Validity.SignatureSchedule
open ProofInputs SignatureOrder
variable {A E : Type}

-- spec: logic.unfold.signature
abbrev Table (A : Type) := Item → Option A

-- spec: logic.unfold.signature
structure Batch (A : Type) where
  todo : List Item
  saved : Table A

-- spec: logic.unfold.signature
def enabled (ds : List Link) (xs : List Item) (i : Item) :=
  decide (i ∈ xs) && ds.all fun e =>
    decide (source e ≠ i) || decide (prerequisite e ∉ xs)

-- spec: logic.unfold.signature
theorem ready (ds : List Link) (xs : List Item) (i : Item) :
    enabled ds xs i = true ↔ i ∈ xs ∧ ∀ e ∈ ds, source e = i → prerequisite e ∉ xs := by
  simp only [enabled,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true]
  constructor
  · exact fun ⟨mem,h⟩ => ⟨mem,fun e he eq => (h e he).resolve_left (fun no => no eq)⟩
  · rintro ⟨mem,h⟩
    refine ⟨mem,fun e he => ?_⟩
    by_cases eq : source e = i
    · exact .inr (h e he eq)
    · exact .inl eq

-- spec: logic.unfold.signature
theorem least (r : Item → Nat) (xs : List Item) (someWork : xs ≠ []) :
    ∃ i ∈ xs, ∀ j ∈ xs, r i ≤ r j := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    by_cases empty : xs = []
    · subst xs; exact ⟨i,.head _,by simp⟩
    obtain ⟨a,mem,best⟩ := ih empty
    rcases Nat.le_total (r i) (r a) with h|h
    · refine ⟨i,.head _,?_⟩
      intro j m
      rcases List.mem_cons.mp m with rfl|tail
      · exact Nat.le_refl _
      · exact Nat.le_trans h (best _ tail)
    · refine ⟨a,.tail _ mem,?_⟩
      intro j m
      rcases List.mem_cons.mp m with rfl|tail
      · exact h
      · exact best _ tail

-- spec: logic.unfold.signature
theorem progress (ds : List Link) (order : ∃ r, Order ds r) (xs : List Item)
    (more : xs ≠ []) : ∃ i, enabled ds xs i = true := by
  obtain ⟨r,ordered⟩ := order
  obtain ⟨i,mem,minimal⟩ := least r xs more
  refine ⟨i,(ready ..).mpr ⟨mem,?_⟩⟩
  rintro e h rfl waiting
  exact Nat.not_lt_of_ge (minimal _ waiting) (ordered e h)

-- spec: logic.unfold.signature
def save (s : Batch A) (i : Item) (a : A) : Batch A :=
  ⟨s.todo.filter (fun j => decide (j ≠ i)),fun j => if j = i then some a else s.saved j⟩

-- spec: logic.unfold.signature
def fire (ds : List Link) (run : Item → Except E A) (i : Item) (s : Batch A) :
    Change (Batch A) E :=
  if enabled ds s.todo i then
    match run i with
    | .ok a => .advance (save s i a)
    | .error e => .reject e
  else .blocked

-- spec: logic.unfold.signature
theorem fires (ds : List Link) (run : Item → Except E A) (i : Item) (s : Batch A) :
    fire ds run i s ≠ .blocked ↔ enabled ds s.todo i = true := by
  cases h : enabled ds s.todo i <;> cases eq : run i <;> simp [fire,h,eq]

-- spec: logic.unfold.signature
def clean (run : Item → Except E A) (s : Batch A) :=
  s.todo.all (fun i => (run i).toOption.isSome)

-- spec: logic.unfold.signature
def result (run : Item → Except E A) (s : Batch A) : Table A :=
  fun i => if i ∈ s.todo then (run i).toOption else s.saved i

-- spec: logic.unfold.signature
def meaning (run : Item → Except E A) (s : Batch A) : Option (Table A) :=
  if clean run s then some (result run s) else none

-- spec: logic.unfold.signature
def Fault (run : Item → Except E A) (s : Batch A) (e : E) :=
  ∃ i ∈ s.todo, run i = .error e

-- spec: logic.unfold.signature
theorem stable (run : Item → Except E A) (i : Item) (s : Batch A) (a : A)
    (mem : i ∈ s.todo) (ok : run i = .ok a) :
    meaning run s = meaning run (save s i a) := by
  have good : clean run s = true ↔ clean run (save s i a) = true := by
    simp only [clean,save,List.all_eq_true,List.mem_filter,decide_eq_true_eq]
    constructor
    · exact fun h j m => h j m.1
    · intro h j m
      by_cases same : j = i
      · subst j; rw [ok]; rfl
      · exact h j ⟨m,same⟩
  have equal : result run s = result run (save s i a) := by
    funext j
    by_cases same : j = i
    · subst j; simp [result,save,mem,ok,Except.toOption]
    · simp [result,save,same]
  simp only [meaning,good,equal]

-- spec: logic.unfold.signature
theorem advance (ds : List Link) (run : Item → Except E A) (i : Item) (s t : Batch A)
    (step : fire ds run i s = .advance t) :
    meaning run s = meaning run t ∧ t.todo.length < s.todo.length ∧
      ∀ e, Fault run t e → Fault run s e := by
  rw [fire] at step
  split at step
  · next yes =>
    have mem := ((ready ..).mp yes).1
    cases h : run i <;> rw [h] at step
    · contradiction
    · cases step
      refine ⟨stable run i s _ mem h,List.length_filter_lt_length_iff_exists.mpr
        ⟨i,mem,by simp⟩,?_⟩
      rintro e ⟨j,m,failed⟩
      exact ⟨j,(List.mem_filter.mp m).1,failed⟩
  · contradiction

-- spec: logic.unfold.signature
theorem failed (ds : List Link) (run : Item → Except E A) (i : Item) (s : Batch A) (e : E)
    (step : fire ds run i s = .reject e) :
    meaning run s = none ∧ Fault run s e := by
  rw [fire] at step
  split at step
  · next yes =>
    have mem := ((ready ..).mp yes).1
    cases h : run i <;> rw [h] at step
    · cases step
      have bad : clean run s ≠ true := by
        intro good
        have one := List.all_eq_true.mp good i mem
        rw [h] at one
        contradiction
      exact ⟨by rw [meaning,ite_eq_right bad],i,mem,h⟩
    · contradiction
  · contradiction

end Reference.Validity.SignatureSchedule
