import Reference.Validity.SignatureSchedule

/-! Lift arbitrary checked per-item stages to every permitted ordering
of a dependency batch. The successful observation is the complete
keyed table. A failure keeps the original item and diagnostic. -/
namespace Reference.Validity.SignatureJobs
open SignatureSchedule SignatureOrder ProofInputs
variable {A E I : Type}

-- spec: logic.unfold.signature
def finish (s : Batch A) : Option (Table A) :=
  if s.todo.isEmpty then some s.saved else none

-- spec: logic.unfold.signature
def rules (ds : List Link) (order : ∃ r, Order ds r) (run : Item → Except E A) :
    ScheduledRules Item (Batch A) (Table A) E where
  apply := fire ds run
  finish := finish
  meaning := meaning run
  fault := Fault run
  rank s := s.todo.length
  advance := advance ds run _ _ _
  reject := failed ds run _ _ _
  finished := by
    rintro ⟨xs,saved⟩ out done
    cases xs with
    | nil =>
      cases done
      constructor
      · simp [meaning,clean]
        funext i; simp [result]
      · intro site; simp [fire,enabled]
    | cons => contradiction
  progress := by
    intro s more
    have nonempty : s.todo ≠ [] := by
      intro eq; simp [finish,eq] at more
    obtain ⟨i,yes⟩ := progress ds order s.todo nonempty
    exact ⟨i,(fires ..).mpr yes⟩

-- spec: logic.unfold.signature
theorem terminates (ds : List Link) (order : ∃ r, Order ds r) (run : Item → Except E A) :
    WellFounded (fun t s => Fires (fire ds run) s t) :=
  (rules ds order run).normalization.terminates

-- spec: logic.unfold.signature
theorem finishes (ds : List Link) (order : ∃ r, Order ds r) (run : Item → Except E A)
    (s : Batch A) :
    ∃ t, Steps (Fires (fire ds run)) (.ok s) t ∧
      (rules ds order run).Final t (meaning run s) :=
  (rules ds order run).normalization.finishes (.ok s)

-- spec: logic.unfold.signature
theorem agree (ds : List Link) (order : ∃ r, Order ds r) (run : Item → Except E A)
    (s : Batch A) (u v : Except E (Batch A)) (x y : Option (Table A))
    (left : Steps (Fires (fire ds run)) (.ok s) u)
    (right : Steps (Fires (fire ds run)) (.ok s) v)
    (first : (rules ds order run).Final u x) (second : (rules ds order run).Final v y) :
    x = y :=
  (rules ds order run).normalization.unique_outcome left right first second

-- spec: logic.unfold.signature
def runAt (p : Stage I A E) (input : Item → I) (i : Item) : Except (Item × E) A :=
  (p.check (input i)).mapError (fun e => (i,e))

-- spec: logic.unfold.signature
theorem justified (ds : List Link) (order : ∃ r, Order ds r) (p : Stage I A E)
    (input : Item → I) (s : Batch A) (i : Item) (e : E)
    (steps : Steps (Fires (fire ds (runAt p input))) (.ok s) (.error (i,e))) :
    i ∈ s.todo ∧ p.rejects (input i) e := by
  obtain ⟨j,mem,err⟩ := (rules ds order (runAt p input)).reported steps
  rw [runAt] at err
  cases h : p.check (input j) <;> rw [h] at err
  · cases err
    exact ⟨mem,(p.errors ..).mp h⟩
  · contradiction

-- spec: logic.unfold.signature
theorem complete_table (ds : List Link) (order : ∃ r, Order ds r) (p : Stage I A E)
    (input : Item → I) (s t : Batch A)
    (steps : Steps (Fires (fire ds (runAt p input))) (.ok s) (.ok t)) (done : t.todo = []) :
    (∀ i ∈ s.todo, ∃ a, t.saved i = some a ∧ p.valid (input i) a) ∧
    (∀ i ∉ s.todo, t.saved i = s.saved i) := by
  have terminal : (rules ds order (runAt p input)).Final (.ok t) (some t.saved) :=
    ⟨t.saved,by change finish t = _; simp [finish,done],rfl⟩
  have eq : meaning (runAt p input) s = some t.saved :=
    ((rules ds order (runAt p input)).normalization.preserves_steps steps).trans
      ((rules ds order (runAt p input)).normalization.reads terminal)
  rw [meaning] at eq
  split at eq
  · next h =>
    have same := Option.some.inj eq
    constructor
    · intro i mem
      have yes := List.all_eq_true.mp h i mem
      rw [← same,result,ite_eq_left mem,runAt]
      rw [runAt] at yes
      cases hx : p.check (input i) <;> rw [hx] at yes
      · contradiction
      · exact ⟨_,rfl,(p.accepts ..).mp hx⟩
    · intro i no; rw [← same,result,ite_eq_right no]
  · contradiction

end Reference.Validity.SignatureJobs
