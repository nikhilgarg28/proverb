import Reference.Validity.YieldEnd

/-! Typed occurrences distinguish receipt from release even
inside a larger proposition. Result proofs and gives entries obey
the same timing. Keep source order and term identity inside each
phase. Inputs are declared facts, never private body observations. -/
namespace Reference.Validity.YieldFacts
open VersionRead (Tree refs)
open TupleReads (Use)

-- spec: fn.accessor.yield fn.accessor.final
inductive Channel where
  | result | gives

-- spec: fn.accessor.yield fn.accessor.final
structure Fact where
  channel : Channel
  name : Nat
  type : Tree Use

-- spec: fn.accessor.yield fn.accessor.final
def Late (f : Fact) := ∃ u ∈ refs f.type, u.final = true

-- spec: fn.accessor.yield fn.accessor.final
def late (f : Fact) := (refs f.type).any (·.final)

-- spec: fn.accessor.yield fn.accessor.final
theorem detected (f : Fact) : late f = true ↔ Late f :=
  List.any_eq_true

-- spec: fn.accessor.yield fn.accessor.final
structure Split where
  now : List Fact
  later : List Fact

-- spec: fn.accessor.yield fn.accessor.final
inductive Partition : List Fact → Split → Prop where
  | nil : Partition [] ⟨[],[]⟩
  | immediate : ¬ Late f → Partition fs out →
      Partition (f :: fs) {out with now := f :: out.now}
  | deferred : Late f → Partition fs out →
      Partition (f :: fs) {out with later := f :: out.later}

-- spec: fn.accessor.yield fn.accessor.final
def divide (fs : List Fact) : Split :=
  ⟨fs.filter (fun f => !(late f)),fs.filter late⟩

-- spec: fn.accessor.yield fn.accessor.final
theorem classified (fs : List Fact) : Partition fs (divide fs) := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    cases h : late f with
    | true =>
      simpa [divide,h] using Partition.deferred ((detected _).mp h) ih
    | false =>
      have early : ¬Late f := by rw [← detected,h]; decide
      simpa [divide,h] using Partition.immediate early ih

-- spec: fn.accessor.yield fn.accessor.final
theorem divided (fs : List Fact) (out : Split) : divide fs = out ↔ Partition fs out := by
  constructor
  · rintro rfl; exact classified _
  · intro h
    induction h with
    | nil => rfl
    | immediate h _ ih =>
      have early : late _ = false := Bool.eq_false_iff.mpr (mt (detected _).mp h)
      rw [← ih]; simp [divide,early]
    | deferred h _ ih => rw [← ih]; simp [divide,(detected _).mpr h]

-- spec: fn.accessor.yield fn.accessor.final
def stage : Stage (List Fact) Split Unit where
  valid := Partition
  rejects _ _ := False
  check fs := .ok (divide fs)
  accepts _ _ := by rw [Except.ok.injEq,divided]
  errors _ _ := by simp

-- spec: fn.accessor.yield fn.accessor.final
theorem immediate (fs : List Fact) (f : Fact) :
    f ∈ (divide fs).now ↔ f ∈ fs ∧ ¬ Late f := by
  simp [divide,← detected]

-- spec: fn.accessor.yield fn.accessor.final
theorem deferred (fs : List Fact) (f : Fact) :
    f ∈ (divide fs).later ↔ f ∈ fs ∧ Late f := by
  simp [divide,← detected]

-- spec: fn.accessor.yield fn.accessor.final
theorem silence (fs : List Fact) (h : ∀ f ∈ fs, Late f) :
    (divide fs).now = [] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have eq := (detected _).mpr ((List.forall_mem_cons.mp h).1)
    have rest := ih (List.forall_mem_cons.mp h).2
    change List.filter (fun v => !(late v)) (f :: fs) = []
    rw [List.filter_cons_of_neg (by simp [eq])]
    exact rest

-- spec: fn.accessor.yield fn.accessor.final
theorem independent (f : Fact) (fs : List Fact) (early : f ∈ (divide fs).now)
    (v w : TupleValues.World) (args : List TupleValues.Value) (initial : v.initial = w.initial) :
    VersionRead.subst (TupleValues.read v args) f.type =
      VersionRead.subst (TupleValues.read w args) f.type := by
  apply (VersionRead.agree ..).mpr
  rintro ⟨p,t⟩ m
  cases t with
  | true => exact ((immediate ..).mp early).2 ⟨_,m,rfl⟩ |>.elim
  | false => cases p <;> simp [TupleValues.read,initial]

end Reference.Validity.YieldFacts
