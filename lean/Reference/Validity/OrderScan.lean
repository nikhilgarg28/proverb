import Reference.Validity.OrderRelation

/-! A delayed component comparison runs only when every preceding
comparison tied. The trace records the exact number of observations.
The caller provides a separate last comparison, e.g. of lengths. -/
namespace Reference.Validity.OrderScan
open Reference.Validity.OrderRelation ModelOrder TupleOrder

-- spec: gen.std.ordering
abbrev Probe := Unit → Option Ordering

-- spec: gen.std.ordering
structure Report where
  direction : Option Ordering
  count : Nat

-- spec: gen.std.ordering
def bump (r : Report) : Report := ⟨r.direction,r.count+1⟩

-- spec: gen.std.ordering
def scan : List Probe → Report
  | [] => ⟨some .eq,0⟩
  | f :: fs =>
    let d := f ()
    if d = some .eq then bump (scan fs) else ⟨d,1⟩

-- spec: gen.std.ordering
inductive Visits : List Probe → Report → Prop where
  | endOfList : Visits [] ⟨some .eq,0⟩
  | stop : f () ≠ some .eq → Visits (f :: fs) ⟨f (),1⟩
  | next : f () = some .eq → Visits fs r → Visits (f :: fs) (bump r)

-- spec: gen.std.ordering
theorem scanned (fs : List Probe) (r : Report) : scan fs = r ↔ Visits fs r := by
  constructor
  · rintro rfl
    induction fs with
    | nil => exact .endOfList
    | cons f fs ih =>
      rw [scan]
      split
      · exact .next (by assumption) ih
      · exact .stop (by assumption)
  · intro h
    induction h with
    | endOfList => rfl
    | stop h => simp only [scan,ite_eq_right h]
    | next h _ ih => simp only [scan,ite_eq_left h,ih]

-- spec: gen.std.ordering
def stage : Stage (List Probe) Report Empty where
  check fs := .ok (scan fs)
  valid := Visits
  rejects _ _ := False
  accepts fs r := by rw [Except.ok.injEq]; exact scanned fs r
  errors _ e := nomatch e

-- spec: gen.std.ordering
theorem first (ties : List Probe) (f : Probe) (rest : List Probe)
    (all : ∀ t ∈ ties, t () = some .eq) (decisive : f () ≠ some .eq) :
    scan (ties ++ f :: rest) = ⟨f (),ties.length+1⟩ := by
  induction ties with
  | nil => exact (scanned ..).mpr (.stop decisive)
  | cons t ts ih =>
    simp only [List.cons_append,scan,ite_eq_left (all t (by simp)),List.length_cons]
    exact congrArg bump (ih (fun g h => all g (List.mem_cons_of_mem _ h)))

-- spec: gen.std.ordering
theorem tied (fs : List Probe) :
    (scan fs).direction = some .eq ↔ ∀ f ∈ fs, f () = some .eq := by
  induction fs with
  | nil => simp [scan]
  | cons f fs ih =>
    rw [scan]
    split <;> simp_all [bump]

-- spec: gen.std.ordering
theorem exhausted (fs : List Probe) (h : (scan fs).direction = some .eq) :
    (scan fs).count = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [tied] at h
    have yes := h f (by simp)
    have rest := ih ((tied fs).mpr (fun g hg => h g (List.mem_cons_of_mem _ hg)))
    simp [scan,yes,bump,rest]

-- spec: gen.std.ordering
def finish (d : Option Ordering) (last : Probe) : Option Ordering :=
  if d = some .eq then last () else d

-- spec: gen.std.ordering
theorem appended (fs gs : List Probe) :
    (scan (fs ++ gs)).direction = finish (scan fs).direction (fun _ => (scan gs).direction) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases h : f () = some .eq
    · simp [scan,h,bump,ih]
    · simp [scan,h,finish]

-- spec: gen.std.ordering
theorem skipped (fs : List Probe) (last : Probe) (h : (scan fs).direction ≠ some .eq) :
    finish (scan fs).direction last = (scan fs).direction := ite_eq_right h

-- spec: gen.std.ordering gen.std.logical
theorem combines {A B : Type} {p : A → A → Prop} {q : B → B → Prop}
    {a b : A} {x y : B} {d : Option Ordering} {last : Probe}
    (head : DescribesResult p a b d) (tail : DescribesResult q x y (last ())) :
    DescribesResult (lex p q) (a,x) (b,y) (finish d last) := by
  cases d with
  | none =>
    exact ⟨fun h => head.1 h.1,fun h => head.2 h.1⟩
  | some d =>
    cases d with
    | lt => exact ⟨⟨head.1,fun h => (head.2 h).elim⟩,fun h => head.2 h.1⟩
    | gt => exact ⟨⟨head.1,fun h => (head.2 h).elim⟩,fun h => head.2 h.1⟩
    | eq =>
      have ab : p a b := head.1
      have ba : p b a := head.2
      change DescribesResult _ _ _ (last ())
      cases e : last () with
      | none =>
        rw [e] at tail
        simp [DescribesResult,lex,ab,ba] at tail ⊢
        exact tail
      | some z =>
        rw [e] at tail
        cases z <;> simp [DescribesResult,Describes,lex,ab,ba] at tail ⊢ <;> exact tail

-- spec: gen.std.ordering
theorem unchanged (fs rest : List Probe) (stop : (scan fs).direction ≠ some .eq) :
    scan (fs ++ rest) = scan fs := by
  induction fs with
  | nil => exact (stop rfl).elim
  | cons f fs ih =>
    by_cases h : f () = some .eq
    · simp only [scan,h,ite_true,bump] at stop
      simp [scan,h,ih stop]
    · simp [scan,h]

end Reference.Validity.OrderScan
