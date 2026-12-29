import Reference.Validity.StmtCheck

/-! Block boundaries after proof checking. A fact key denotes a proposition at specific versions. Each contribution comes from a checked statement. A forwarded value carries its own proof components, including projections of a conjunction. The ordinary proof judgment supplies those projections. This traversal checks that every referenced component is still in lexical scope. -/
namespace Reference.Validity.StmtBlock
open StmtUse

-- spec: ops.statement.result logic.facts.exits
abbrev Facts := List Nat
-- spec: ops.statement.result logic.facts.exits
abbrev Stack := List Facts

-- spec: ops.statement.result logic.facts.exits
inductive Action where
  | enter
  | gives (checkedFacts : Facts)
  | use (required : Facts)
  | leave (returned : Facts)

-- spec: ops.statement.result logic.facts.exits
def subset (want known : Facts) := want.all fun n => known.any fun m => decide (m = n)

-- spec: ops.statement.result logic.facts.exits
theorem included (want known : Facts) :
    subset want known = true ↔ ∀ n ∈ want, n ∈ known := by
  simp only [subset,List.all_eq_true,List.any_eq_true,decide_eq_true_eq,exists_eq_right]

-- spec: ops.statement.result logic.facts.exits
inductive Step : Stack → Action → Stack → Prop where
  | enter : Step (s::xs) .enter (s::s::xs)
  | gives : Step (s::xs) (.gives fs) ((fs ++ s)::xs)
  | use : (∀ n ∈ fs, n ∈ s) → Step (s::xs) (.use fs) (s::xs)
  | leave : (∀ n ∈ fs, n ∈ s) → Step (s::outer::xs) (.leave fs) ((fs ++ outer)::xs)

-- spec: ops.statement.result logic.facts.exits
def step : Stack → Action → Except Unit Stack
  | s::xs,.enter => .ok (s::s::xs)
  | s::xs,.gives fs => .ok ((fs ++ s)::xs)
  | s::xs,.use fs => if subset fs s then .ok (s::xs) else .error ()
  | s::outer::xs,.leave fs => if subset fs s then .ok ((fs ++ outer)::xs) else .error ()
  | _,_ => .error ()

-- spec: ops.statement.result logic.facts.exits
theorem stepped (s : Stack) (a : Action) (t : Stack) : step s a = .ok t ↔ Step s a t := by
  constructor
  · rcases s with _ | ⟨s,_ | ⟨out,xs⟩⟩ <;> cases a <;>
      simp only [step,guard_success,Except.ok.injEq] <;>
      first | (rintro ⟨h,rfl⟩; constructor <;> exact (included ..).mp h) | (intro h; cases h <;> constructor)
  · intro h
    cases h with
    | use m | leave m => rw [step,guard_success]; exact ⟨(included ..).mpr m,rfl⟩
    | _ => rfl

-- spec: ops.statement.result logic.facts.exits
inductive Run : Stack → List Action → Stack → Prop where
  | done : Run s [] s
  | next : Step s a t → Run t as u → Run s (a::as) u

-- spec: ops.statement.result logic.facts.exits
def run : List Action → Stack → Except Unit Stack
  | [],s => .ok s
  | a::as,s => do
    let t ← step s a
    run as t

-- spec: ops.statement.result logic.facts.exits
theorem ran (as : List Action) (s u : Stack) : run as s = .ok u ↔ Run s as u := by
  induction as generalizing s with
  | nil =>
    exact ⟨(fun h => by cases h; exact .done),fun h => by cases h; rfl⟩
  | cons a as ih =>
    simp only [run,bind_ok,stepped,ih]
    exact ⟨fun ⟨_,one,rest⟩ => .next one rest,fun h => by
      cases h with | next one rest => exact ⟨_,one,rest⟩⟩

-- spec: ops.statement.result logic.facts.exits
def stage (as : List Action) :=
  Stage.ofDecision (run as) (fun s => Run s as) (ran as)

-- spec: ops.statement.result logic.facts.exits
theorem restored (ok : Step (inner::outer::xs) (.leave fs) t) :
    (∀ n ∈ fs, n ∈ inner) ∧ t = (fs ++ outer)::xs := by
  cases ok; exact ⟨‹_›,rfl⟩

-- spec: ops.statement.result logic.facts.exits
theorem lexical (inner outer : Facts) (xs : Stack) :
    step (inner::outer::xs) (.leave []) = .ok (outer::xs) := rfl

-- spec: ops.statement.value ops.statement.result logic.facts.exits
theorem discarded (c : CleanupRun.Calls Nat S) (v : Nat) (s : S)
    (inner outer : Facts) (xs : Stack) :
    (StmtCheck.stage c .runningSemi).check ⟨.proof,[⟨.normal (.data v .plain),s⟩]⟩ =
      .ok [⟨⟨.normal .unit,s⟩,[.plain v]⟩] ∧
    step ((v::inner)::outer::xs) (.leave []) = .ok (outer::xs) :=
  ⟨StmtCheck.proof ..,lexical ..⟩

-- spec: ops.statement.result logic.facts.exits
theorem exported (inner outer : Facts) (xs : Stack) (v : Nat) (h : v ∈ inner) :
    step (inner::outer::xs) (.leave [v]) = .ok ((v::outer)::xs) ∧
    step ((v::outer)::xs) (.use [v]) = .ok ((v::outer)::xs) :=
  ⟨(stepped ..).mpr (.leave (by simpa using h)),(stepped ..).mpr (.use (by simp))⟩

end Reference.Validity.StmtBlock
