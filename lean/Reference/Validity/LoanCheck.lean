import Reference.Validity.LoanRead

/-! The two input streams are consumed independently, according
to the declaration. A nested tuple inherits all preceding observations
and owns its own terms. Only its completed value is passed to the rest
of the parent. A whole place consumes no separate proofs. -/
namespace Reference.Validity.LoanCheck
open LoanShape LoanRead TupleValues

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
structure Answer where
  values : List Value
  core : Group Nat

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def done : Answer := ⟨[],empty⟩

variable (e : Context)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def readOne (i : Nat) (r : Answer) : Answer := ⟨e.atCall i :: r.values,one i r.core⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def includeTerm (h : Nat) (r : Answer) : Answer := ⟨.proof h :: r.values,attach h r.core⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def includeGroup (c r : Answer) : Answer :=
  ⟨tuple e c.values :: r.values,nest c.core r.core⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs types.tuple.dependent
inductive Checked : List Value → Rows → Group (Option Nat) → Answer → Prop where
  | nil : Checked pre .nil empty done
  | place : Typed e pre (field (data k) t) (e.atCall i) →
      Checked (pre ++ [e.atCall i]) xs g r →
      Checked pre (.place k t xs) (one i g) (readOne e i r)
  | whole : Typed e pre (field .runtime t) (e.atCall i) →
      Checked (pre ++ [e.atCall i]) xs g r →
      Checked pre (.nested t ys xs) (one i g) (readOne e i r)
  | proof : Witness e pre t a h →
      Checked (pre ++ [.proof h]) xs g r →
      Checked pre (.proof t xs) (attach a g) (includeTerm h r)
  | nested : 0 < places ys → Checked pre ys q c →
      Typed e pre (field .runtime t) (tuple e c.values) →
      Checked (pre ++ [tuple e c.values]) xs g r →
      Checked pre (.nested t ys xs) (nest q g) (includeGroup e c r)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def run (pre : List Value) : Rows → Group (Option Nat) → Except Unit Answer
  | .nil,⟨.nil,[]⟩ => .ok done
  | .place k t xs,⟨.one i ps,ts⟩ => do
      verify e pre (field (data k) t) (e.atCall i)
      return readOne e i (← run (pre ++ [e.atCall i]) xs ⟨ps,ts⟩)
  | .nested t _ xs,⟨.one i ps,ts⟩ => do
      verify e pre (field .runtime t) (e.atCall i)
      return readOne e i (← run (pre ++ [e.atCall i]) xs ⟨ps,ts⟩)
  | .proof t xs,⟨ps,a :: ts⟩ => do
      let h ← solve e pre t a
      return includeTerm h (← run (pre ++ [.proof h]) xs ⟨ps,ts⟩)
  | .nested t ys xs,⟨.node qs us ps,ts⟩ =>
      if 0 < places ys then do
        let c ← run pre ys ⟨qs,us⟩
        verify e pre (field .runtime t) (tuple e c.values)
        return includeGroup e c (← run (pre ++ [tuple e c.values]) xs ⟨ps,ts⟩)
      else .error ()
  | _,_ => .error ()

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem sound (ok : run e pre xs g = .ok r) : Checked e pre xs g r := by
  induction xs generalizing pre g r with
  | nil =>
    rcases g with ⟨_|_|_,_|_⟩ <;> cases ok
    exact .nil
  | logical => cases ok
  | place k t xs ih =>
    rcases g with ⟨_|⟨i,ps⟩|_,ts⟩ <;> try cases ok; done
    simp only [run,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨⟨⟩,v,_,h,rfl⟩ := ok
    exact .place ((verified ..).mp v) (ih h)
  | proof t xs ih =>
    rcases g with ⟨ps,_|⟨a,ts⟩⟩ <;> try cases ok; done
    simp only [run,bind_ok,solved,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨_,p,_,h,rfl⟩ := ok
    exact .proof p (ih h)
  | nested t ys xs child ih =>
    rcases g with ⟨_|⟨i,ps⟩|⟨qs,us,ps⟩,ts⟩
    · cases ok
    · simp only [run,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
      obtain ⟨⟨⟩,v,_,h,rfl⟩ := ok
      exact .whole ((verified ..).mp v) (ih h)
    · simp only [run,guard_success,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
      obtain ⟨a,_,p,⟨⟩,v,_,h,rfl⟩ := ok
      exact .nested a (child p) ((verified ..).mp v) (ih h)

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem complete (ok : Checked e pre xs g r) : run e pre xs g = .ok r := by
  induction ok with
  | nil => rfl
  | place h _ ih | whole h _ ih =>
    simp only [one,run,bind_ok,pure,Except.pure,Except.ok.injEq]
    exact ⟨(),(verified ..).mpr h,_,ih,rfl⟩
  | proof p _ ih =>
    simp only [attach,run,bind_ok,solved,pure,Except.pure,Except.ok.injEq]
    exact ⟨_,p,_,ih,rfl⟩
  | nested a _ v _ left right =>
    simp only [nest,run,guard_success,bind_ok,pure,Except.pure,Except.ok.injEq]
    exact ⟨a,_,left,(),(verified ..).mpr v,_,right,rfl⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
theorem executed (pre : List Value) (xs : Rows) (g : Group (Option Nat)) (r : Answer) :
    run e pre xs g = .ok r ↔ Checked e pre xs g r := ⟨sound e,complete e⟩

-- spec: values.place.tuple.proofs core.check.place-tuple.proofs
def stage (pre : List Value) (xs : Rows) :=
  Stage.ofDecision (run e pre xs) (Checked e pre xs) (executed e pre xs)

end Reference.Validity.LoanCheck
